#!/usr/bin/env python3
"""Fresh source replay for the independent favourite-pattern proof.

From repository root: lake exe cache get; lake env python3 scripts/check-favourite-patterns.py
No project build objects or locally shadowed Mathlib modules are read.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

LEAN_VERSION = "4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ENDPOINT = "EFXFourThirdVerified"
AUDIT = "EFXFourThirdAudit"
EXTERNAL = frozenset(("Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq"))
STANDARD = frozenset(("propext", "Classical.choice", "Quot.sound"))
EXPECTED = frozenset((
    "EFXFourThird.efx_four_agents_nine_goods",
    "EFXFourThird.efx_four_agents_nine_goods_expanded",
    "EFXFourThirdReleaseAudit.checked_main_exact_type",
    "EFXFourThirdReleaseAudit.checked_expanded_exact_type",
))
IMPORT_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:public|private|meta)\s+)*import\s+"
    r"(?:(?:all|meta)\s+)?([A-Za-z_][A-Za-z_.0-9]*)"
)
GAP_RE = re.compile(r"(?<![\w'])\b(?:sorry|sorryAx|admit|axiom|constant)\b(?![\w'])")


def lean_code(text: str) -> str:
    """Blank Lean comments and escaped strings without shifting line numbers."""
    # Lean block comments nest. The normal source subset also uses quoted
    # identifiers whose spelling should not turn into a fake axiom command.
    out = list(text)
    i = 0
    while i < len(text):
        start = i
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i):
            i += 2
            depth = 1
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    i += 2
                    depth += 1
                elif text.startswith("-/", i):
                    i += 2
                    depth -= 1
                else:
                    i += 1
            if depth:
                raise ValueError("Unterminated Lean block comment")
        elif text[i] in ('"', "«"):
            close = '"' if text[i] == '"' else "»"
            i += 1
            while i < len(text):
                if close == '"' and text[i] == "\\":
                    i += 2
                elif text[i] == close:
                    i += 1
                    break
                else:
                    i += 1
            if i > len(text) or text[i - 1] != close:
                raise ValueError("Unterminated Lean string or quoted identifier")
        else:
            i += 1
            continue
        for j in range(start, min(i, len(text))):
            if out[j] != "\n":
                out[j] = " "
    return "".join(out)


def import_names(text: str) -> list[str]:
    return IMPORT_RE.findall(lean_code(text))


def local_dag(sources: Path, roots: tuple[str, ...]):
    modules = {
        ".".join(path.relative_to(sources).with_suffix("").parts): path
        for path in sorted(sources.rglob("*.lean"))
    }
    shadowed = sorted(name for name in modules if name.split(".")[0] in EXTERNAL)
    if shadowed:
        raise RuntimeError(f"Proof sources shadow toolchain/official dependency modules: {shadowed}")
    active: list[str] = []
    order: list[str] = []
    seen: set[str] = set()
    external: set[str] = set()

    def visit(name: str) -> None:
        if name in seen:
            return
        if name in active:
            raise RuntimeError(f"Cyclic local import: {' → '.join((*active, name))}")
        path = modules.get(name)
        if path is None:
            if name.split(".")[0] in EXTERNAL:
                if name == "Mathlib":
                    raise RuntimeError("Use the official targeted EFXOfficialImports; no Mathlib umbrella")
                external.add(name)
                return
            raise RuntimeError(f"Missing local module: {' → '.join((*active, name))}")
        if path.is_symlink() or sources not in path.resolve().parents:
            raise RuntimeError(f"Proof source must be a local regular file: {path}")
        active.append(name)
        buf = lean_code(path.read_text(encoding="utf-8"))
        if (gap := GAP_RE.search(buf)):
            line = buf.count("\n", 0, gap.start()) + 1
            raise RuntimeError(f"Unverified or new axiom command {gap.group()!r}: {path}:{line}")
        for imported in IMPORT_RE.findall(buf):
            visit(imported)
        active.pop()
        seen.add(name)
        order.append(name)

    for name in roots:
        visit(name)
    return modules, order, sorted(external)


def command(args: list[str], **kwargs) -> str:
    return subprocess.check_output(
        args, encoding="utf-8", stderr=subprocess.STDOUT, **kwargs
    ).strip()


def verify_pin():
    version = command(["lean", "--version"])
    if f"version {LEAN_VERSION}," not in version or f"commit {LEAN_COMMIT}," not in version:
        raise RuntimeError(f"Expected exact Lean toolchain v{LEAN_VERSION} ({LEAN_COMMIT}); got {version}")
    return version


def pinned_package_paths(root: Path) -> list[Path]:
    manifest_path = root / "lake-manifest.json"
    if not manifest_path.is_file():
        raise RuntimeError("No Lake lockfile. Run lake update before replay.")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages = manifest["packages"]
    library = next((p for p in packages if p["name"] == "mathlib"), None)
    if library is None or library["type"] != "git" or library["rev"] != MATHLIB_COMMIT:
        raise RuntimeError(f"Lake lockfile does not pin Mathlib to {MATHLIB_COMMIT}")
    packages_dir = (root / manifest.get("packagesDir", ".lake/packages")).resolve()
    names = [p["name"] for p in packages]
    if len(set(names)) != len(names):
        raise RuntimeError("Repeated package names in Lake manifest")
    upstream_file = packages_dir / "mathlib" / "lake-manifest.json"
    if not upstream_file.is_file():
        raise RuntimeError("Missing pinned Mathlib checkout; run lake build or fetch dependencies")
    expected_pins = {
        p["name"]: (p["rev"], p["url"])
        for p in json.loads(upstream_file.read_text(encoding="utf-8"))["packages"]
    }
    actual_pins = {p["name"]: (p["rev"], p["url"]) for p in packages if p["name"] != "mathlib"}
    if actual_pins != expected_pins:
        raise RuntimeError("Dependency lock differs from the pinned Mathlib transitive revisions")
    local_paths = []
    for p in packages:
        if p["type"] != "git":
            raise RuntimeError(f"Unpinned non-git package in lockfile: {p['name']}")
        checkout = (packages_dir / p["name"]).resolve()
        if packages_dir not in checkout.parents or not checkout.is_dir():
            raise RuntimeError(f"Missing or redirected package checkout: {p['name']}")
        actual = command(["git", "-C", str(checkout), "rev-parse", "HEAD"])
        if actual != p["rev"]:
            raise RuntimeError(f"Wrong {p['name']} checkout: {actual}, expected {p['rev']}")
        if command(["git", "-C", str(checkout), "status", "--porcelain", "--untracked-files=no"]):
            raise RuntimeError(f"Modified tracked dependency in {p['name']}")
        buildtree = checkout / ".lake" / "build" / "lib" / "lean"
        if buildtree.is_dir():
            local_paths.append(buildtree)
    return local_paths


def verify_external(modules: list[str], libraries: list[Path]) -> None:
    oroot = Path(command(["lean", "--print-prefix"])) / "lib" / "lean"
    mathlib = [p for p in libraries if p.name == "lean" and p.parents[3].name == "mathlib"]
    for module in modules:
        rel = Path(*module.split(".")).with_suffix(".olean")
        if module.startswith("Mathlib."):
            search = mathlib
        elif module.split(".")[0] in {"Lean", "Init", "Std"}:
            search = [oroot]
        else:
            search = libraries
        if not any((p / rel).is_file() for p in search):
            raise RuntimeError(f"Missing official compiled dependency {module}; fetch pinned Mathlib cache.")


def audited_axioms(output: str):
    found: dict[str, set[str]] = {}
    for name, labels in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", output):
        found[name] = {a.strip() for a in labels.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        found[name] = set()
    return found


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lint-only", action="store_true", help="Scan source DAG without running Lean")
    parser.add_argument("--keep-build", action="store_true", help="Keep this run's freshly built objects in .lake")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    sources = root / "lean" / "favourite-patterns"
    modules, order, external = local_dag(sources, (ENDPOINT, AUDIT))
    if ENDPOINT not in import_names(modules[AUDIT].read_text(encoding="utf-8")):
        raise RuntimeError("Expanded theorem audit must import the named unconditional endpoint")
    print(f"{len(order)} local source modules; {len(external)} direct official imports; source closure OK")
    if args.lint_only:
        print("Source lint only: no proof was replayed.")
        return
    version = verify_pin()
    libraries = pinned_package_paths(root)
    verify_external(external, libraries)
    replay_root = root / ".lake" / "favourite-pattern-replay"
    replay_root.mkdir(parents=True, exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix="run-", dir=replay_root))
    print(version, flush=True)
    print(f"Mathlib dependency pin {MATHLIB_COMMIT}; local objects are fresh", flush=True)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [build, *libraries]))}
    try:
        for name in order:
            path = modules[name]
            obj = build.joinpath(*name.split(".")).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            print(f"Checking {name} [{digest}]", flush=True)
            proc = subprocess.run(
                ["lean", "-j", "1", "--root=" + str(sources), "-o", str(obj), str(path)],
                cwd=sources, env=env, encoding="utf-8",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(proc.stdout, end="", flush=True)
            if proc.returncode:
                sys.exit(proc.returncode)
            if name == AUDIT:
                axioms = audited_axioms(proc.stdout)
                if not EXPECTED.issubset(axioms):
                    raise RuntimeError(f"Missing axiom audit outputs: {sorted(EXPECTED - axioms.keys())}")
                bad = {n: sorted(axioms[n] - STANDARD) for n in EXPECTED if not axioms[n] <= STANDARD}
                if bad:
                    raise RuntimeError(f"Unexpected axioms: {bad}")
    finally:
        if args.keep_build:
            print(f"Fresh local objects retained in {build}", flush=True)
        else:
            shutil.rmtree(build)
    print("Unrestricted favourite-pattern theorem: fresh source replay, expanded type, and axioms all passed.")


def configure_console() -> None:
    """Keep Lean's UTF-8 diagnostics readable in redirected Windows logs too."""
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(encoding="utf-8", errors="backslashreplace")


if __name__ == "__main__":
    configure_console()
    try:
        main()
    except (RuntimeError, ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        print(f"Replay failed: {exc}", file=sys.stderr)
        sys.exit(1)
