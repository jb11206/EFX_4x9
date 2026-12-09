# Reproduce the Lean checks

The first two checked routes use different exact Lean and Mathlib versions. An Elan installation, Git, network access for dependencies, and sufficient disk space for Mathlib are required. The local checks do not require GitHub Actions.

To check the formal existence theorem, choose any one route. To check all three formal arguments, replay all three with their original pinned environments.

## Route I: funded receipts

Run from the repository root. This environment pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
elan toolchain install leanprover/lean4:v4.36.0
lake --version
lake exe cache get
lake env lean --version
lake env lean lean/FundedCut.lean
~~~

## Route II: bounded charity

Use the separate [bounded-charity environment](checks/bounded-charity-env). This fixes the compiler that produced the recorded verification, Lean 4.37.0-rc1, and Mathlib `2dc7c52a612156bc7b283c0c429483a9529a5d29`. The checked-in lock comes from the actual verification workspace. Keep it for ordinary replay rather than running `lake update`. Start again from the repository root:

~~~sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
cd checks/bounded-charity-env
lake exe cache get
lake env lean --version
lake env lean ../../lean/BoundedCharity.lean
~~~

## Route III: favourite patterns

Use the root environment (Lean 4.36.0 and its pinned Mathlib commit), not the bounded-charity subdirectory. With Python 3 on the path, start from the repository root after fetching the pinned dependencies:

~~~sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
lake env python3 scripts/check-favourite-patterns.py
~~~

On Windows, use `lake env py -3 -X utf8 scripts/check-favourite-patterns.py` if Python is installed through the Windows launcher. The replay requires Python 3.10 or later.

This builds the project source modules in import order and independently checks the raw expanded theorem types and axiom reports. It does not reuse earlier project proof objects. Retain the checked-in dependency lock for this replay.

The Route I and Route II Lean files use the same namespace and should be checked in separate processes. The concluding commands print the exact main theorem and its axioms. Each proof's two endpoints should report only `propext`, `Classical.choice`, and `Quot.sound`. Warnings about style or deprecated tactics do not invalidate a checked theorem; an error, a missing endpoint, an unproved case argument, or `sorryAx` does.

[Checksums and scope](checks/verified-sources.md) establish which artifact was tested. A fresh local replay is the best independent check.

The [GitHub Actions verification runs](https://github.com/jb11206/EFX_4x9/actions/workflows/verify.yml) replay the three routes on a clean runner and record the exact commit, hashes, toolchains and axiom output. See the individual step results for the scope of each check.
