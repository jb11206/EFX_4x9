# Reproduce the Lean checks

- Lean: 4.36.0, as pinned in [lean-toolchain](lean-toolchain).
- Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842, pinned in [lakefile.lean](lakefile.lean).
- An Elan installation, Git, network access for dependencies, and sufficient disk space for Mathlib are required. The first build takes longer than subsequent runs. No GitHub Actions minutes are required.

From this directory, in any terminal with Lean and Lake on the path:

~~~sh
lake --version
lake update
lake exe cache get
lake env lean lean/FundedCut.lean
lake env lean lean/BoundedCharity.lean
~~~

Run the two sources in separate Lean processes. Both use the namespace EFX4x9, so they are not meant to be imported into one file. The concluding commands print the exact main theorem and its axioms. Each proof's two endpoints should report only propext, Classical.choice and Quot.sound. Warnings about style or deprecated tactics do not invalidate a checked theorem; an error, a missing endpoint, an unproved case argument, or sorryAx does.

[Checksums and scope](checks/verified-sources.md) establish which artifact was tested. A fresh local replay is the best independent check.
