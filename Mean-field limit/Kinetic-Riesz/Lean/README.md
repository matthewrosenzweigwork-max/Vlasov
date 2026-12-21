# Lean formalization

[Paper and main results](../) · [Proof guide](docs/PROOF-GUIDE.md) · [All statement correspondences](docs/STATEMENT_MAPPING.md)

Use [elan](https://github.com/leanprover/elan) to select the pinned Lean 4.35.0 toolchain. From the repository root:

```sh
cd 'Mean-field limit/Kinetic-Riesz/Lean'
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean -DElab.async=false audit/TaggedNonvacuity.lean
lake env leanchecker KineticRiesz
```

[Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies are pinned in [lake-manifest.json](lake-manifest.json). Do not run `lake update` to reproduce this project. The build uses upstream Mathlib results; they are not results proved by this project.

The first audit examines the 59 declarations in the paper correspondence plus the supporting smooth-truncation theorem. The second constructs all four witnesses together for Theorem 3.3. The final command replays the compiled project modules with Lean’s stock kernel. [Verification details and historical results](docs/VERIFICATION.md) distinguish these commands from the private comparison against independent statements. No public Comparator runner or CI badge is supplied.
