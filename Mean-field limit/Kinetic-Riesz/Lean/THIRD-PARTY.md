# Third-party material

This file records the files in this release that were taken from other Lean projects. Licenses and changes are listed separately below. All other Lean files were written for this project.

## 1. Holtsmark flow, Gronwall and Volterra lemmas (18 ported files)

- Origin: a separate Lean project, "Holtsmark", supplied by Matthew Rosenzweig; files under `lean/CoulombTracking/`. No public URL for that project is recorded.
- Revision: commit `64101df08f34530bccdaaeb276df60b1aee1cf0c`.
- Toolchain/Mathlib of the source: Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The ported files are elaborated here on Lean v4.35.0 with this project's Mathlib.
- License: no license file was found in the audited copy of the source, and none is stated here. Matthew Rosenzweig has confirmed redistribution permission for these files and for the file in section 2. That confirmation names no license text, licensor or attribution, and none is inferred. This release takes that confirmation to cover exactly the 19 shipped ported copies, at the hashes in the "sha256 of ported copy" column of section 1 and the "sha256 of copy" column of section 2. No license, licensor or rights-holder statement is added for these files.
- Location: `KineticRiesz/Impl/Holtsmark/`.
- Scope: 18 files. Five further files ported from the same project are not in this release.
- Modified files: all 18. The changes are mechanical, with no proof repairs:
  - a Lean `module` header and `public import` lines;
  - namespace `Coulomb.LaneA` renamed to `KineticRiesz.Impl.Holtsmark`;
  - `@[expose]` on definitions, `set_option autoImplicit false` and `public section`;
  - a provenance comment naming the source commit, file and sha256.
- `ReferencePathGeneric.lean` contains only lines 14–80 of the source `ReferencePath.lean`, verbatim, with the same mechanical changes.
- The provenance comments in these files are shipped unchanged. Some mention internal work labels, such as "lane D", and a port log that is not part of this release.

| File | Source file | sha256 of source | sha256 of ported copy | status |
|---|---|---|---|---|
| `KineticRiesz/Impl/Holtsmark/FlowDiff2M.lean` | `lean/CoulombTracking/LaneA/FlowDiff2M.lean` | `447d142022c631ddf96553cf0dbaec4343e754e808bef4caa7ea8d3de139d0d9` | `73c4cbe1198cbd0efec6428605a0043502af52ad320a15869c412d59e6c20f59` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowDiff.lean` | `lean/CoulombTracking/LaneA/FlowDiff.lean` | `cba2a475b144af94a59bcae554fcc599595eed8a8c832b9604078398b5a70b97` | `0709fc1ccb3af5723896232dd267424d317ccd1ae4befc2b77ffe122aa815e6c` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowDiffM.lean` | `lean/CoulombTracking/LaneA/FlowDiffM.lean` | `840eef4cb1033cc8d7563a803a33379a59694d5925c0822c3fc6d7c81ed070e5` | `28013ec64c3defcf447cb2cf26cc79b1e972bd4db56d7714fda681ac23085d30` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowField2M.lean` | `lean/CoulombTracking/LaneA/FlowField2M.lean` | `df0f72906390f7a06b3742ae95a03db7c341e75cdbcbcb6c8fe8708d787c6130` | `54a2337366cd02128c8826b32cf79f91457ad5ec23d671c9d6cb57b686301ae6` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowField.lean` | `lean/CoulombTracking/LaneA/FlowField.lean` | `8f70f5f1acba781ef5d0e69fd95a5e635baa3f9f3fcc637351ba2a14eb8996b7` | `167fbd343e3cb260fe355fd1d7dfa1d731ffde54cb5294eb55140f23de3ec319` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowFieldM.lean` | `lean/CoulombTracking/LaneA/FlowFieldM.lean` | `0e7d3441038dbe413c8a778ecb6b9a8ad244600d4adf5d3eafb27c24cdac4686` | `c54b91ddfbc5874467d0ed93fa55134fdab1f6eecdee4546e9aee545120d2a8d` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowGronwall.lean` | `lean/CoulombTracking/LaneA/FlowGronwall.lean` | `c854753541eaea016a5d816f5d4cacde98c0d05c1c6f6d95c44e386d9ce1f5ae` | `63ba5167241a118e1ead58a16b54ff0fefa431706719bb4e0a99d33d30fd5f95` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowJointC1.lean` | `lean/CoulombTracking/LaneA/FlowJointC1.lean` | `3aeff53a46ebc65d5d7d96dd8b3548bb46de8a9770b394d8a8663c21ec8dd150` | `38018581a4f8f0e4b90928ae5980469ec1ce4a439c10be59bd8c518f08e6087f` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowJointC2.lean` | `lean/CoulombTracking/LaneA/FlowJointC2.lean` | `743e9d0693c45833da09e2a936730e93940c0e86f8a596ba1d7ac5065efbcb9a` | `f6edc6ebfe054791b4181fae9e6d306b5484322a4eb64018bffcaf13fa93fad5` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowJoint.lean` | `lean/CoulombTracking/LaneA/FlowJoint.lean` | `422c40eb74bcaf6074506277278f6570819aa4d6051fa670a7f9f0df7836a76f` | `f1a9a903fdf3d9ec01fb0a0a0ed58bf83c6ea1d0395af35f2fb2f82507c72189` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowKinetic.lean` | `lean/CoulombTracking/LaneA/FlowKinetic.lean` | `84565c4e8681d22b038bb90c990f4ee69f086d595de83f2b1ca19eb3cc58b378` | `affaf9d5376692033726ff164d3a3aa08a011f064778f2346f13ebc3b76a0ed4` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowKineticM.lean` | `lean/CoulombTracking/LaneA/FlowKineticM.lean` | `1aee6087a8bf5668c2f2a5fee4f4a0c6bd06ac0cda0b5bcdd0c6312202aa948e` | `ec4c9b9ea4f03c2b75c7d53f57bec35c06f59d6f2189c046b344941e3ff2d432` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowTwoSidedC2.lean` | `lean/CoulombTracking/LaneA/FlowTwoSidedC2.lean` | `f83dedb2d78626d7f4da65d472379dc9b9c7642003523397f4a4cc18662b9121` | `a9590ca05db728ddb21eb2044704dc7888afe3e83b6ce0fd1109262a77ddbe47` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/FlowTwoSided.lean` | `lean/CoulombTracking/LaneA/FlowTwoSided.lean` | `6f261b5e34eb642a6cd4067dc247b311b43c39302d08c44959ff473bf1be06f7` | `b046e925e9bc637566767fc76f8ac5085881cd1e0d9b682ef707d13cd7bb5e02` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/LinearVolterra.lean` | `lean/CoulombTracking/LaneA/LinearVolterra.lean` | `0cd73f4dc8f93b48e4280e913e3b8cc5c6184563d02925bfd836712892452606` | `60d6a28bc2cd748e064ad770f0501cb765dea85f253728f9fc8a3f9e1a671dbd` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/ReferencePathGeneric.lean` | `lean/CoulombTracking/LaneA/ReferencePath.lean` | `37620b26b90e0961d1e90df87ceae71a812aac6afb8ef302f96e8025311d5463` | `5206ba80419ad6a9e09f1d33c9c4bc8675ba0277d3078bf87ba01615d988f621` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/VolterraCar.lean` | `lean/CoulombTracking/LaneA/VolterraCar.lean` | `fef1a131c633c1e38168e3f885d7a887a1a27d9b7d96c5e1f2fd25ccd03ed232` | `1757d974101fe2042889f89d54b443c4bc65ff15bff8d358152812453037be87` | ported (see changes) |
| `KineticRiesz/Impl/Holtsmark/Volterra.lean` | `lean/CoulombTracking/LaneA/Volterra.lean` | `44be2613c1c9625ddaf50c06a1931279c9ecca08f5cff8e86d2d631ba5900aa3` | `955acbc652e8d6617e58118f9f17e2874396c0424e0ea6fa2887ae10bcacb212` | ported (see changes) |

Each source hash in this table was recomputed from the audited copy of the source at the commit above. Each matches the hash recorded in the ported file's own provenance comment.

## 2. Hardy–Littlewood maximal function (1 file, from this repository)

- Origin: this repository, [`Mean-field limit/Vlasov-Poisson/3D/TerminalFieldCoulomb/Banuelos/MaximalFunction.lean`](../../Vlasov-Poisson/3D/TerminalFieldCoulomb/Banuelos/MaximalFunction.lean).
- Revision: commit `9ed5c2c63663d2ecb23a3ac8d83ffedcf55217da`. The file is unchanged since that commit.
- License: as for that tree, no separate license is declared for the original Lean code. The confirmation in section 1 also covers this file.
- Location: `KineticRiesz/Impl/LaneI/RU1b/MaximalFunction.lean`.
- Modified file. The Lean text is otherwise verbatim. The changes:
  - a `module` header and narrow `public import` lines replace `import Mathlib`;
  - `set_option autoImplicit false` and `@[expose] public section` are added;
  - namespace `TerminalFieldCoulomb.Banuelos` is renamed to `KineticRiesz.Impl.LaneI.RU1b`;
  - a provenance comment is added. It is shipped unchanged and mentions internal work labels.

| File | sha256 of source | sha256 of copy | status |
|---|---|---|---|
| `KineticRiesz/Impl/LaneI/RU1b/MaximalFunction.lean` | `c42fb06b550e642d59bd91b8d6ea8a2de0868a5a9064ec4289f509ce2ac2a731` | `02930ccf6de0381a50552b4e20bfac58a957c4efbee9c29bdabeafbf51e2abdf` | modified (header, imports, namespace) |

## 3. Slutsky lemma adapted from Mathlib (1 file)

- Origin: Mathlib, `Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean`, at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. This is the Mathlib revision this project builds against.
- License: Apache License 2.0. The file keeps its copyright and license header ("Copyright (c) 2025 Rémy Degenne. … Released under Apache 2.0 license …"). The header's "the file LICENSE" refers to Mathlib's `LICENSE` file. Its full text is reproduced here as `LICENSES/Apache-2.0.txt`, copied byte-for-byte from that file at the same commit.
- Location: `KineticRiesz/Ext/KRField/Slutsky.lean`, namespace `KineticRiesz.Pro.Fluct`.
- Scope: one lemma, `slutsky_varying`. It is a varying-domain form of Mathlib's `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`, adapted from Rémy Degenne's proof of that theorem. This is an adaptation, not a copy, so the hashes below differ.

| File | sha256 of source | sha256 of adapted file | status |
|---|---|---|---|
| `KineticRiesz/Ext/KRField/Slutsky.lean` | `5e4dfb2c3b0a5a5748403c4ce7841da18df4e918e0beca624941c7c7ab613994` | `f3cca8044a719af373ef9dfbc069e58196e444ad03233dadc9abebb4c4628c6e` | adapted; supporting axiom diagnostic moved to the dedicated audit |
| `LICENSES/Apache-2.0.txt` | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` | byte-identical |

## Dependencies

Mathlib and the packages pinned in `lake-manifest.json` are fetched by Lake and are not vendored here. They carry their own licenses.
