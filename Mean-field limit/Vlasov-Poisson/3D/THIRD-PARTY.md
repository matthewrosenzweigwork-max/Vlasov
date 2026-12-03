# Third-party material

This file records every vendored third-party tree under `Vendor/`. Licenses and changes are listed separately below.

## 1. HRS stochastic core (vendored byte-identical)

- Origin: HRS Lean release tree in the `Riesz-Gases` project, as kept in the
  [public HRS tree](https://github.com/matthewrosenzweigwork-max/Riesz-Gases/tree/29d361dcb282c3d340c3ccc1619cf480aa07944c/HRS/lean).
- Revision: release tree last commit `29d361dcb282c3d340c3ccc1619cf480aa07944c` (2026-11-27).
- Toolchain/Mathlib of the source: Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
  (identical to this project's pins).
- License: Apache License 2.0 (original HRS Lean declarations and proofs). Full text:
  `Vendor/HRS/LICENSE` (copied from the release tree's `LICENSES/Apache-2.0.txt`).
- Lake stanza: `lean_lib HRS` with `srcDir := "Vendor/HRS"`, roots = the 14 modules below.
- Scope: the 14 modules below are exactly the requested modules; their full project-internal import
  closure is these 14 modules (checked). No `sorry`/`admit`/`axiom` token occurs in them. They import
  only `Mathlib` and each other. No DGRHS/StatLean/other adapted third-party files are included.
- Excluded on purpose: `HRS.Stochastic.Bridge`, `HRS.Dynamics.*`, `HRS.Torus.*`,
  `HRS.Stochastic.Particle*`, the root `HRS.lean`.
- Modified files: NONE (all 14 files are byte-identical to the source; sha256 columns are equal).
- Note: existing `set_option` lines inside the unchanged files are `linter.unusedSectionVars false`
  (SDE, DDS, TimeChange, Metrics) and `warn.classDefReducibility false` (Brownian, Filtration);
  none is a heartbeat or semantic option.

| File (under `Vendor/HRS/`) | sha256 of source | sha256 of vendored copy |
|---|---|---|
| `HRS/Stochastic/Filtration.lean` | `88ef62d05ea8829814141c48120ebb1f5e7a7b883e369b93568cc31fe091ae9d` | `88ef62d05ea8829814141c48120ebb1f5e7a7b883e369b93568cc31fe091ae9d` |
| `HRS/Stochastic/Brownian.lean` | `8fe2ecbc4d69d81d9548fcb7c788bc5b9079a053a70b4ab3e002d747ce56d2ab` | `8fe2ecbc4d69d81d9548fcb7c788bc5b9079a053a70b4ab3e002d747ce56d2ab` |
| `HRS/Stochastic/Simple.lean` | `7e6093604da674cb545154254121b75096c68bf3d3c2efff4d69040d17d6e691` | `7e6093604da674cb545154254121b75096c68bf3d3c2efff4d69040d17d6e691` |
| `HRS/Stochastic/Integral.lean` | `aa7b526849542b4de2148a40f330d378fd05bd4af8e84d5554b1e34e184927e7` | `aa7b526849542b4de2148a40f330d378fd05bd4af8e84d5554b1e34e184927e7` |
| `HRS/Stochastic/QuadraticVariation.lean` | `e872065809ec879006c7b9a8f78af6adc132a4d680582c7c36c16fc6fdbc4535` | `e872065809ec879006c7b9a8f78af6adc132a4d680582c7c36c16fc6fdbc4535` |
| `HRS/Stochastic/Ito.lean` | `efa14b0d15f48dee17f3bfd4b0dcf2ca6e98c40a920db92ab7ecb0e2949a6eca` | `efa14b0d15f48dee17f3bfd4b0dcf2ca6e98c40a920db92ab7ecb0e2949a6eca` |
| `HRS/Stochastic/BDG.lean` | `35d22724e0ca8656d2b712f8e3be934324f2551fdb436b4c3a1a6dffbf840fca` | `35d22724e0ca8656d2b712f8e3be934324f2551fdb436b4c3a1a6dffbf840fca` |
| `HRS/Stochastic/SDE.lean` | `df21293e54d3b25d4d4acc57e71a7a599bca0903d0bb9f81bb7d72c245fd51e4` | `df21293e54d3b25d4d4acc57e71a7a599bca0903d0bb9f81bb7d72c245fd51e4` |
| `HRS/Stochastic/DDS.lean` | `4adefab88656fb75a44466997c41cc74ed210284bf935d8763e311a8b8c67667` | `4adefab88656fb75a44466997c41cc74ed210284bf935d8763e311a8b8c67667` |
| `HRS/Stochastic/TimeChange.lean` | `dbb254f41932e7106705673c82a0c8c67ccb7023b6d8621f821e2c7bd8acefb7` | `dbb254f41932e7106705673c82a0c8c67ccb7023b6d8621f821e2c7bd8acefb7` |
| `HRS/Prob/Metrics.lean` | `52d911e782e95bf7964cdde6284c82cffe08007c9cbb03f7807de437a3dca1d8` | `52d911e782e95bf7964cdde6284c82cffe08007c9cbb03f7807de437a3dca1d8` |
| `HRS/Prob/CLT.lean` | `15de83c9a2d3df387aa68d4951f3257030e7f8b17c6b2fe4e50b185a506190cc` | `15de83c9a2d3df387aa68d4951f3257030e7f8b17c6b2fe4e50b185a506190cc` |
| `HRS/Prob/YurinskiiLindeberg.lean` | `fa738a8a1d672cc6e2a3db6b3439b5c48ea704795a48d74583adb3e96e88a531` | `fa738a8a1d672cc6e2a3db6b3439b5c48ea704795a48d74583adb3e96e88a531` |
| `HRS/Prob/YurinskiiStrassen.lean` | `09741fc4de2942a2be7ddd717b0c0a6dd3b75fac48ae84ce10912ec17b8afc66` | `09741fc4de2942a2be7ddd717b0c0a6dd3b75fac48ae84ce10912ec17b8afc66` |
| `LICENSE` | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |

## 2. Tau Ceti optimal-transport subset (backported, 22 modules, MODIFIED)

- Origin: Tau Ceti Lean library, [upstream repository](https://github.com/TauCetiProject/TauCeti/tree/75c8aed5fea63047615a25a9763fd5b68a86e891).
- Revision: `75c8aed5fea63047615a25a9763fd5b68a86e891` (Lean v4.37.0-rc1, Mathlib `31ce06ea...`).
- License: Apache License 2.0, "Copyright (c) 2026 The Tau Ceti contributors". Full text: `Vendor/TauCeti/LICENSE`
  (copied from the upstream `LICENSE`). File headers (copyright / Authors / license) are kept as upstream.
- Lake stanza: `lean_lib TauCeti`, `srcDir := "Vendor/TauCeti"`, roots = the 22 modules below, `autoImplicit true`
  (upstream builds with Lean's default `autoImplicit true`; this package defaults to false).
- Scope: exactly the TauCeti-internal import closure of `TauCeti.MeasureTheory.OptimalTransport.Coupling` and
  `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic` (22 files). Not vendored: everything else in Tau Ceti
  (Newtonian kernel/potential theory, Calderon-Zygmund, Riesz transforms, Brownian motion, ...).
- Files keep the Lean `module` system (they compile unchanged in that respect at v4.34.1).
- Target exports (statements unchanged; proofs compile at the pin): `TauCeti.IsCoupling`, `TauCeti.wassersteinEDist`,
  `wassersteinEDist_le`, `wassersteinEDist_map_le`, `wassersteinEDist_triangle`, `wassersteinEDist_self`,
  `wassersteinEDist_self_of_measurable_edist`, `wassersteinEDist_comm`.
- Modifications (all edits are in the vendored copies; sources untouched). Diff size: see per-file `diff` against the
  upstream path.

| Modified file (under `Vendor/TauCeti/`) | reason |
|---|---|
| `TauCeti/MeasureTheory/Function/Lp/LIntegralRpow.lean` | rename `eNorm` -> `enorm` (Mathlib API rename). |
| `TauCeti/MeasureTheory/Function/LpSeminorm/EDist.lean` | renames `eNorm`->`enorm`, `eDist_eq_enorm_sub`->`edist_eq_enorm_sub`. |
| `TauCeti/MeasureTheory/Function/LpSeminorm/Lintegral.lean` | renames `eNorm`->`enorm`; `tsum_le_tsum`/`tsum_eq_iSup_sum'` -> `ENNReal.`-qualified; two private backport helpers (`eLpNorm_const_mul_ennreal_aux`, `iSup_rpow_of_pos_aux`) replace newer-Mathlib lemmas `eLpNorm_const_mul_ennreal_of_pos`, `ENNReal.iSup_rpow_of_pos`. Statements unchanged. NONTRIVIAL proof repair. |
| `TauCeti/MeasureTheory/Function/Lusin.lean` | `tsum_le_tsum` -> `ENNReal.tsum_le_tsum`; `continuous_subtypeVal` -> `continuous_subtype_val`. |
| `TauCeti/MeasureTheory/Measure/Dirac.lean` | renames `dirac_eq_zero_iff_notMem`->`dirac_eq_zero_iff_not_mem`; `FunLike.coe_sum`->`Measure.coe_finsetSum`; `_root_.smul_apply`->`Measure.smul_apply` (newer Mathlib `IsZeroApply`/`IsAddApply`/`IsSMulApply` API absent at pin). |
| `TauCeti/MeasureTheory/Measure/Prod.lean` | at the pin `Measure.prod` of non-s-finite measures is not 0 (newer Mathlib: it is), so s-finiteness hypotheses were ADDED to non-target helper lemmas (`prod_Ioc_prod_lt_top`, `prod_graph_eq_zero`, `map_neg_map_sub_prod_self`, `measurePreserving_prod_skew_neg`, `map_div_prod_eq_map_div_abs`, `measure_symmDiff_preimage_swap_of_preimage_swap_eq`, `isProbabilityMeasure_of_map_prod_eq`, `map_prod_swap_apply_eq`); upstream `prod_prod_le` (no s-finiteness) REMOVED because Mathlib at the pin already declares `Measure.prod_prod_le` (with `[SFinite]`); private helper `map_bind_aux` replaces newer `Measure.map_bind`; `Measure.prod_eq_of_sfinite` -> unfolding `Measure.prod`. Only `map_fst_restrict_prod_eq_withDensity` and `measure_prod_eq_zero_of_fst_eq_zero` are used by other vendored modules (unchanged statements). NONTRIVIAL, statement-weakening on non-target lemmas. |
| `TauCeti/MeasureTheory/Measure/ProductKernel.lean` | `measurable_subtypeVal`->`measurable_subtype_coe`; private helper `map_bind_aux` replaces newer `Measure.map_bind`. Statements unchanged. |
| `TauCeti/MeasureTheory/Measure/Real.lean` | `ae_subset`->`ae_le_set`; `_root_.add_apply`->`Measure.add_apply`. |
| `TauCeti/MeasureTheory/Measure/Typeclasses/Finite.lean` | `isLocallyFiniteMeasure_smul` (newer) replaced by `inferInstanceAs` of the pin's instance; `add_apply`->`Measure.add_apply`. |
| `TauCeti/MeasureTheory/OptimalTransport/Coupling.lean` | ADDED `[SFinite π]` to the non-target lemmas `IsCoupling.prodProdProdComm` and `IsCoupling.map_prod` (needed by `Measure.map_prod_map` at the pin; docstrings note it). `IsCoupling` itself unchanged. |
| `TauCeti/MeasureTheory/OptimalTransport/Gluing.lean` | `FunLike.coe_zero`->`Measure.coe_zero`. |
| `TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Basic.lean` | renames `eNorm`->`enorm`, `eDist_eq_enorm_sub`->`edist_eq_enorm_sub`; `eLpNorm_indicator_eq_eLpNorm_restrict` takes `MeasurableSet` at the pin (was `NullMeasurableSet`); private helper `memLp_add_measure_aux` replaces newer `MemLp.add_measure`. All target statements unchanged. |
| `TauCeti/Probability/Kernel/Composition/MeasureCompProd.lean` | `QuasiMeasurePreserving` first component is `Measurable` at the pin (was `AEMeasurable`). |
| `TauCeti/Probability/Kernel/Disintegration/Countable.lean` | `_root_.smul_apply`->`Measure.smul_apply`. |

Unmodified (byte-identical) files: `TauCeti/MeasureTheory/Measure/LowerSemicontinuousLintegral.lean`, `TauCeti/MeasureTheory/Measure/ProbabilityMeasure/Map.lean`, `TauCeti/MeasureTheory/OptimalTransport/Compactness.lean`, `TauCeti/MeasureTheory/OptimalTransport/Cost/Basic.lean`, `TauCeti/MeasureTheory/OptimalTransport/Existence/Basic.lean`, `TauCeti/MeasureTheory/OptimalTransport/GraphPlan/Basic.lean`, `TauCeti/Topology/EMetricSpace/Rpow.lean`, `TauCeti/Topology/Semicontinuity/Approximation.lean`.

| File (under `Vendor/TauCeti/`) | sha256 of source | sha256 of vendored copy | status |
|---|---|---|---|
| `TauCeti/MeasureTheory/Function/Lp/LIntegralRpow.lean` | `b19a2031c71530002c6d9aef54c92235c4251ac18fff55c6e6933d0f957ba53c` | `1c178367b9c3d247f7149348da5a40971fe70e04cb553e30556c3b2743f18fbf` | modified |
| `TauCeti/MeasureTheory/Function/LpSeminorm/EDist.lean` | `69049cee0edc5ccc50483f967507c21ebbedd29ab05e08e35b78e753681217a6` | `b1c6cb6c8a7e496d632a9b7089ee494eec711d301096324e801ccdb1d91142c4` | modified |
| `TauCeti/MeasureTheory/Function/LpSeminorm/Lintegral.lean` | `fe65c9629007e3478e4a78c0241bad1daece72edbb5e8354cf83e94aa0044aee` | `b21ed77a7786b068db06bd24a59075fb21d5e1e6e3012590c4846bd2cf18a38c` | modified |
| `TauCeti/MeasureTheory/Function/Lusin.lean` | `57afc50a9dc6614afbe25d615274d042bcdc93b891a506af97bb46e6192f27b8` | `0cca3677eb09da317b9e62a0a9c17b361eb3c2e0540173c873745bccd4dadad9` | modified |
| `TauCeti/MeasureTheory/Measure/Dirac.lean` | `277f87d3bd652ff8ff23bdbedcb1ca22d9e962ae9d119d25e8547b46b8311c36` | `8a5ea5542d792e888113d330a4d9a2a7e647ca29c38aee177a6fb1a25a497689` | modified |
| `TauCeti/MeasureTheory/Measure/LowerSemicontinuousLintegral.lean` | `3446e9c2d2377c4751ccd49f0f15fb07f0020f127a9ca737dbd49f4b6bac9a96` | `3446e9c2d2377c4751ccd49f0f15fb07f0020f127a9ca737dbd49f4b6bac9a96` | identical |
| `TauCeti/MeasureTheory/Measure/ProbabilityMeasure/Map.lean` | `4939978133e36e99ac69d69ba095c667383ffa901b8e2c050c87f052e875c36c` | `4939978133e36e99ac69d69ba095c667383ffa901b8e2c050c87f052e875c36c` | identical |
| `TauCeti/MeasureTheory/Measure/Prod.lean` | `0f041ed1aabcce51d62638227d5c4d7b8447c283db8f419967e4ba5732b9bbaa` | `3a88572fd02957ba5ca970a4ef281c7f25dd5e9f29c1edf14698db42509250e7` | modified |
| `TauCeti/MeasureTheory/Measure/ProductKernel.lean` | `fab21abac92462680c7a9db2cf0598395d7b61a2006c53ceb51f5eb3b19e5627` | `e1744b5043725c4cb349f31c8be005f3e96c6698bcd887f11fb5dab4a13b3fa2` | modified |
| `TauCeti/MeasureTheory/Measure/Real.lean` | `64b95fbac44d0bf447b95d213ba4ba40ffca5941028ad22c23608b970c9b73e3` | `c1a1dc92016f5d47f4d66a4bf2d28f9489013190d081a2fc33c64f875037f497` | modified |
| `TauCeti/MeasureTheory/Measure/Typeclasses/Finite.lean` | `26f1d0e2d6b4b5043d709a375ce84d11725201a3a923f980bd2370387cac036d` | `2eefccb3bfde411444561d70508effb7590f42951d9ae2543464d92fbf63faca` | modified |
| `TauCeti/MeasureTheory/OptimalTransport/Compactness.lean` | `40dec2ec5b10aaaf5b75330f5ade24f0c17f545a777bb6ea90d1a4606dbce5c6` | `40dec2ec5b10aaaf5b75330f5ade24f0c17f545a777bb6ea90d1a4606dbce5c6` | identical |
| `TauCeti/MeasureTheory/OptimalTransport/Cost/Basic.lean` | `94ebb179f9a2af4c51d6a9cbcb50b1aec39d838ceb826c1bfb80818ebb9ec5e3` | `94ebb179f9a2af4c51d6a9cbcb50b1aec39d838ceb826c1bfb80818ebb9ec5e3` | identical |
| `TauCeti/MeasureTheory/OptimalTransport/Coupling.lean` | `05ebcc903f0502701d3c8245780e2c7eff2b3d7c625132ce2c81c204ad9d3445` | `e2f7e2f598695ba78c40b16368a0144413bcea44b77ffeb5ed939a676cc38965` | modified |
| `TauCeti/MeasureTheory/OptimalTransport/Existence/Basic.lean` | `0d45668e57fdac7dd1a416258a8ca0956a431e1b4364002e2bfdb1246360ab8b` | `0d45668e57fdac7dd1a416258a8ca0956a431e1b4364002e2bfdb1246360ab8b` | identical |
| `TauCeti/MeasureTheory/OptimalTransport/Gluing.lean` | `78ffc1afd54f7850bc39c3a2853a98efceb3e66d9669ad8bc5cbeff62fc46449` | `62c0a5194f9cd9134f1649b9afded04e0bad27e515e6b09e6a21c5c351df57c2` | modified |
| `TauCeti/MeasureTheory/OptimalTransport/GraphPlan/Basic.lean` | `e065e15a83fad50930a78523d1c964db7f17a3d5b2132db8cd2a8115b3ddc693` | `e065e15a83fad50930a78523d1c964db7f17a3d5b2132db8cd2a8115b3ddc693` | identical |
| `TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Basic.lean` | `25e6ad35dea0eae131cf1d7c6b08d27a1ece1875a02579cecabf093bb6c7a596` | `21d571920020ec14366b3d4699fa2f5e7ad6cf56e6f1e552bb247b7c5d75a0f2` | modified |
| `TauCeti/Probability/Kernel/Composition/MeasureCompProd.lean` | `e8d102437c49853867efff3c9c339fefdf93bc4d332436585dd57b8891dc78e8` | `cb095b5a5fae025203ed5e20d531ccb3c55f0fd2fc020568cbcee3a4f02a84b5` | modified |
| `TauCeti/Probability/Kernel/Disintegration/Countable.lean` | `f53edf40e3a81a18c3a3643c5d21420f952caba5cd8d2d9184851a974262c1e3` | `bd6a6e26a6842dba28bbe00428029a881a97f86b0f1bdea97d133f853c7d052f` | modified |
| `TauCeti/Topology/EMetricSpace/Rpow.lean` | `e111cba7954fae85b6e303f6f24b008fa965273092e744771b6e95a0cb6a96e4` | `e111cba7954fae85b6e303f6f24b008fa965273092e744771b6e95a0cb6a96e4` | identical |
| `TauCeti/Topology/Semicontinuity/Approximation.lean` | `c0d2706f172281290f6d9494e819b5f1ac77bab647d4641b7919cee793961c43` | `c0d2706f172281290f6d9494e819b5f1ac77bab647d4641b7919cee793961c43` | identical |
| `LICENSE` | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` | identical |
