import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqFamily
import TerminalFieldCoulomb.Cube.CubeMarkEstimates

/-!
# Decoupled test mollifier for the cube chain: definitions and plan (A92 refactor, STAGE 1)

## Why

The registered chain `cubeDens`/`cubeGp`/`m0` ... `cube_compensated_test_smooth` uses ONE radial
mollifier `ψ` both for the auxiliary drift/clip (`zetaAuxDrift ψ`, `potentialSmooth ψ`,
`clipTerm`, `presPathPotential ψ …`) and for the terminal test (`testH ψ a x ℓ`).  The source
(the corresponding source passage) uses `ψ = φ∗φ` in the interaction splitting and `K∗φ_a` in the test, and relies on
`ψ_a = φ_a∗φ_a` at the corresponding source passage/the corresponding source passage.  A92 rules: DECOUPLE.  Here `ψ` is the drift/clip mollifier,
`φ` the test mollifier, independent radial mollifiers (no `ψ = φ∗φ` is used anywhere in this
refactor; that identity enters only in `cube_signed_estimate`).

## Key structural fact (checked in this stage)

Every registered TEST-SIDE lemma is already stated for an arbitrary `IsRadialMollifier χ`, because
`χ` occurs only inside `testH χ a x ℓ` (and the registered `cubeGp … χ …` is
`presTransition … (testH χ a x ℓ) …`).  So the test-side statements apply UNCHANGED at `χ := φ`:
`cube_presTransition_mark`, `measurable_velGrad_presTransition_testH`,
`aemeasurable_velGrad_cubeGp`, `cubeGp_hasFDerivAt_vel_le`, `cubeExpMark_two_sided_le`, ... What
does NOT survive unchanged is (i) every statement that mentions BOTH the drift side and the test
(`cubeDens`, `pathPotential_presTransition_hyps_testH`, the weak-equation chain), and (ii) the
f₀-dependence of the constants (A90(B)): the registered `∃ C` are produced AFTER `hf₀` through
`pres_flow_volume_initial` although `pres_flow_volume_ball T M R c` already depends only on the
support radius `R` and sup bound `c`.

## Inventory and ψ-role classification (registered `Cube/` files on the path
`cubeDens/cubeGp/m0 → cube_compensated_test_smooth`)

TEST-SIDE ONLY (switch to φ; statements already generic in the mollifier, REUSE at χ := φ):
`CubeMarkConcrete.cube_presTransition_mark`; `CubeGpDeriv` (`cubeGp_hasFDerivAt_vel_le`,
`cubeGp_fderiv_vel_le`, `measurable_velGrad_*`, `aemeasurable_velGrad_cubeGp`);
`CubeExpMarkRatio` (`cubeExpMark_ratio_le(_cube)`: `Ch` depends only on the mollifier);
`CubePresFlowBounds`, `CubePresFlowLq` (flow bounds); `CubeMarkEstimates.cube_mark_estimates`;
`CubeCompBound.cubeCompSrc_le_cubeGp` (ψ in it is the clip ψ, `cubeGp` carries φ — to be
re-checked in Stage 3, expected reuse); `TestHC3`, `Prescribed/Test*`.
These need only a NEW f₀-uniform restatement (Stage 2), not a ψ-change.

DRIFT-SIDE ONLY (keep ψ; REUSE unchanged): `zetaAuxDrift`, `potentialSmooth`, `kernelSmooth`,
`clipTerm`, `ClipTermC2/Bridge`, `pathPotential` (clip), all `fluxJ/fluxC/srcS1/srcS2/retGen`,
`CubeLqObligations`, `CubeLqMajorant`, `CubeLqRegularAbs`, `CubeLqSrcMeas`, `CubeLqJointMeas`,
`CubeLqExhaust`, `CubeBarrier`, `CubeCoeffEventually`, `CubeAbsorbedSplit/Level/Data`
(abstract `CubeAbsorbedData` interface), `CubeLevelZero`, `CubeMarkVel`, `CubeS3Merge`,
`LqGeneralIdentity`, `Parameters*` (all abstract in `(G, w)`; no mollifier).

BOTH (ψ drift/clip + φ test; need a NEW decoupled version, copy-and-substitute of the registered
proof, test-side slots `testH ψ`/`cubeGp … ψ` ↦ `φ`, `cubeDens … ψ` ↦ `cubeDensD … ψ φ`):
* `PathPotentialPres.pathPotential_presTransition_hyps_testH` (clip ψ via `pathPotential ψ`, test
  `testH`; generic `pathPotential_presTransition_hyps` takes bounds on the test, so reusable).
* `CubeWeakConcrete` (`cubeDens` def, `cube_weak_concrete`), `CubeWeakConcreteGi`
  (`cube_weak_concrete_gi`), `CubeRelabelSym` (`cubeDens_relabel_integral`; one `testH`),
  `CubeWeakSym` (`cube_weak_concrete_sym`), `CubeWeakFull` (`cube_weak_concrete_full`).
* `CubeConcrete`, `CubeConcreteAll` (`cube_smooth_regularity_concrete(_all)`; clip ψ + `testH`).
* `CubeLqFamily` (`cubeGp` def; `cube_hweak_concrete`, `cube_lq_integrated_identity_lqRHS`; the
  abstract `cubeHc/Jc/Cc/S*c`, `LevelWeakEq`, `cube_hweak_of_full`, `abs_cubeCompSrc_le_of_hDgB`
  are generic in `(G, w)` and are REUSED), `CubeLqSmoothObl`, `CubeLqSmooth`, `CubeLqSmoothMaj`,
  `CubeLqGLSmooth`, `CubeGLSmoothIntegrability`.
* `CubePsiUnique` (`cube_Psi_unique`, `cubeDens_eq_of_inverse_flow`,
  `cube_*_GL_smooth_all`; the `*_congr` lemmas are generic and reused).
* `CubeLevelNormAll`, `CubeLevelWeightInt`, `CubeLevelRep` (`cube_level_representation`).
* `CubeInitialExpMass` (`cube_initial_exp_mass_le(_param)`: test φ, mean-field `f₀`),
  `CubeInitialLevelNorm` (`cube_initial_level_norm_le`: φ in test, ψ in `potentialSmooth`),
  `CubeInitialMk` (`cubeDens_zero`, `cube_initial_Mk_le`), `CubeDensRegular`
  (`cube_dens_regular`), `CubeAbsorbedTime` (`cube_absorbed_data_time`), `CubeAbsorbedFamily`
  (`cube_absorbed_data`, `cube_absorbed_scalars_eventually` generic), `CubeCompensatedTest`
  (`cube_compensated_test_smooth`).

## f₀-dependence (A90(B)) — design

Constants are to be exposed as `∃ C, ∀ f₀, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
(∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) → …`, i.e. depending only on `(T, R, c, φ, M, B)` (support radius `R`,
sup bound `c`), and genuinely on nothing else of `f₀` (`∫ f₀ = 1`, nonnegativity, continuity are
qualitative hypotheses inside `IsAdmissibleDatum`).  Where a constant needs more it is a visible
parameter.  The (R, c)-uniform marginal bound already exists upstream as `pres_flow_volume_ball`.

## Staged file list (new files only, `TerminalFieldCoulomb/Cube/Dec/`), all built

1. `Dec/Defs` (this file): `cubeDensD`, `cubeGpD`, `cubeM0D`; `φ = ψ` specialization lemmas (`rfl`).
2. `Dec/PresFlowUnif`: `pres_flow_volume_initial_bochner_unif`, `cube_prescribed_flow_bounds_unif`,
   `cube_prescribed_flow_lq_bounds_unif` (constants depend only on `T, R, c, φ, M, B`).
3. `Dec/MarkUnif`: `cubeGp_hasFDerivAt_vel_le_unif`, `cubeGp_fderiv_vel_le_unif`,
   `cubeExpMark_ratio_le_unif`, `cubeExpMark_ratio_le_cube_unif`, `aemeasurable_velGrad_cubeGpD`,
   `cube_presTransition_mark_D`, `cube_mark_estimates_unif`.
4. `Dec/PathPotential`: `pathPotential_presTransition_hyps_testHD` (clip ψ, test φ).
5. `Dec/WeakConcrete`: `cube_weak_concrete_D`;  `Dec/ConcreteAll`: `cube_smooth_regularity_concrete_all_D`;
   `Dec/WeakChain`: `cubeDensD_relabel_integral`, `cube_weak_concrete_gi_D`,
   `cube_weak_concrete_sym_D`, `cube_weak_concrete_full_D`.
6. `Dec/LqFamily`: `cube_hweak_concrete_D`, `cube_lq_integrated_identity_lqRHS_D`;
   `Dec/LqChain`: `cube_smooth_obligations_D`, `cube_lq_integrated_identity_lqRHS_smooth_D`,
   `..._smooth_maj_D`, `cube_lq_integrated_identity_GL_smooth_D`, `cube_GL_smooth_integrability_D`.
7. `Dec/PsiUnique`: `cubeDensD_eq_of_inverse_flow`, `cube_lq_integrated_identity_GL_smooth_all_D`,
   `cube_GL_smooth_integrability_all_D`;  `Dec/LevelRep`: `cube_levelNormQ_eq_all_D`,
   `cube_levelWeight_rpow_integrable_D`, `cube_level_representation_D`.
8. `Dec/Initial`: `cube_initial_exp_mass_le_unif`, `cube_initial_exp_mass_le_param_unif`,
   `cube_initial_level_norm_le_unif`, `cubeDensD_zero`, `cube_initial_Mk_le_unif`.
9. `Dec/Absorbed`: `cube_dens_regular_D`, `cube_absorbed_data_time_D`, `cube_absorbed_data_D`
   (C, Cδ and the eventual threshold independent of `f₀` beyond `(r, Mf)`).
10. `Dec/CompensatedTest`: `cube_compensated_test_smooth_D` (`A₀` before `N` and `f₀`; depends only on
    `t, r, Mf, Lx, ψ, φ, M, B`; `Lx` separate from `Lc`).

Remaining outside this refactor (not started here): `cube_signed_estimate` (where `ψ_a = φ_a∗φ_a`,
`ψ = φ∗φ` is first used), `cube_riesz_repr`, the `j`-limit/ζ-removal passage, and the consumer glue
`cube_compensated_test` (non-smooth data).  Each `_D` statement at `φ = ψ` has the registered shape
(`cubeDensD_self`, `cubeGpD_self`, `cubeM0D_self`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- The decoupled concrete path-weighted density `F_N(s)`: drift and clip use the mollifier `ψ`
(`zetaAuxDrift ψ`, `presPathPotential ψ …`), the terminal test uses the independent radial
mollifier `φ` (`testH φ a x ℓ`).  At `φ = ψ` this is `cubeDens`. -/
noncomputable def cubeDensD {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {N : ℕ}
    (ψ φ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ) (ρ : Space → ℝ)
    (E : ℝ → Space → Space) (ν : ℝ) (χ η : ℝ → ℝ) (R p : ℝ) (f₀ : Phase → ℝ)
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space)
    (x : Space) (ℓ : Fin 3) (d T : ℝ) (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) (s : ℝ) : PS N → ℝ :=
  pathWeightedDens P (preparedDensityPS (N := N) χ η R p f₀) (Ψ s)
    (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν)
    (presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH φ a x ℓ) T) W d s

/-- The decoupled compensator profile `u(s, z) = P_{s,T} h`, `h = (K∗φ_a)^ℓ(x − ·)`
(`testH φ a x ℓ`).  It does not involve the drift mollifier `ψ`. -/
noncomputable def cubeGpD {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space)
    (φ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (T : ℝ) : ℝ → Phase1 → ℝ :=
  fun s z => presTransition P₂ Bm ν (spaceMollify ρ E) s T (testH φ a x ℓ) (toPhaseL z)

/-- The decoupled centering constant `m₀ = ∫ f₀ u(0)`, `u(0) = P_{0,t} (testH φ a x ℓ)`. -/
noncomputable def cubeM0D {Ω₂ : Type u} [MeasurableSpace Ω₂] (f₀ : Phase → ℝ) (P₂ : Measure Ω₂)
    (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space)
    (φ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (t : ℝ) : ℝ :=
  ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t (testH φ a x ℓ) y

/-- `cubeGpD` is the registered `cubeGp` with the test mollifier in the mollifier slot. -/
theorem cubeGpD_eq_cubeGp {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space)
    (φ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (T : ℝ) :
    cubeGpD P₂ Bm ν ρ E φ a x ℓ T = cubeGp P₂ Bm ν ρ E φ a x ℓ T := rfl

/-- **Specialization, profile**: `cubeGpD` at `φ = ψ` is the tied `cubeGp`. -/
theorem cubeGpD_self {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space)
    (ψ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (T : ℝ) :
    cubeGpD P₂ Bm ν ρ E ψ a x ℓ T = cubeGp P₂ Bm ν ρ E ψ a x ℓ T := rfl

/-- **Specialization, density**: `cubeDensD` at `φ = ψ` is the tied `cubeDens`. -/
theorem cubeDensD_self {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {N : ℕ}
    (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ) (ρ : Space → ℝ)
    (E : ℝ → Space → Space) (ν : ℝ) (χ η : ℝ → ℝ) (R p : ℝ) (f₀ : Phase → ℝ)
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space)
    (x : Space) (ℓ : Fin 3) (d T : ℝ) (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) :
    cubeDensD P ψ ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ =
      cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ := rfl

/-- **Specialization, centering constant**: `cubeM0D` at `φ = ψ` is the registered `m₀`. -/
theorem cubeM0D_self {Ω₂ : Type u} [MeasurableSpace Ω₂] (f₀ : Phase → ℝ) (P₂ : Measure Ω₂)
    (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space)
    (ψ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (t : ℝ) :
    cubeM0D f₀ P₂ Bm ν ρ E ψ a x ℓ t =
      ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t (testH ψ a x ℓ) y := rfl

/-- Unfolding of `cubeDensD` (drift and clip at `ψ`, test at `φ`), used by every later stage. -/
theorem cubeDensD_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {N : ℕ}
    (ψ φ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ) (ρ : Space → ℝ)
    (E : ℝ → Space → Space) (ν : ℝ) (χ η : ℝ → ℝ) (R p : ℝ) (f₀ : Phase → ℝ)
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space)
    (x : Space) (ℓ : Fin 3) (d T : ℝ) (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) (s : ℝ) :
    cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s =
      pathWeightedDens P (preparedDensityPS (N := N) χ η R p f₀) (Ψ s)
        (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν)
        (presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH φ a x ℓ) T) W d s := rfl

end TerminalFieldCoulomb.Cube
