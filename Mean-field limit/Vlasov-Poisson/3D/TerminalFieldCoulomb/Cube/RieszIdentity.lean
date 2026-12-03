import Mathlib
import TerminalFieldCoulomb.Cube.RieszQ
import TerminalFieldCoulomb.Cube.CubeRieszBridge
import TerminalFieldCoulomb.Hierarchy.JLimitPresGrad
import TerminalFieldCoulomb.Prescribed.TestC2
import TerminalFieldCoulomb.Cube.OccupationTransition

/-!
# The Riesz identity `(cube:Riesz)` (manuscript the corresponding source passage)

For the signed response (the corresponding source passage)
`(T_{s,t}c)^ℓ(x) = N⁻¹ ∑ᵢ cᵢ · ∇_v P_{s,t}[(K∗φ_a)^ℓ(x - ·)](Zᵢ)` (`rieszT`) and the vector field
`Q_{s,t}` of the corresponding source passage (`rieszQ`), the identity `(T_{s,t}c)^ℓ = -∑_j (∂_jK^ℓ) ∗ Q^j_{s,t}` holds at every
point `x`, with `(∂_jK^ℓ) ∗ g = dKconv j ℓ g = ∫ K^ℓ(y) ∂_jg(x - y) dy` the operator of
`cube_multiplier` (`cube_riesz_identity`).  This is stronger than the distributional statement of
the source.

Ingredients:
* `fderiv_kernelSmooth_apply`: `∂_j (K∗φ_a)^ℓ = (∂_jK^ℓ) ∗ φ_a` (`dKconv j ℓ (mollScale φ a)`);
* `hasFDerivAt_rieszQ_comp`: `Q^j` is differentiable, derivative under the expectation;
* Fubini over `(y, ω)` and the explicit gradient `hasFDerivAt_presTransition_gp`.

Auxiliary results for `rieszQ`: `integrable_rieszQ_integrand` (the integrand is integrable,
so `rieszQ` is the genuine expectation), `differentiable_rieszQ_apply`, `continuous_rieszQ`,
`rieszWeight_nonneg`, `rieszWeight_toLp_eq_occU` (R3).  The identity holds for every `s ≤ t`.
Not in this file: `Q^j ∈ C¹` with `Q^j`, `∂_jQ^j` bounded and integrable (needed to pass to the
bounded `L^p` extension via `cube_riesz_C1_bridge`).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Convolution
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey

theorem locallyIntegrable_Kc (w : Space) : LocallyIntegrable (Kc w) := by
  rw [locallyIntegrable_iff]
  intro k hk
  exact (locallyIntegrable_coulombForce.integrableOn_isCompact hk).const_inner w

theorem Kc_single_apply (ℓ : Fin 3) (y : Space) :
    Kc (EuclideanSpace.single ℓ 1) y = coulombForce y ℓ := by
  simp [Kc, EuclideanSpace.inner_single_left]

/-- The `ℓ`-th component of `K∗φ_a` is the convolution `K^ℓ ∗ φ_a`. -/
theorem kernelSmooth_apply_eq_conv {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) (ℓ : Fin 3) :
    (fun w => kernelSmooth φ a w ℓ) =
      (Kc (EuclideanSpace.single ℓ 1)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (mollScale φ a) := by
  funext w
  have hi := hφ.integrable_kernelSmooth_integrand ha w
  unfold kernelSmooth
  have e1 : (∫ y, mollScale φ a y • coulombForce (w - y)) ℓ =
      ∫ y, (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ) (mollScale φ a y • coulombForce (w - y)) :=
    ((EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).integral_comp_comm hi).symm
  rw [e1, convolution_def]
  rw [← integral_sub_left_eq_self _ volume w]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [Kc_single_apply, mul_comm]

/-- **`∂_j (K∗φ_a)^ℓ = (∂_jK^ℓ) ∗ φ_a`**: the derivative of the mollified kernel, as the operator
`dKconv` of `cube_multiplier` applied to `φ_a`. -/
theorem fderiv_kernelSmooth_apply {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) (j ℓ : Fin 3) (w : Space) :
    fderiv ℝ (kernelSmooth φ a) w (EuclideanSpace.single j 1) ℓ =
      dKconv j ℓ (mollScale φ a) w := by
  have hcs := hφ.hasCompactSupport_mollScale ha
  have hc1 : ContDiff ℝ 1 (mollScale φ a) := (hφ.contDiff_mollScale a).of_le (by simp)
  have hconv := hcs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_Kc (EuclideanSpace.single ℓ 1)) hc1 w
  rw [← kernelSmooth_apply_eq_conv hφ ha ℓ] at hconv
  have hK : DifferentiableAt ℝ (kernelSmooth φ a) w :=
    ((hφ.contDiff_kernelSmooth ha).differentiable (by simp)) w
  have h2 : HasFDerivAt (fun w => kernelSmooth φ a w ℓ)
      ((EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).comp (fderiv ℝ (kernelSmooth φ a) w)) w :=
    (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).hasFDerivAt.comp w hK.hasFDerivAt
  have huniq := h2.unique hconv
  have e : fderiv ℝ (kernelSmooth φ a) w (EuclideanSpace.single j 1) ℓ =
      ((EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).comp (fderiv ℝ (kernelSmooth φ a) w))
        (EuclideanSpace.single j 1) := rfl
  rw [e, huniq, convolution_def]
  have hdc : HasCompactSupport (fderiv ℝ (mollScale φ a)) := hcs.fderiv (𝕜 := ℝ)
  have hex := hdc.convolutionExists_right ((ContinuousLinearMap.lsmul ℝ ℝ).precompR Space)
    (locallyIntegrable_Kc (EuclideanSpace.single ℓ 1))
    ((hφ.contDiff_mollScale a).continuous_fderiv (by simp)) w
  rw [ContinuousLinearMap.integral_apply hex]
  unfold dKconv
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp

/-! ### A uniform bound for `|K^w| ∗ |u|` -/

theorem abs_Kc_mul_shift_le (w x : Space) {u : Space → ℝ} {M : ℝ} (hb : ∀ z, |u z| ≤ M)
    (y : Space) : |Kc w y * u (x - y)| ≤
      ‖w‖ * (M * (closedBall (0 : Space) 1).indicator (fun y => ‖coulombForce y‖) y +
        |u (x - y)|) := by
  have hKy : |Kc w y| ≤ ‖w‖ * ‖coulombForce y‖ := abs_real_inner_le_norm _ _
  have hub : |u (x - y)| ≤ M := hb _
  rw [abs_mul]
  by_cases hy : y ∈ closedBall (0 : Space) 1
  · rw [indicator_of_mem hy]
    calc |Kc w y| * |u (x - y)| ≤ (‖w‖ * ‖coulombForce y‖) * M := by gcongr
      _ ≤ _ := by
        have := abs_nonneg (u (x - y))
        nlinarith [norm_nonneg w, norm_nonneg (coulombForce y), mul_nonneg (norm_nonneg w) this]
  · rw [indicator_of_notMem hy]
    have hy1 : 1 ≤ ‖y‖ := by
      by_contra h
      exact hy (by simpa using (not_le.1 h).le)
    have hKl : ‖coulombForce y‖ ≤ 1 := by
      rw [Potential.norm_coulombForce]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hy1)
    calc |Kc w y| * |u (x - y)| ≤ (‖w‖ * 1) * |u (x - y)| := by
          gcongr; exact hKy.trans (by gcongr)
      _ = _ := by ring

theorem integral_abs_Kc_mul_shift_le (w x : Space) {u : Space → ℝ} (hu : Integrable u) {M : ℝ}
    (hb : ∀ z, |u z| ≤ M) :
    ∫ y, |Kc w y * u (x - y)| ≤
      ‖w‖ * (M * (∫ y in closedBall (0 : Space) 1, ‖coulombForce y‖) + ∫ z, |u z|) := by
  have hK : IntegrableOn (fun y => ‖coulombForce y‖) (closedBall (0 : Space) 1) :=
    (locallyIntegrable_coulombForce.integrableOn_isCompact (isCompact_closedBall 0 1)).norm
  have hu' : Integrable (fun y => u (x - y)) := hu.comp_sub_left x
  have hI1 : Integrable (fun y => M * (closedBall (0 : Space) 1).indicator
      (fun y => ‖coulombForce y‖) y) :=
    (hK.integrable_indicator measurableSet_closedBall).const_mul M
  have hdom : Integrable (fun y => ‖w‖ * (M * (closedBall (0 : Space) 1).indicator
      (fun y => ‖coulombForce y‖) y + |u (x - y)|)) := (hI1.add hu'.abs).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) hdom
    (Eventually.of_forall fun y => abs_Kc_mul_shift_le w x hb y)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add hI1 hu'.abs, integral_const_mul,
    integral_indicator measurableSet_closedBall]
  rw [integral_sub_left_eq_self (fun z => |u z|) volume x]

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Fubini step.** For `g` bounded measurable, `Y` measurable and `u` bounded, integrable and
continuous, `y ↦ K^ℓ(y) 𝔼[g u(x - y - Y)]` is integrable and its integral is
`𝔼[g ∫ K^ℓ(y) u(x - Y - y) dy]`. -/
theorem integral_Kc_mul_expect (w x : Space) {g : Ω → ℝ} (hg : Measurable g) {A : ℝ}
    (hgb : ∀ ω, |g ω| ≤ A) {Y : Ω → Space} (hY : Measurable Y) {u : Space → ℝ}
    (huc : Continuous u) (hu : Integrable u) {M : ℝ} (hb : ∀ z, |u z| ≤ M) :
    Integrable (fun y => Kc w y * ∫ ω, g ω * u (x - y - Y ω) ∂P) ∧
      ∫ y, Kc w y * ∫ ω, g ω * u (x - y - Y ω) ∂P =
        ∫ ω, g ω * (∫ y, Kc w y * u (x - Y ω - y)) ∂P := by
  set F : Ω × Space → ℝ := fun p => Kc w p.2 * (g p.1 * u (x - p.2 - Y p.1)) with hF
  have hFm : Measurable F :=
    ((measurable_Kc w).comp measurable_snd).mul ((hg.comp measurable_fst).mul
      (huc.measurable.comp ((measurable_const.sub measurable_snd).sub (hY.comp measurable_fst))))
  set C0 : ℝ := ‖w‖ * (M * (∫ y in closedBall (0 : Space) 1, ‖coulombForce y‖) + ∫ z, |u z|)
  have hsec : ∀ ω, (fun y => F (ω, y)) = fun y => g ω * (Kc w y * u ((x - Y ω) - y)) := by
    intro ω; funext y; simp only [hF, sub_right_comm x y (Y ω)]; ring
  have hFi : Integrable F (P.prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω => ?_, ?_⟩
    · rw [hsec]
      exact (integrable_Kc_mul_shift w (x - Y ω) hu hb).const_mul _
    · refine Integrable.mono' (integrable_const (A * C0))
        hFm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [show ∀ y, F (ω, y) = g ω * (Kc w y * u (x - Y ω - y)) from
        fun y => congrFun (hsec ω) y, norm_mul, Real.norm_eq_abs]
      rw [integral_const_mul]
      have h1 := integral_abs_Kc_mul_shift_le w (x - Y ω) hu hb
      simp only [abs_mul] at h1
      exact mul_le_mul (hgb ω) h1 (integral_nonneg fun _ => by positivity)
        ((abs_nonneg _).trans (hgb ω))
  have hInt := hFi.integral_prod_right
  have e1 : ∀ y, (∫ ω, F (ω, y) ∂P) = Kc w y * ∫ ω, g ω * u (x - y - Y ω) ∂P := fun y => by
    simp only [hF]; rw [integral_const_mul]
  refine ⟨by simpa only [e1] using hInt, ?_⟩
  have hsw := integral_integral_swap (μ := P) (ν := volume) (f := fun ω y => F (ω, y)) hFi
  simp only [e1] at hsw
  rw [← hsw]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [hsec ω]
  rw [integral_const_mul]

/-- **Differentiation under the expectation.** `z ↦ 𝔼[g θ(z - Y)]` for `θ ∈ C¹` with bounded
derivative and `g` bounded measurable. -/
theorem hasFDerivAt_expect_shift {g : Ω → ℝ} (hg : Measurable g) {A : ℝ}
    (hgb : ∀ ω, |g ω| ≤ A) {Y : Ω → Space} (hY : Measurable Y) {θ : Space → ℝ}
    (hθ : ContDiff ℝ 1 θ) {M M₁ : ℝ} (hθb : ∀ z, |θ z| ≤ M) (hθ1 : ∀ z, ‖fderiv ℝ θ z‖ ≤ M₁)
    (z : Space) :
    HasFDerivAt (fun z => ∫ ω, g ω * θ (z - Y ω) ∂P)
      (∫ ω, g ω • fderiv ℝ θ (z - Y ω) ∂P) z := by
  have hθd : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => A * M₁)
    (F := fun z ω => g ω * θ (z - Y ω)) (F' := fun z ω => g ω • fderiv ℝ θ (z - Y ω)) univ_mem
    (Eventually.of_forall fun z => (hg.mul (hθ.continuous.measurable.comp
      (measurable_const.sub hY))).aestronglyMeasurable)
    (Integrable.mono' (integrable_const (A * M)) (hg.mul (hθ.continuous.measurable.comp
      (measurable_const.sub hY))).aestronglyMeasurable (Eventually.of_forall fun ω => by
        show ‖g ω * θ (z - Y ω)‖ ≤ A * M
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hgb ω) (hθb _) (abs_nonneg _) ((abs_nonneg _).trans (hgb ω))))
    ((hg.smul (hθd.measurable.comp (measurable_const.sub hY))).aestronglyMeasurable)
    (Eventually.of_forall fun ω z _ => ?_) (integrable_const _)
    (Eventually.of_forall fun ω z _ => ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hgb ω) (hθ1 _) (norm_nonneg _) ((abs_nonneg _).trans (hgb ω))
  · have h1 : HasFDerivAt (fun z => θ (z - Y ω)) (fderiv ℝ θ (z - Y ω)) z := by
      have := ((hθ.differentiable (by simp)) (z - Y ω)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const (Y ω))
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact h1.const_mul (g ω)

end Expectation

/-! ### The signed response and the prescribed-flow ingredients -/

/-- A linear map's `ℓ`-th output component, expanded in the coordinates of its argument. -/
theorem clm_apply_eq_sum_single (L : Space →L[ℝ] Space) (u : Space) (ℓ : Fin 3) :
    L u ℓ = ∑ j, u j * L (EuclideanSpace.single j 1) ℓ := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
  simp [map_sum, map_smul]

/-- The gradient of the terminal test `h(y, v) = (K∗φ_a)^ℓ(x - y)`:
`Dh(p)[v] = -D(K∗φ_a)^ℓ(x - p.pos)[v.pos]`. -/
theorem fderiv_testH_apply {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a)
    (x : Space) (ℓ : Fin 3) (p v : Phase) :
    fderiv ℝ (testH φ a x ℓ) p v = -(fderiv ℝ (kernelSmooth φ a) (x - p.pos) (posL v) ℓ) := by
  have hK : DifferentiableAt ℝ (kernelSmooth φ a) (x - posL p) :=
    ((hφ.contDiff_kernelSmooth ha).differentiable (by simp)) _
  have h1 : HasFDerivAt (fun p : Phase => x - posL p) (-posL) p := posL.hasFDerivAt.const_sub x
  have h2 := (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).hasFDerivAt.comp p (hK.hasFDerivAt.comp p h1)
  have e : testH φ a x ℓ = fun p => (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ)
      (kernelSmooth φ a (x - posL p)) := rfl
  have e2 : (fun p => (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ)
      (kernelSmooth φ a (x - posL p))) =
      ⇑(EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ) ∘ kernelSmooth φ a ∘ fun p => x - posL p := rfl
  rw [e, e2, h2.fderiv]
  simp

section Flow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} {E : ℝ → Space → Space}
  {DE : ℝ → Space → Space →L[ℝ] Space} {φ : Space → ℝ}

/-- **The signed response `T_{s,t}c`** (the corresponding source passage):
`(T_{s,t}c)^ℓ(x) = N⁻¹ ∑ᵢ cᵢ · ∇_v P_{s,t}[(K∗φ_a)^ℓ(x - ·)](Zᵢ)`, where
`cᵢ · ∇_v F(z) = DF(z)[(0, cᵢ)]`. -/
noncomputable def rieszT (P : Measure Ω) (Bm : ℝ≥0 → Ω → Space) (ν : ℝ)
    (E : ℝ → Space → Space) (φ : Space → ℝ) (a s t : ℝ) (N : ℕ) (Z : Fin N → Phase)
    (c : Fin N → Space) (x : Space) (ℓ : Fin 3) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, fderiv ℝ (presTransition P Bm ν E s t (testH φ a x ℓ)) (Z i) (velIn (c i))

omit [IsProbabilityMeasure P] in
theorem rieszWeight_nonneg (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (s t : ℝ)
    (z : Phase) (x : Space) : 0 ≤ rieszWeight P Bm ν E φ a s t z x :=
  integral_nonneg fun _ => hφ.mollScale_nonneg ha _

omit [IsProbabilityMeasure P] in
theorem rieszWeight_toLp_eq_occU (a s t : ℝ) (z : Hierarchy.Phase1) (x : Space) :
    rieszWeight P Bm ν E φ a s t (WithLp.toLp 2 z) x = occU P Bm ν E s t φ a x z := rfl

omit [IsProbabilityMeasure P] in
theorem measurable_flowPos {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp)
    (hE : IsLipSpaceField E) (s t : ℝ) (z : Phase) :
    Measurable fun ω => (presFlow E (gp ω) s z t).pos :=
  (posL.continuous.comp (continuous_presFlow_path hE s t z)).measurable.comp hgp

omit [IsProbabilityMeasure P] in
/-- `ω ↦ D_vY_t[c] = posL (D_zΨ_{s,t}(z) (0, c))` is measurable (along a measurable path version). -/
theorem measurable_flowVelDeriv {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp)
    (hE : IsC1SpaceField E DE) (s t : ℝ) (z : Phase) (v : Space) :
    Measurable fun ω => posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z (velIn v)) := by
  have hm := Prescribed.measurable_fderiv_of_param
    (H := fun ω z => presFlow E (gp ω) s z t)
    (fun z => (continuous_presFlow_path hE.toIsLipSpaceField s t z).measurable.comp hgp)
    (fun ω z => (Hierarchy.hasFDerivAt_presFlow_jacobian hE (gp ω).continuous s t z
      ).differentiableAt) z
  exact posL.continuous.measurable.comp
    ((ContinuousLinearMap.apply ℝ Phase (velIn v)).continuous.measurable.comp hm)

theorem norm_flowVelDeriv_le (hE : IsC1SpaceField E DE) {w : ℝ → Space} (hw : Continuous w)
    {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) {s t : ℝ} (hst : s ≤ t) (z : Phase)
    (v : Space) :
    ‖posL (fderiv ℝ (fun z => presFlow E w s z t) z (velIn v))‖ ≤
      (t - s) * Real.exp ((1 + B) * (t - s)) * ‖v‖ := by
  obtain ⟨J, hJ, -, hJpos⟩ := pres_first_variation hE hw hB hDE hst z
  rw [hJ.fderiv]
  exact ((posL.comp (J.comp velIn)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hJpos (norm_nonneg _))

end Flow

/-! ### Bounds for `∂_jφ_a` and `(∂_jK^ℓ) ∗ φ_a` -/

theorem dmoll_facts {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a)
    (j : Fin 3) :
    Continuous (fun z => fderiv ℝ (mollScale φ a) z (EuclideanSpace.single j 1)) ∧
      Integrable (fun z => fderiv ℝ (mollScale φ a) z (EuclideanSpace.single j 1)) ∧
      ∃ M, ∀ z, |fderiv ℝ (mollScale φ a) z (EuclideanSpace.single j 1)| ≤ M := by
  have hcs := hφ.hasCompactSupport_mollScale ha
  have hd : Continuous (fderiv ℝ (mollScale φ a)) :=
    (hφ.contDiff_mollScale a).continuous_fderiv (by simp)
  have hc : Continuous (fun z => fderiv ℝ (mollScale φ a) z (EuclideanSpace.single j 1)) :=
    hd.clm_apply continuous_const
  have hcs' : HasCompactSupport
      (fun z => fderiv ℝ (mollScale φ a) z (EuclideanSpace.single j 1)) :=
    (hcs.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Space →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) (by simp)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs'
  exact ⟨hc, hc.integrable_of_hasCompactSupport hcs', M, fun z => by
    simpa [Real.norm_eq_abs] using hM z⟩

theorem exists_bound_fderiv_mollScale {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) : ∃ M, ∀ z, ‖fderiv ℝ (mollScale φ a) z‖ ≤ M :=
  ((hφ.contDiff_mollScale a).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hφ.hasCompactSupport_mollScale ha).fderiv (𝕜 := ℝ))

theorem dKconv_mollScale_facts {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a)
    (j ℓ : Fin 3) :
    Continuous (dKconv j ℓ (mollScale φ a)) ∧ ∃ C, ∀ w, |dKconv j ℓ (mollScale φ a) w| ≤ C := by
  obtain ⟨hc, hi, M, hM⟩ := dmoll_facts hφ ha j
  refine ⟨?_, ?_⟩
  · have e : dKconv j ℓ (mollScale φ a) =
        fun w => fderiv ℝ (kernelSmooth φ a) w (EuclideanSpace.single j 1) ℓ :=
      funext fun w => (fderiv_kernelSmooth_apply hφ ha j ℓ w).symm
    rw [e]
    have hd : Continuous (fderiv ℝ (kernelSmooth φ a)) :=
      (hφ.contDiff_kernelSmooth ha).continuous_fderiv (by simp)
    exact (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).continuous.comp (hd.clm_apply continuous_const)
  · refine ⟨_, fun w => (abs_integral_le_integral_abs).trans
      (integral_abs_Kc_mul_shift_le (EuclideanSpace.single ℓ 1) w hi hM)⟩

section FlowIdentity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} {E : ℝ → Space → Space}
  {DE : ℝ → Space → Space →L[ℝ] Space} {φ : Space → ℝ}

/-- **the integrand of `rieszQ` is integrable** (so the Bochner integral in `rieszQ` is the
genuine expectation). -/
theorem integrable_rieszQ_integrand (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (z : Phase) (v x : Space) :
    Integrable (fun ω => mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s z t).pos) •
      posL (fderiv ℝ (fun z => presFlow E (noisePath Bm ν ω) s z t) z (velIn v))) P := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  have hm : Measurable fun ω => mollScale φ a (x - (presFlow E (gp ω) s z t).pos) •
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z (velIn v)) :=
    ((hφ.continuous_mollScale a).measurable.comp (measurable_const.sub
      (measurable_flowPos hgp hE.toIsLipSpaceField s t z))).smul
      (measurable_flowVelDeriv hgp hE s t z v)
  have hI : Integrable (fun ω => mollScale φ a (x - (presFlow E (gp ω) s z t).pos) •
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z (velIn v))) P := by
    refine Integrable.mono' (integrable_const (M * ((t - s) * Real.exp ((1 + B) * (t - s)) *
      ‖v‖))) hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hM _) (norm_flowVelDeriv_le hE (gp ω).continuous hB hDE hst z v)
      (norm_nonneg _) ((abs_nonneg _).trans (hM 0))
  refine hI.congr ?_
  filter_upwards [hgpe] with ω hω
  simp only [hω]

/-- The `j`-th component of `Q` along a measurable path version `gp` of the noise. -/
theorem rieszQ_apply_eq_gp (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp)
    (hgpe : ∀ᵐ ω ∂P, ⇑(gp ω) = noisePath Bm ν ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (x : Space) (j : Fin 3) :
    rieszQ P Bm ν E φ a s t N Z c x j = (N : ℝ)⁻¹ * ∑ i, ∫ ω,
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j *
        mollScale φ a (x - (presFlow E (gp ω) s (Z i) t).pos) ∂P := by
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  have hI : ∀ i, Integrable (fun ω => mollScale φ a (x - (presFlow E (gp ω) s (Z i) t).pos) •
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i)))) P := fun i => by
    have hm : Measurable fun ω => mollScale φ a (x - (presFlow E (gp ω) s (Z i) t).pos) •
        posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) :=
      ((hφ.continuous_mollScale a).measurable.comp (measurable_const.sub
        (measurable_flowPos hgp hE.toIsLipSpaceField s t (Z i)))).smul
        (measurable_flowVelDeriv hgp hE s t (Z i) (c i))
    refine Integrable.mono' (integrable_const (M * ((t - s) * Real.exp ((1 + B) * (t - s)) *
      ‖c i‖))) hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hM _) (norm_flowVelDeriv_le hE (gp ω).continuous hB hDE hst (Z i) (c i))
      (norm_nonneg _) ((abs_nonneg _).trans (hM 0))
  have hcongr : ∀ i, (∫ ω, mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s (Z i) t).pos) •
      posL (fderiv ℝ (fun z => presFlow E (noisePath Bm ν ω) s z t) (Z i) (velIn (c i))) ∂P) =
      ∫ ω, mollScale φ a (x - (presFlow E (gp ω) s (Z i) t).pos) •
        posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) ∂P := fun i => by
    refine integral_congr_ae ?_
    filter_upwards [hgpe] with ω hω
    simp only [hω]
  unfold rieszQ
  simp only [hcongr]
  have hc : ∀ i, (∫ ω, mollScale φ a (x - (presFlow E (gp ω) s (Z i) t).pos) •
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) ∂P) j =
      ∫ ω, posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j *
        mollScale φ a (x - (presFlow E (gp ω) s (Z i) t).pos) ∂P := fun i => by
    have := ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).integral_comp_comm (hI i)).symm
    refine this.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
    simp [mul_comm]
  simp only [← hc]
  simp

/-- **The velocity gradient of `P_{s,t}h`** (step 1 of `(cube:Riesz)`):
`∇_v P_{s,t}[(K∗φ_a)^ℓ(x - ·)](z) · v = -𝔼 ∑_j (D_vY_t[v])^j ((∂_jK^ℓ) ∗ φ_a)(x - Y_t)`. -/
theorem fderiv_presTransition_testH_vel (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp)
    (hgpe : ∀ᵐ ω ∂P, ⇑(gp ω) = noisePath Bm ν ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (x : Space) (ℓ : Fin 3) (z : Phase) (v : Space) :
    fderiv ℝ (presTransition P Bm ν E s t (testH φ a x ℓ)) z (velIn v) =
      ∫ ω, -∑ j, posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z (velIn v)) j *
        dKconv j ℓ (mollScale φ a) (x - (presFlow E (gp ω) s z t).pos) ∂P := by
  obtain ⟨Ch, -, hCh⟩ := testH_C2 hφ
  obtain ⟨h2, hb0, hb1, -⟩ := hCh a ha x ℓ
  have h1 : ContDiff ℝ 1 (testH φ a x ℓ) := h2.of_le (by norm_num)
  have hD := Hierarchy.hasFDerivAt_presTransition_gp hgp hgpe hE hB hDE h1 hb0 hb1 hst z
  rw [hD.fderiv]
  have hInt : Integrable (fun ω => (fderiv ℝ (testH φ a x ℓ) (presFlow E (gp ω) s z t)).comp
      (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z)) P := by
    refine Integrable.mono' (integrable_const (Ch * (a ^ 3)⁻¹ * Real.exp ((1 + B) * (t - s))))
      (Hierarchy.measurable_presGrad_gp hgp hE h1 s t z).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Hierarchy.fderiv_presFlow_eq hE (gp ω).continuous]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hb1 _)
      (Hierarchy.norm_jac_le hE (gp ω).continuous hB hDE hst z t ⟨hst, le_rfl⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hb1 0)))
  rw [ContinuousLinearMap.integral_apply hInt]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_testH_apply hφ ha, clm_apply_eq_sum_single]
  simp only [fderiv_kernelSmooth_apply hφ ha]

/-- **`(∂_jK^ℓ) ∗ Q^j`** (steps 2–4 of `(cube:Riesz)`): `Q^j` is differentiable with the derivative
taken under the expectation, and Fubini gives
`((∂_jK^ℓ) ∗ Q^j)(x) = N⁻¹ ∑ᵢ 𝔼[(Jᵢcᵢ)^j ((∂_jK^ℓ) ∗ φ_a)(x - Y_t^i)]`. -/
theorem dKconv_rieszQ (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp)
    (hgpe : ∀ᵐ ω ∂P, ⇑(gp ω) = noisePath Bm ν ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (x : Space) (j ℓ : Fin 3) :
    dKconv j ℓ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) x = (N : ℝ)⁻¹ * ∑ i, ∫ ω,
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j *
        dKconv j ℓ (mollScale φ a) (x - (presFlow E (gp ω) s (Z i) t).pos) ∂P := by
  set g : Fin N → Ω → ℝ := fun i ω =>
    posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j with hgdef
  set Y : Fin N → Ω → Space := fun i ω => (presFlow E (gp ω) s (Z i) t).pos with hYdef
  set K0 : ℝ := (t - s) * Real.exp ((1 + B) * (t - s))
  have hg : ∀ i, Measurable (g i) := fun i =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_flowVelDeriv hgp hE s t (Z i) (c i))
  have hgb : ∀ i ω, |g i ω| ≤ K0 * ‖c i‖ := fun i ω => by
    have h := PiLp.norm_apply_le
      (posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i)))) j
    rw [Real.norm_eq_abs] at h
    exact h.trans (norm_flowVelDeriv_le hE (gp ω).continuous hB hDE hst (Z i) (c i))
  have hY : ∀ i, Measurable (Y i) := fun i => measurable_flowPos hgp hE.toIsLipSpaceField s t (Z i)
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  obtain ⟨M₁, hM₁⟩ := exists_bound_fderiv_mollScale hφ ha
  have hθ : ContDiff ℝ 1 (mollScale φ a) := (hφ.contDiff_mollScale a).of_le (by simp)
  have hθd : Continuous (fderiv ℝ (mollScale φ a)) :=
    (hφ.contDiff_mollScale a).continuous_fderiv (by simp)
  obtain ⟨hdc, hdi, Md, hMd⟩ := dmoll_facts hφ ha j
  have hQ : (fun z => rieszQ P Bm ν E φ a s t N Z c z j) =
      fun z => (N : ℝ)⁻¹ * ∑ i, ∫ ω, g i ω * mollScale φ a (z - Y i ω) ∂P :=
    funext fun z => rieszQ_apply_eq_gp hE hB hDE hgp hgpe hφ ha hst N Z c z j
  have hDer : ∀ z, HasFDerivAt (fun z => (N : ℝ)⁻¹ * ∑ i, ∫ ω, g i ω * mollScale φ a (z - Y i ω) ∂P)
      ((N : ℝ)⁻¹ • ∑ i, ∫ ω, g i ω • fderiv ℝ (mollScale φ a) (z - Y i ω) ∂P) z := fun z =>
    (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_expect_shift (hg i) (hgb i) (hY i) hθ hM hM₁ z
      ).const_mul _
  have hval : ∀ z, fderiv ℝ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) z
      (EuclideanSpace.single j 1) = (N : ℝ)⁻¹ * ∑ i, ∫ ω, g i ω *
        fderiv ℝ (mollScale φ a) (z - Y i ω) (EuclideanSpace.single j 1) ∂P := fun z => by
    rw [hQ, (hDer z).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hI : Integrable (fun ω => g i ω • fderiv ℝ (mollScale φ a) (z - Y i ω)) P :=
      Integrable.mono' (integrable_const (K0 * ‖c i‖ * M₁))
        ((hg i).smul (hθd.measurable.comp (measurable_const.sub (hY i)))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hgb i ω) (hM₁ _) (norm_nonneg _) ((abs_nonneg _).trans (hgb i ω)))
    rw [ContinuousLinearMap.integral_apply hI]
    rfl
  have hF := fun i => integral_Kc_mul_expect (P := P) (EuclideanSpace.single ℓ 1) x (hg i) (hgb i)
    (hY i) hdc hdi hMd
  unfold dKconv
  simp only [hval]
  calc ∫ y, Kc (EuclideanSpace.single ℓ 1) y * ((N : ℝ)⁻¹ * ∑ i, ∫ ω, g i ω *
        fderiv ℝ (mollScale φ a) (x - y - Y i ω) (EuclideanSpace.single j 1) ∂P)
      = ∫ y, (N : ℝ)⁻¹ * ∑ i, Kc (EuclideanSpace.single ℓ 1) y * ∫ ω, g i ω *
        fderiv ℝ (mollScale φ a) (x - y - Y i ω) (EuclideanSpace.single j 1) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Finset.mul_sum]; ring_nf
    _ = (N : ℝ)⁻¹ * ∑ i, ∫ y, Kc (EuclideanSpace.single ℓ 1) y * ∫ ω, g i ω *
        fderiv ℝ (mollScale φ a) (x - y - Y i ω) (EuclideanSpace.single j 1) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hF i).1]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hF i).2]

/-- **The Riesz identity `(cube:Riesz)`** (manuscript the corresponding source passage), pointwise at every `x`:
`(T_{s,t}c)^ℓ(x) = -∑_j ((∂_jK^ℓ) ∗ Q^j_{s,t})(x)`, with `T_{s,t}c` the signed response of the corresponding source passage
(`rieszT`), `Q_{s,t}` the vector field of the corresponding source passage (`rieszQ`) and `(∂_jK^ℓ) ∗ g = dKconv j ℓ g`
(the operator of `cube_multiplier`, including its term supported at the origin). -/
theorem cube_riesz_identity (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (x : Space) (ℓ : Fin 3) :
    rieszT P Bm ν E φ a s t N Z c x ℓ =
      -∑ j, dKconv j ℓ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) x := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  set K0 : ℝ := (t - s) * Real.exp ((1 + B) * (t - s))
  have hJ : ∀ i j, Integrable (fun ω =>
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j *
        dKconv j ℓ (mollScale φ a) (x - (presFlow E (gp ω) s (Z i) t).pos)) P := by
    intro i j
    obtain ⟨hc, C, hC⟩ := dKconv_mollScale_facts hφ ha j ℓ
    refine Integrable.mono' (integrable_const (K0 * ‖c i‖ * C))
      (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable.comp
        (measurable_flowVelDeriv hgp hE s t (Z i) (c i))).mul
        (hc.measurable.comp (measurable_const.sub
          (measurable_flowPos hgp hE.toIsLipSpaceField s t (Z i))))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h := PiLp.norm_apply_le
      (posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i)))) j
    have h' := h.trans (norm_flowVelDeriv_le hE (gp ω).continuous hB hDE hst (Z i) (c i))
    rw [norm_mul]
    exact mul_le_mul h' (by rw [Real.norm_eq_abs]; exact hC _) (norm_nonneg _)
      ((norm_nonneg _).trans h')
  unfold rieszT
  simp only [fderiv_presTransition_testH_vel hE hB hDE hgp hgpe hφ ha hst,
    dKconv_rieszQ hE hB hDE hgp hgpe hφ ha hst]
  have e : ∀ i, (∫ ω, -∑ j, posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i)
      (velIn (c i))) j * dKconv j ℓ (mollScale φ a) (x - (presFlow E (gp ω) s (Z i) t).pos) ∂P) =
      -∑ j, ∫ ω, posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j *
        dKconv j ℓ (mollScale φ a) (x - (presFlow E (gp ω) s (Z i) t).pos) ∂P := fun i => by
    rw [integral_neg, integral_finsetSum _ fun j _ => hJ i j]
  simp only [e, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **each component `Q^j` is differentiable** (hence continuous and measurable). -/
theorem differentiable_rieszQ_apply (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (j : Fin 3) : Differentiable ℝ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  have hg : ∀ i, Measurable fun ω =>
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j := fun i =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_flowVelDeriv hgp hE s t (Z i) (c i))
  have hgb : ∀ i ω, |posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j|
      ≤ (t - s) * Real.exp ((1 + B) * (t - s)) * ‖c i‖ := fun i ω => by
    have h := PiLp.norm_apply_le
      (posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i)))) j
    rw [Real.norm_eq_abs] at h
    exact h.trans (norm_flowVelDeriv_le hE (gp ω).continuous hB hDE hst (Z i) (c i))
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  obtain ⟨M₁, hM₁⟩ := exists_bound_fderiv_mollScale hφ ha
  have hθ : ContDiff ℝ 1 (mollScale φ a) := (hφ.contDiff_mollScale a).of_le (by simp)
  have hQ := funext fun z => rieszQ_apply_eq_gp (P := P) (Bm := Bm) (ν := ν) hE hB hDE hgp
    hgpe hφ ha hst N Z c z j
  rw [hQ]
  intro z
  exact ((HasFDerivAt.fun_sum fun i _ => hasFDerivAt_expect_shift (hg i) (hgb i)
    (measurable_flowPos hgp hE.toIsLipSpaceField s t (Z i)) hθ hM hM₁ z).const_mul _
    ).differentiableAt

/-- **`Q_{s,t}` is continuous** (hence Borel measurable). -/
theorem continuous_rieszQ (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space) :
    Continuous (rieszQ P Bm ν E φ a s t N Z c) := by
  have h : ∀ j, Continuous fun z => rieszQ P Bm ν E φ a s t N Z c z j := fun j =>
    (differentiable_rieszQ_apply hE hB hDE hBm hBc hφ ha hst N Z c j).continuous
  have e : rieszQ P Bm ν E φ a s t N Z c =
      fun z => WithLp.toLp 2 (fun j => rieszQ P Bm ν E φ a s t N Z c z j) := rfl
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi h)

end FlowIdentity

end TerminalFieldCoulomb.Cube
