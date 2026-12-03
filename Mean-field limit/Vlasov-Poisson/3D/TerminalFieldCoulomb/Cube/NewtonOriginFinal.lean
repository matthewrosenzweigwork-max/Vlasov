import Mathlib
import TerminalFieldCoulomb.Cube.NewtonOriginC

/-!
# `newton_fundamental_solution`, clause (b): `∂_j K^ℓ = p.v. ∂_j K^ℓ + (4π/3) δ_{jℓ} δ₀`

Source: manuscript the corresponding source passage/the corresponding source passage ("The distributional derivative includes its term supported at the
origin"; `newton_fundamental_solution`, `SOURCE_CONCLUSION`: `d_jK^l = p.v. kernel +
(4pi/3) delta_{jl} delta_0`).  Here `K = coulombForce` (`x/|x|³`), `K^w = ⟨w,K⟩`, the distributional
derivative is `⟨∂_v K^w, χ⟩ = -∫ K^w ∂_vχ`, and `p.v.` is the limit over `{|x| > ε}`, `ε ↓ 0`
(the limit is asserted to exist).  Test functions: `χ ∈ C¹_c(ℝ³)`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem integrable_Kc_fderiv {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (v w : Space) : Integrable (fun x => Kc w x * fderiv ℝ ψ x v) := by
  have hdψ : Continuous (fun x => fderiv ℝ ψ x) := hψ.continuous_fderiv one_ne_zero
  have hdψv : Continuous (fun x => fderiv ℝ ψ x v) := hdψ.clm_apply continuous_const
  have hdc : HasCompactSupport (fun x => fderiv ℝ ψ x) := hc.fderiv (𝕜 := ℝ)
  have hdcv : HasCompactSupport (fun x => fderiv ℝ ψ x v) :=
    hdc.comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)
  have hg := integrable_inv_pow_mul (k := 2) (by norm_num)
    (g := fun x => ‖fderiv ℝ ψ x v‖) hdψv.norm hdcv.norm 0
  refine (hg.const_mul ‖w‖).mono' ((measurable_Kc w).mul hdψv.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, zero_sub, norm_neg, Real.norm_eq_abs]
  calc |Kc w x| * ‖fderiv ℝ ψ x v‖ ≤ (‖w‖ * (‖x‖ ^ 2)⁻¹) * ‖fderiv ℝ ψ x v‖ :=
        mul_le_mul_of_nonneg_right (abs_Kc_le w x) (norm_nonneg _)
    _ = ‖w‖ * ((‖x‖ ^ 2)⁻¹ * ‖fderiv ℝ ψ x v‖) := by ring

theorem integrable_indicator_dKc_betaC {ε : ℝ} (hε : 0 < ε) (v w : Space) :
    Integrable (Set.indicator {x : Space | ε < ‖x‖} (fun x => dKc v w x * betaC x)) := by
  have hset : MeasurableSet {x : Space | ε < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hbm : Measurable betaC := (contDiff_betaC.continuous).measurable
  set C : ℝ := 4 * ‖v‖ * ‖w‖ * (ε ^ 3)⁻¹ with hC
  have hI : Integrable (Set.indicator (closedBall (0 : Space) 2) (fun _ => C)) :=
    (integrableOn_const (isCompact_closedBall (0 : Space) 2).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine hI.mono' (((measurable_dKc v w).mul hbm).indicator hset).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases h : ε < ‖x‖
  · rw [Set.indicator_of_mem (by simpa using h)]
    have hx : x ≠ 0 := norm_pos_iff.mp (hε.trans h)
    have hb0 : 0 ≤ betaC x := by
      unfold betaC; linarith [thC_le_one 1 x]
    have hb1 : betaC x ≤ 1 := by unfold betaC; linarith [thC_nonneg 1 x]
    have hd : |dKc v w x| ≤ C := by
      refine (abs_dKc_le v w hx).trans ?_
      rw [hC]
      gcongr
    by_cases h2 : ‖x‖ ≤ 2
    · rw [Set.indicator_of_mem (by simpa using h2), Real.norm_eq_abs, abs_mul, abs_of_nonneg hb0]
      calc |dKc v w x| * betaC x ≤ C * 1 := mul_le_mul hd hb1 hb0 ((abs_nonneg _).trans hd)
        _ = C := mul_one _
    · rw [betaC_of_ge (by linarith [not_le.mp h2])]
      simp only [mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => (abs_nonneg _).trans hd) _
  · rw [Set.indicator_of_notMem (by simpa using h)]
    simp only [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- **`newton_fundamental_solution`, clause (b).**  For `χ ∈ C¹_c(ℝ³)` and `v, w ∈ ℝ³`, the principal
value `lim_{ε↓0} ∫_{|x|>ε} ∂_v K^w χ` exists and
`-∫ K^w ∂_vχ = p.v. ∫ ∂_v K^w χ + (4π/3) ⟨v,w⟩ χ(0)`; here `∂_vK^w(x) = fderiv (K^w) x v`
(`x ≠ 0`). -/
theorem newton_pv_origin {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (v w : Space) :
    Tendsto (fun ε : ℝ => ∫ x in {x : Space | ε < ‖x‖}, fderiv ℝ (Kc w) x v * χ x) (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ x, Kc w x * fderiv ℝ χ x v) - (4 * Real.pi / 3) * ⟪v, w⟫ * χ 0)) := by
  set χ' : Space → ℝ := fun x => χ x - χ 0 * betaC x with hχ'
  have hβ1 : ContDiff ℝ 1 betaC := contDiff_betaC.of_le (by exact_mod_cast le_top)
  have hχ'1 : ContDiff ℝ 1 χ' := hχ.sub (contDiff_const.mul hβ1)
  have hχ'c : HasCompactSupport χ' := hc.sub (hasCompactSupport_betaC.mul_left)
  have hχ'0 : χ' 0 = 0 := by simp [hχ', betaC_of_le (x := (0 : Space)) (by simp)]
  have hset : ∀ ε : ℝ, MeasurableSet {x : Space | ε < ‖x‖} :=
    fun ε => measurableSet_lt measurable_const measurable_norm
  -- the principal value equals that of the vanishing part
  have hpv : ∀ ε : ℝ, 0 < ε → ∫ x in {x : Space | ε < ‖x‖}, fderiv ℝ (Kc w) x v * χ x =
      ∫ x in {x : Space | ε < ‖x‖}, dKc v w x * χ' x := by
    intro ε hε
    have h1 : ∫ x in {x : Space | ε < ‖x‖}, fderiv ℝ (Kc w) x v * χ x =
        ∫ x in {x : Space | ε < ‖x‖}, dKc v w x * χ x := by
      refine setIntegral_congr_fun (hset ε) (fun x hx => ?_)
      have : x ≠ 0 := norm_pos_iff.mp (hε.trans hx)
      simp only [fderiv_Kc_apply w v this]
    rw [h1]
    obtain ⟨Φ, hΦ, hbd⟩ := exists_dom_dKc hχ'1 hχ'c hχ'0 v w
    have hi1 : Integrable (fun x => dKc v w x * χ' x) :=
      hΦ.mono' ((measurable_dKc v w).mul hχ'1.continuous.measurable).aestronglyMeasurable
        (Eventually.of_forall hbd)
    have hi1' : Integrable (Set.indicator {x : Space | ε < ‖x‖} (fun x => dKc v w x * χ' x)) :=
      hi1.indicator (hset ε)
    have hi2 := integrable_indicator_dKc_betaC hε v w
    have hpt : ∀ x, Set.indicator {x : Space | ε < ‖x‖} (fun x => dKc v w x * χ x) x =
        Set.indicator {x : Space | ε < ‖x‖} (fun x => dKc v w x * χ' x) x +
          χ 0 * Set.indicator {x : Space | ε < ‖x‖} (fun x => dKc v w x * betaC x) x := by
      intro x
      by_cases h : ε < ‖x‖
      · simp only [Set.indicator_of_mem (show x ∈ {x : Space | ε < ‖x‖} from h), hχ']; ring
      · simp [Set.indicator_of_notMem (show x ∉ {x : Space | ε < ‖x‖} from h)]
    rw [← integral_indicator (hset ε), ← integral_indicator (hset ε)]
    simp only [hpt]
    rw [integral_add hi1' (hi2.const_mul _), integral_const_mul,
      integral_indicator (hset ε) (f := fun x => dKc v w x * χ' x),
      integral_indicator (hset ε) (f := fun x => dKc v w x * betaC x), integral_dKc_betaC hε]
    ring
  -- the value of the limit
  have hlimit : ∫ x, dKc v w x * χ' x =
      -(∫ x, Kc w x * fderiv ℝ χ x v) - (4 * Real.pi / 3) * ⟪v, w⟫ * χ 0 := by
    have h1 := ibp_C1c hχ'1 hχ'c hχ'0 v w
    have hd : ∀ x, fderiv ℝ χ' x v = fderiv ℝ χ x v - χ 0 * fderiv ℝ betaC x v := by
      intro x
      have h : HasFDerivAt (fun y => χ y - χ 0 * betaC y)
          (fderiv ℝ χ x - χ 0 • fderiv ℝ betaC x) x :=
        (hχ.differentiable one_ne_zero x).hasFDerivAt.sub
          (((hβ1.differentiable one_ne_zero x).hasFDerivAt).const_mul (χ 0))
      rw [show χ' = fun y => χ y - χ 0 * betaC y from rfl, h.fderiv]
      simp
    have e : ∫ x, Kc w x * fderiv ℝ χ' x v =
        (∫ x, Kc w x * fderiv ℝ χ x v) - χ 0 * ∫ x, Kc w x * fderiv ℝ betaC x v := by
      have e1 : (fun x => Kc w x * fderiv ℝ χ' x v) =
          fun x => Kc w x * fderiv ℝ χ x v - χ 0 * (Kc w x * fderiv ℝ betaC x v) := by
        funext x; rw [hd]; ring
      rw [e1, integral_sub (integrable_Kc_fderiv hχ hc v w)
        ((integrable_Kc_fderiv hβ1 hasCompactSupport_betaC v w).const_mul (χ 0)),
        integral_const_mul]
    rw [integral_Kc_fderiv_betaC] at e
    linarith
  have hT := tendsto_pv_C1c hχ'1 hχ'c hχ'0 v w
  rw [hlimit] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  exact (hpv ε hε).symm

/-- `⟨e_j, e_ℓ⟩ = δ_{jℓ}`: the componentwise form of clause (b).  For `χ ∈ C¹_c`, with
`e_j = EuclideanSpace.single j 1`,
`-∫ K^ℓ ∂_jχ = p.v. ∫ ∂_j K^ℓ χ + (4π/3) δ_{jℓ} χ(0)`. -/
theorem newton_pv_origin_components {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (j ℓ : Fin 3) :
    Tendsto (fun ε : ℝ => ∫ x in {x : Space | ε < ‖x‖},
        fderiv ℝ (Kc (EuclideanSpace.single ℓ 1)) x (EuclideanSpace.single j 1) * χ x) (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ x, Kc (EuclideanSpace.single ℓ 1) x * fderiv ℝ χ x (EuclideanSpace.single j 1)) -
        (4 * Real.pi / 3) * (if j = ℓ then 1 else 0) * χ 0)) := by
  have h := newton_pv_origin hχ hc (EuclideanSpace.single j 1) (EuclideanSpace.single ℓ 1)
  have e : ⟪(EuclideanSpace.single j 1 : Space), EuclideanSpace.single ℓ 1⟫ = if j = ℓ then 1 else 0 := by
    simp [EuclideanSpace.inner_single_left, Pi.single_apply, eq_comm]
  rwa [e] at h

end TerminalFieldCoulomb.Cube
