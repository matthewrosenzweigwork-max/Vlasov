module

public import KineticRiesz.Ext.KRField.CLT
public import KineticRiesz.Pro.MainCDeleteCenter
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Smooth approximation and uniform estimates for the initial fluctuation. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter ProbabilityTheory MeasureTheory Topology Set
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d : ℕ} {f₀ : Phase d → ℝ} {u v : Phase d → ℝ} {Cu Cv : ℝ}

theorem exists_compact_smooth_approx (hf : IsProbDensity f₀)
    (hu : Continuous u) (hCu : ∀ z, ‖u z‖ ≤ Cu) :
    ∃ v : ℕ → Phase d → ℝ, (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v j)) ∧
      (∀ j, HasCompactSupport (v j)) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z - u z) 2 (densMeas f₀)) atTop (𝓝 0) := by
  haveI := densMeas_isProbabilityMeasure' hf
  have hL : MemLp u 2 (densMeas f₀) :=
    (memLp_const Cu).mono' hu.aestronglyMeasurable (Eventually.of_forall hCu)
  choose v hvc hv hvε using fun j : ℕ => hL.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    (show 0 < 1 / ((j:ℝ)+1) by positivity)
  refine ⟨v,hv,hvc,?_⟩
  have h : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j:ℝ)+1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun j => ?_)
  change eLpNorm (v j - u) 2 _ ≤ _
  rw [← neg_sub u, eLpNorm_neg]
  exact hvε j

theorem initFluct_L1_le_L2 (hf : IsProbDensity f₀)
    (hu : Continuous u) (hCu : ∀ z, ‖u z‖ ≤ Cu)
    (hv : Continuous v) (hCv : ∀ z, ‖v z‖ ≤ Cv)
    {N : ℕ} (hN : 0 < N) :
    ∫⁻ Z, ‖initFluct f₀ N u Z - initFluct f₀ N v Z‖ₑ ∂prodLaw f₀ N ≤
      eLpNorm (fun z => u z - v z) 2 (densMeas f₀) := by
  haveI := densMeas_isProbabilityMeasure' hf
  let μ := densMeas f₀
  let a := fun z => u z - v z
  let b := fun z => a z - ∫ y, a y * f₀ y
  have ha : Continuous a := hu.sub hv
  have hb : Continuous b := ha.sub continuous_const
  have hCa : ∀ z, ‖a z‖ ≤ Cu + Cv := fun z =>
    (norm_sub_le _ _).trans (add_le_add (hCu z) (hCv z))
  have hLa : MemLp a 2 μ :=
    (memLp_const (Cu+Cv)).mono' ha.aestronglyMeasurable (Eventually.of_forall hCa)
  have hLb : MemLp b 2 μ := hLa.sub (memLp_const _)
  have h0 : ∫ x, b x ∂μ = 0 := by
    dsimp only [b, μ]
    rw [integral_sub (integrable_densMeas_of_bound hf ha hCa) (integrable_const _),
      integral_densMeas hf a, integral_const, probReal_univ, one_smul, sub_self]
  have h2 : ∫⁻ x, ‖b x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((eLpNorm a 2 μ).toReal ^ 2) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hLa.eLpNorm_ne_top,
      ← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ ha.aestronglyMeasurable, MainC.sq_lintegral hLa,
      MainC.sq_lintegral hLb]
    apply ENNReal.ofReal_le_ofReal
    simp only [sq]
    rw [integral_centered_mul hf ha ha hCa hCa, fluctCov, integral_densMeas hf]
    exact sub_le_self _ (mul_self_nonneg _)
  have hsum := MainC.sum_centered_L1 μ hb.measurable h0 ENNReal.toReal_nonneg h2 N
  have hmean : ∫ y, a y * f₀ y = (∫ y, u y * f₀ y) - ∫ y, v y * f₀ y := by
    rw [← integral_densMeas hf, ← integral_densMeas hf u, ← integral_densMeas hf v]
    exact integral_sub (integrable_densMeas_of_bound hf hu hCu) (integrable_densMeas_of_bound hf hv hCv)
  have he (Z : Config d N) :
      initFluct f₀ N u Z - initFluct f₀ N v Z = (Real.sqrt N)⁻¹ * ∑ i, b (Z i) := by
    simp only [initFluct, ← mul_sub, ← Finset.sum_sub_distrib, b, hmean]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring
  simp_rw [he, enorm_mul]
  rw [Real.enorm_eq_ofReal_abs, abs_of_pos (by positivity),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hsum _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ (by positivity),
    ENNReal.ofReal_toReal hLa.eLpNorm_ne_top]

theorem initFluct_tail (hf : IsProbDensity f₀)
    (hu : Continuous u) (hCu : ∀ z, ‖u z‖ ≤ Cu)
    (hv : Continuous v) (hCv : ∀ z, ‖v z‖ ≤ Cv)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    prodLaw f₀ N {Z | ε ≤ |initFluct f₀ N u Z - initFluct f₀ N v Z|} ≤
      eLpNorm (fun z => u z - v z) 2 (densMeas f₀) / ENNReal.ofReal ε := by
  have hm : Measurable (fun Z => ‖initFluct f₀ N u Z - initFluct f₀ N v Z‖ₑ) := by
    unfold initFluct
    fun_prop
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (initFluct_L1_le_L2 hf hu hCu hv hCv hN) _))
  intro Z hZ
  simp only [mem_setOf_eq, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hZ

#print axioms exists_compact_smooth_approx
#print axioms initFluct_tail
end KineticRiesz.Pro.Fluct
