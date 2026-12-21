module

public import KineticRiesz.Impl.LaneH.GavgBlock

/-! # Lane H checked helper: lem:gavg chain, node G8 (the convexity step, l.7862-7868)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
For a two-part mixture `(1-q) D + q R` of probability measures with `D ≤ M₁ ν`, `R ≤ M₂ ν`:
`H((1-q) D + q R | ν) ≤ (1-q) log M₁ + q log M₂` ("By convexity", l.7862-7865). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Set InformationTheory
open scoped ENNReal NNReal

theorem rnDeriv_le_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M : ℝ≥0} (hM : 1 ≤ M) (h : μ ≤ M • ν) :
    μ ≪ ν ∧ ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M := by
  have hM0 : (M : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hM).ne'
  have hac : μ ≪ ν := fun s hs => by
    have := h s
    rw [Measure.smul_apply, hs, smul_zero] at this
    exact nonpos_iff_eq_zero.1 this
  have hle : M⁻¹ • μ ≤ ν := fun s => by
    have := h s
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at this ⊢
    calc ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * μ s ≤ ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * ((M : ℝ≥0∞) * ν s) := by gcongr
      _ = ν s := by
        rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hM0, ENNReal.coe_one, one_mul]
  have hρ : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ M := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle, Measure.rnDeriv_smul_left μ ν M⁻¹]
      with x h1 h2
    rw [h2, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    replace h1 : ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * μ.rnDeriv ν x ≤ 1 := h1
    have h3 : (M : ℝ≥0∞) * (((M⁻¹ : ℝ≥0) : ℝ≥0∞) * μ.rnDeriv ν x) ≤ (M : ℝ≥0∞) * 1 :=
      by gcongr
    rwa [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hM0, ENNReal.coe_one, one_mul,
      mul_one] at h3
  exact ⟨hac, hρ.mono fun x hx =>
    ENNReal.toReal_le_of_le_ofReal M.coe_nonneg (by simpa using hx)⟩

/-- Convexity step of eq:blockavg (l.7862-7865). -/
theorem gavg_klDiv_mix_le {α : Type*} [MeasurableSpace α] {μ₁ μ₂ ν : Measure α}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    {M₁ M₂ : ℝ≥0} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (h₁ : μ₁ ≤ M₁ • ν) (h₂ : μ₂ ≤ M₂ • ν)
    {q : ℝ≥0} (hq : q ≤ 1) :
    klDiv ((1 - q) • μ₁ + q • μ₂) ν ≤
      ENNReal.ofReal ((1 - (q : ℝ)) * Real.log M₁ + q * Real.log M₂) := by
  obtain ⟨hac₁, hρ₁⟩ := rnDeriv_le_of_le_smul hM₁ h₁
  obtain ⟨hac₂, hρ₂⟩ := rnDeriv_le_of_le_smul hM₂ h₂
  have hq' : ((1 - q : ℝ≥0) : ℝ) = 1 - (q : ℝ) := NNReal.coe_sub hq
  have hq0 : (0 : ℝ) ≤ 1 - (q : ℝ) := by rw [← hq']; exact NNReal.coe_nonneg _
  have hac : (1 - q) • μ₁ + q • μ₂ ≪ ν := fun s hs => by
    rw [Measure.add_apply, (hac₁.smul_left (1 - q)) hs, (hac₂.smul_left q) hs, add_zero]
  set ρ₁ : α → ℝ := fun x => (μ₁.rnDeriv ν x).toReal
  set ρ₂ : α → ℝ := fun x => (μ₂.rnDeriv ν x).toReal
  have hmix : ∀ᵐ x ∂ν, (((1 - q) • μ₁ + q • μ₂).rnDeriv ν x).toReal
      = (1 - (q : ℝ)) * ρ₁ x + q * ρ₂ x := by
    filter_upwards [Measure.rnDeriv_add' ((1 - q) • μ₁) (q • μ₂) ν,
      Measure.rnDeriv_smul_left μ₁ ν (1 - q), Measure.rnDeriv_smul_left μ₂ ν q,
      Measure.rnDeriv_lt_top μ₁ ν, Measure.rnDeriv_lt_top μ₂ ν] with x ha h1 h2 t1 t2
    rw [ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top t1.ne)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top t2.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, hq']
  have hb : ∀ᵐ x ∂ν, klFun ((((1 - q) • μ₁ + q • μ₂).rnDeriv ν x).toReal)
      ≤ (1 - (q : ℝ)) * (ρ₁ x * Real.log M₁ + 1 - ρ₁ x) +
        q * (ρ₂ x * Real.log M₂ + 1 - ρ₂ x) := by
    filter_upwards [hmix, hρ₁, hρ₂] with x hx h1 h2
    rw [hx]
    have hc := convexOn_klFun.2 (Set.mem_Ici.2 (ENNReal.toReal_nonneg : 0 ≤ ρ₁ x))
      (Set.mem_Ici.2 (ENNReal.toReal_nonneg : 0 ≤ ρ₂ x)) hq0 q.coe_nonneg (by ring)
    simp only [smul_eq_mul] at hc
    refine hc.trans ?_
    gcongr
    · exact klFun_le_of_le ENNReal.toReal_nonneg h1
    · exact klFun_le_of_le ENNReal.toReal_nonneg h2
  have hnn : ∀ᵐ x ∂ν, 0 ≤ (1 - (q : ℝ)) * (ρ₁ x * Real.log M₁ + 1 - ρ₁ x) +
      q * (ρ₂ x * Real.log M₂ + 1 - ρ₂ x) := by
    filter_upwards [hρ₁, hρ₂] with x h1 h2
    exact add_nonneg (mul_nonneg hq0 (le_log_add_one_sub ENNReal.toReal_nonneg h1 hM₁))
      (mul_nonneg q.coe_nonneg (le_log_add_one_sub ENNReal.toReal_nonneg h2 hM₂))
  have i₁ : Integrable ρ₁ ν := Measure.integrable_toReal_rnDeriv
  have i₂ : Integrable ρ₂ ν := Measure.integrable_toReal_rnDeriv
  have hA₁ : Integrable (fun x => ρ₁ x * Real.log M₁ + 1 - ρ₁ x) ν :=
    ((i₁.mul_const _).add (integrable_const _)).sub i₁
  have hA₂ : Integrable (fun x => ρ₂ x * Real.log M₂ + 1 - ρ₂ x) ν :=
    ((i₂.mul_const _).add (integrable_const _)).sub i₂
  have hI : ∀ (ρ : α → ℝ) (M : ℝ), Integrable ρ ν → ∫ x, ρ x ∂ν = 1 →
      ∫ x, (ρ x * M + 1 - ρ x) ∂ν = M := fun ρ M hi h1 => by
    have hA : Integrable (fun x => ρ x * M + 1) ν := (hi.mul_const _).add (integrable_const _)
    rw [integral_sub hA hi,
      integral_add (hi.mul_const _) (integrable_const _), integral_mul_const, h1, integral_const]
    simp
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ x, ENNReal.ofReal (klFun ((((1 - q) • μ₁ + q • μ₂).rnDeriv ν x).toReal)) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal ((1 - (q : ℝ)) * (ρ₁ x * Real.log M₁ + 1 - ρ₁ x) +
          q * (ρ₂ x * Real.log M₂ + 1 - ρ₂ x)) ∂ν :=
        lintegral_mono_ae (hb.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
    _ = ENNReal.ofReal (∫ x, ((1 - (q : ℝ)) * (ρ₁ x * Real.log M₁ + 1 - ρ₁ x) +
          q * (ρ₂ x * Real.log M₂ + 1 - ρ₂ x)) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal ((hA₁.const_mul _).add (hA₂.const_mul _)) hnn).symm
    _ = ENNReal.ofReal ((1 - (q : ℝ)) * Real.log M₁ + q * Real.log M₂) := by
        rw [integral_add (hA₁.const_mul _) (hA₂.const_mul _), integral_const_mul,
          integral_const_mul, hI ρ₁ _ i₁ (by rw [Measure.integral_toReal_rnDeriv hac₁]; simp),
          hI ρ₂ _ i₂ (by rw [Measure.integral_toReal_rnDeriv hac₂]; simp)]

end KineticRiesz.Impl.LaneH
