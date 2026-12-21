module

public import KineticRiesz.Impl.LaneH.GavgMix
public import Mathlib.Probability.Kernel.WithDensity

/-! # Lane H checked helper: lem:gavg chain, node G8 (block average), part B: the abstract mixture bound
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`klDiv_block_le`: a random density `R_ϖ = |ι|⁻¹ Σ_σ ρ_σ(ϖ)` (index tuples `σ`, each `ρ_σ(ϖ)` a probability density
a.s.) whose averaged "distinct" part `E ρ_σ ≤ M₁ φ` (σ ∈ I) and whose "repeated" part `ρ_σ ≤ M₂ φ` a.s. (σ ∉ I)
satisfies `H(E[R] | φ) ≤ (1-q) log M₁ + q log M₂`, `q = |Iᶜ|/|ι|` ("write `q` for the probability that some two
coincide and `D_k, R_k` for the respective densities ... By convexity", l.7840-7862).
`bind_withDensity_eq`: `E[λ.withDensity ρ_ϖ] = λ.withDensity (E ρ_ϖ)` for jointly measurable `ρ`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology InformationTheory
open scoped ENNReal NNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem measurable_withDensity_family (lam : Measure X) [SFinite lam] {ρ : Ω → X → ℝ≥0∞}
    (hρ : Measurable (Function.uncurry ρ)) : Measurable fun ϖ => lam.withDensity (ρ ϖ) := by
  have e : (fun ϖ => lam.withDensity (ρ ϖ)) =
      fun ϖ => (ProbabilityTheory.Kernel.const Ω lam).withDensity ρ ϖ := by
    funext ϖ
    rw [ProbabilityTheory.Kernel.withDensity_apply _ hρ]
    rfl
  rw [e]
  exact ((ProbabilityTheory.Kernel.const Ω lam).withDensity ρ).measurable

theorem bind_withDensity_eq (P : Measure Ω) [SFinite P] (lam : Measure X) [SFinite lam]
    {ρ : Ω → X → ℝ≥0∞} (hρ : Measurable (Function.uncurry ρ)) :
    P.bind (fun ϖ => lam.withDensity (ρ ϖ)) = lam.withDensity (fun x => ∫⁻ ϖ, ρ ϖ x ∂P) := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_withDensity_family lam hρ).aemeasurable,
    withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs]
  exact lintegral_lintegral_swap (μ := P) (ν := lam.restrict s) hρ.aemeasurable

theorem klDiv_block_le (P : Measure Ω) [IsProbabilityMeasure P] (lam : Measure X) [SFinite lam]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) (hI : I.Nonempty)
    {ρ : ι → Ω → X → ℝ≥0∞} (hρm : ∀ σ, Measurable (Function.uncurry (ρ σ)))
    (hρ1 : ∀ σ, ∀ᵐ ϖ ∂P, ∫⁻ x, ρ σ ϖ x ∂lam = 1)
    {R : Ω → X → ℝ≥0∞} (hRm : Measurable (Function.uncurry R))
    (hR : ∀ᵐ ϖ ∂P, ∀ x, R ϖ x = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ σ, ρ σ ϖ x)
    {φ : X → ℝ≥0∞} [IsProbabilityMeasure (lam.withDensity φ)]
    {M₁ M₂ : ℝ≥0} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (h₁ : ∀ σ ∈ I, ∀ x, ∫⁻ ϖ, ρ σ ϖ x ∂P ≤ M₁ * φ x)
    (h₂ : ∀ σ ∉ I, ∀ᵐ ϖ ∂P, ∀ x, ρ σ ϖ x ≤ M₂ * φ x) :
    klDiv (P.bind fun ϖ => lam.withDensity (R ϖ)) (lam.withDensity φ) ≤
      ENNReal.ofReal ((1 - (Iᶜ.card : ℝ) / Fintype.card ι) * Real.log M₁ +
        ((Iᶜ.card : ℝ) / Fintype.card ι) * Real.log M₂) := by
  set ν := lam.withDensity φ
  set D : ι → Measure X := fun σ => P.bind (fun ϖ => lam.withDensity (ρ σ ϖ))
  have hsl : ∀ σ (s : Set X), Measurable fun ϖ => ∫⁻ x in s, ρ σ ϖ x ∂lam := fun σ s =>
    Measurable.lintegral_prod_right' (ν := lam.restrict s) (hρm σ)
  have hDs : ∀ σ (s : Set X), MeasurableSet s → D σ s = ∫⁻ ϖ, ∫⁻ x in s, ρ σ ϖ x ∂lam ∂P :=
    fun σ s hs => by
      simp only [D]
      rw [Measure.bind_apply hs (measurable_withDensity_family lam (hρm σ)).aemeasurable]
      simp_rw [withDensity_apply _ hs]
  have hDp : ∀ σ, IsProbabilityMeasure (D σ) := fun σ => by
    constructor
    rw [hDs σ univ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rw [lintegral_congr_ae ((hρ1 σ).mono fun ϖ h => h)]
    simp
  have hνs : ∀ s, ν s = ∫⁻ x in s, φ x ∂lam := fun s => withDensity_apply' φ s
  have hDle2 : ∀ σ ∉ I, D σ ≤ M₂ • ν := fun σ hσ => Measure.le_iff.2 fun s hs => by
    rw [hDs σ s hs, Measure.smul_apply, hνs, ENNReal.smul_def, smul_eq_mul]
    calc ∫⁻ ϖ, ∫⁻ x in s, ρ σ ϖ x ∂lam ∂P ≤ ∫⁻ _ϖ, (M₂ : ℝ≥0∞) * ∫⁻ x in s, φ x ∂lam ∂P := by
          refine lintegral_mono_ae ((h₂ σ hσ).mono fun ϖ h => ?_)
          rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          exact lintegral_mono fun x => h x
      _ = _ := by simp
  have hDle1 : ∀ σ ∈ I, D σ ≤ M₁ • ν := fun σ hσ => Measure.le_iff.2 fun s hs => by
    have e : D σ = lam.withDensity (fun x => ∫⁻ ϖ, ρ σ ϖ x ∂P) :=
      bind_withDensity_eq P lam (hρm σ)
    rw [e, withDensity_apply' _ s, Measure.smul_apply, hνs, ENNReal.smul_def, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_mono fun x => h₁ σ hσ x
  -- the two parts
  set ci : ℝ≥0∞ := (I.card : ℝ≥0∞)
  set cn : ℝ≥0∞ := (Iᶜ.card : ℝ≥0∞)
  set c : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  have hcard : I.card + Iᶜ.card = Fintype.card ι := Finset.card_add_card_compl I
  have hci0 : ci ≠ 0 := by simp [ci, hI.ne_empty]
  have hci : ci ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc0 : c ≠ 0 := by
    have : 0 < Fintype.card ι := by rw [← hcard]; have := hI.card_pos; omega
    simp [c]; omega
  have hc : c ≠ ⊤ := ENNReal.natCast_ne_top _
  set Dm : Measure X := ci⁻¹ • ∑ σ ∈ I, D σ
  set Rm : Measure X := if Iᶜ = ∅ then ν else cn⁻¹ • ∑ σ ∈ Iᶜ, D σ
  have hDm : IsProbabilityMeasure Dm := by
    constructor
    simp only [Dm, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hci0 hci
  have hRm' : IsProbabilityMeasure Rm := by
    by_cases he : Iᶜ = ∅
    · simp only [Rm, he, ↓reduceIte]; infer_instance
    · constructor
      have hcn0 : cn ≠ 0 := by simp [cn, he]
      simp only [Rm, he, ↓reduceIte, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hcn0 (ENNReal.natCast_ne_top _)
  have hDmle : Dm ≤ M₁ • ν := Measure.le_iff.2 fun s hs => by
    simp only [Dm, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    calc ci⁻¹ * ∑ σ ∈ I, D σ s ≤ ci⁻¹ * ∑ _σ ∈ I, (M₁ • ν) s := by
          gcongr with σ hσ; exact hDle1 σ hσ
      _ = (M₁ • ν) s := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hci0 hci, one_mul]
  have hRmle : Rm ≤ M₂ • ν := Measure.le_iff.2 fun s hs => by
    by_cases he : Iᶜ = ∅
    · simp only [Rm, he, ↓reduceIte, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
      calc ν s = 1 * ν s := (one_mul _).symm
        _ ≤ (M₂ : ℝ≥0∞) * ν s := by gcongr; exact_mod_cast hM₂
    · have hcn0 : cn ≠ 0 := by simp [cn, he]
      simp only [Rm, he, ↓reduceIte, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        smul_eq_mul]
      calc cn⁻¹ * ∑ σ ∈ Iᶜ, D σ s ≤ cn⁻¹ * ∑ _σ ∈ Iᶜ, (M₂ • ν) s := by
            gcongr with σ hσ
            exact hDle2 σ (Finset.mem_compl.1 hσ)
        _ = (M₂ • ν) s := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel hcn0 (ENNReal.natCast_ne_top _), one_mul]
  -- the mixture identity
  set q : ℝ≥0 := (Iᶜ.card : ℝ≥0) / (Fintype.card ι : ℝ≥0)
  have hcR : (0 : ℝ≥0) < (Fintype.card ι : ℝ≥0) := by
    have : 0 < Fintype.card ι := by rw [← hcard]; have := hI.card_pos; omega
    exact_mod_cast this
  have hq1 : q ≤ 1 := by
    rw [div_le_one hcR]; exact_mod_cast (show Iᶜ.card ≤ Fintype.card ι by omega)
  have h1q : ((1 - q : ℝ≥0) : ℝ≥0∞) = ci / c := by
    have : (1 - q : ℝ≥0) = (I.card : ℝ≥0) / (Fintype.card ι : ℝ≥0) := by
      rw [tsub_eq_iff_eq_add_of_le hq1, ← add_div, eq_comm, div_eq_one_iff_eq hcR.ne']
      exact_mod_cast hcard
    rw [this, ENNReal.coe_div hcR.ne']; simp [ci, c]
  have hqc : ((q : ℝ≥0) : ℝ≥0∞) = cn / c := by
    rw [ENNReal.coe_div hcR.ne']; simp [cn, c]
  have hQ : (P.bind fun ϖ => lam.withDensity (R ϖ)) = (1 - q) • Dm + q • Rm := by
    ext s hs
    rw [Measure.bind_apply hs (measurable_withDensity_family lam hRm).aemeasurable]
    simp_rw [withDensity_apply _ hs]
    have hRs : ∀ᵐ ϖ ∂P, ∫⁻ x in s, R ϖ x ∂lam = c⁻¹ * ∑ σ, ∫⁻ x in s, ρ σ ϖ x ∂lam := by
      filter_upwards [hR] with ϖ hϖ
      simp_rw [hϖ]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0),
        lintegral_finsetSum' _ fun σ _ => (show Measurable (fun x => ρ σ ϖ x) from
          (hρm σ).comp (measurable_const.prodMk measurable_id)).aemeasurable]
    rw [lintegral_congr_ae hRs, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0),
      lintegral_finsetSum _ fun σ _ => hsl σ s]
    simp_rw [← hDs _ s hs]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul, h1q, hqc,
      ← Finset.sum_add_sum_compl I (fun σ => D σ s)]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    by_cases he : Iᶜ = ∅
    · have hcn : cn = 0 := by simp [cn, he]
      simp only [he, Finset.sum_empty, add_zero, hcn, ENNReal.zero_div, zero_mul]
      rw [ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc ci, ENNReal.mul_inv_cancel hci0 hci,
        one_mul]
    · have hcn0 : cn ≠ 0 := by simp [cn, he]
      simp only [Rm, he, ↓reduceIte, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        smul_eq_mul]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc ci,
        ENNReal.mul_inv_cancel hci0 hci, one_mul, mul_assoc c⁻¹ cn, ← mul_assoc cn,
        ENNReal.mul_inv_cancel hcn0 (ENNReal.natCast_ne_top _), one_mul, mul_add]
  rw [hQ]
  have hqR : (q : ℝ) = (Iᶜ.card : ℝ) / Fintype.card ι := by simp [q]
  have := gavg_klDiv_mix_le hM₁ hM₂ hDmle hRmle hq1
  rwa [hqR] at this

end KineticRiesz.Impl.LaneH
