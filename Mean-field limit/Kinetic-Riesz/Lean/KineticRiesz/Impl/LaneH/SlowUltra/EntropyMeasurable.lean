module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyScalar
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Filter Topology Set InformationTheory
open scoped ENNReal

noncomputable def entropyScore {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (g : α → ℝ) : ℝ :=
  (∫ x, g x ∂μ) + 1 - ∫ x, Real.exp (g x) ∂ν

def IsBoundedTest {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

theorem score_eq_rnDeriv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ ν)
    {f : α → ℝ} (hf : IsBoundedTest f) :
    Integrable (fun x => klTest (μ.rnDeriv ν x).toReal (f x)) ν ∧
    entropyScore μ ν f = ∫ x, klTest (μ.rnDeriv ν x).toReal (f x) ∂ν := by
  obtain ⟨hfm,M,_hM,hfM⟩ := hf
  have hρ : Measurable (fun x => (μ.rnDeriv ν x).toReal) := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hI : Integrable (fun x => (μ.rnDeriv ν x).toReal * f x) ν := by
    refine ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).const_mul M).mono' (hρ.mul hfm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_mul_of_nonneg_left (hfM x) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
  have hexp : Integrable (fun x => Real.exp (f x)) ν :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hfm).aestronglyMeasurable (Real.exp M)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfM x)))
  refine ⟨(hI.add (integrable_const (1 : ℝ))).sub hexp,?_⟩
  unfold entropyScore klTest
  have hplus : Integrable (fun x => (μ.rnDeriv ν x).toReal * f x + 1) ν := hI.add (integrable_const _)
  rw [integral_sub hplus hexp, integral_add hI (integrable_const (1 : ℝ)), integral_toReal_rnDeriv_mul hac,
    integral_const,probReal_univ,one_smul]

theorem score_le_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg : IsBoundedTest g) : ENNReal.ofReal (entropyScore μ ν g) ≤ klDiv μ ν := by
  by_cases h : μ ≪ ν
  · obtain ⟨hi,he⟩ := score_eq_rnDeriv h hg
    rw [he,klDiv_eq_lintegral_klFun_of_ac h]
    have hi' : Integrable (fun x => max 0 (klTest (μ.rnDeriv ν x).toReal (g x))) ν :=
      hi.norm.mono' ((continuous_const.max continuous_id).comp_aestronglyMeasurable hi.aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
          exact max_le (norm_nonneg _) (le_abs_self _))
    have hm := integral_mono hi hi' (fun _ => le_max_right _ _)
    refine (ENNReal.ofReal_le_ofReal hm).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => le_max_left _ _)]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact max_le (klFun_nonneg ENNReal.toReal_nonneg) (klTest_le ENNReal.toReal_nonneg _)

  · rw [klDiv_eq_lintegral_klFun, ite_eq_right h]
    exact le_top

/-- Bounded measurable tests attain the relative-entropy supremum, including
the singular and infinite-entropy cases. -/
theorem klDiv_eq_iSup_measurable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ f : {f : α → ℝ // IsBoundedTest f}, ENNReal.ofReal (entropyScore μ ν f) := by
  refine le_antisymm ?_ (iSup_le fun f => score_le_klDiv f.2)
  by_cases hac : μ ≪ ν
  · let r := fun x => (μ.rnDeriv ν x).toReal
    have hr : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
    let f := fun (n : ℕ) (x : α) => entropyArg n (r x)
    have hf (n : ℕ) : IsBoundedTest (f n) := ⟨(measurable_entropyArg n).comp hr,
      n, Nat.cast_nonneg n, fun x => abs_entropyArg_le n (r x)⟩
    let V := fun (n : ℕ) x => ENNReal.ofReal (klTest (r x) (f n x))
    have hVm (n : ℕ) : Measurable (V n) :=
      (((hr.mul (hf n).1).add measurable_const).sub (Real.continuous_exp.measurable.comp (hf n).1)).ennreal_ofReal
    have hVp (x : α) : Tendsto (fun n => V n x) atTop (𝓝 (ENNReal.ofReal (klFun (r x)))) :=
      ENNReal.tendsto_ofReal (tendsto_klTest_clippedLog ENNReal.toReal_nonneg)
    have hlimit (x : α) : liminf (fun n => V n x) atTop = ENNReal.ofReal (klFun (r x)) :=
      (hVp x).liminf_eq
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc
      _ = ∫⁻ x, liminf (fun n => V n x) atTop ∂ν := lintegral_congr fun x => (hlimit x).symm
      _ ≤ liminf (fun n => ∫⁻ x, V n x ∂ν) atTop := lintegral_liminf_le hVm
      _ ≤ _ := by
        let J := ⨆ f : {f : α → ℝ // IsBoundedTest f}, ENNReal.ofReal (entropyScore μ ν f)
        have hJ (n : ℕ) : (∫⁻ x, V n x ∂ν) ≤ J := by
          obtain ⟨hI,he⟩ := score_eq_rnDeriv hac (hf n)
          have heq := ofReal_integral_eq_lintegral_ofReal hI
            (ae_of_all _ fun x => klTest_entropyArg_nonneg (r x) n)
          change ∫⁻ x, ENNReal.ofReal (klTest (r x) (f n x)) ∂ν ≤ J
          rw [← heq, ← he]
          exact le_iSup (fun f : {f : α → ℝ // IsBoundedTest f} =>
            ENNReal.ofReal (entropyScore μ ν f)) ⟨f n,hf n⟩
        have hb : liminf (fun n => ∫⁻ x, V n x ∂ν) atTop ≤ liminf (fun _ : ℕ => J) atTop :=
          liminf_le_liminf (Eventually.of_forall hJ)
        simpa only [liminf_const] using hb

  · have h : ∃ E : Set α, MeasurableSet E ∧ ν E = 0 ∧ μ E ≠ 0 := by
      by_contra! h
      apply hac
      exact Measure.AbsolutelyContinuous.mk (fun E hE hν => h E hE hν)
    obtain ⟨E,hEm,hEν,hEμ⟩ := h
    have hpos : 0 < μ.real E := ENNReal.toReal_pos hEμ (measure_ne_top _ _)
    let f := fun (n : ℝ) => E.indicator (fun _ => n)
    have hf (n : ℝ) : IsBoundedTest (f n) := ⟨measurable_const.indicator hEm,
      |n|, abs_nonneg n, fun x => by by_cases hx : x ∈ E <;> simp [f,hx]⟩
    have hscore (n : ℝ) : entropyScore μ ν (f n) = μ.real E * n := by
      have hν : (fun x => Real.exp (f n x)) =ᵐ[ν] fun _ => 1 := by
        filter_upwards [(ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hEν) : ∀ᵐ x ∂ν, x ∉ E)] with x hx
        simp [f,hx]
      unfold entropyScore
      rw [integral_congr_ae hν, show f n = E.indicator (fun _ => n) from rfl, integral_indicator_const n hEm,
        integral_const,probReal_univ,one_smul,smul_eq_mul,add_sub_cancel_right]
    rw [klDiv_eq_lintegral_klFun,ite_eq_right hac]
    have ht := ENNReal.tendsto_ofReal_atTop.comp ((tendsto_const_mul_atTop_of_pos hpos).2 tendsto_id)
    apply le_of_tendsto ht
    exact Eventually.of_forall fun n => by
      change ENNReal.ofReal (μ.real E * n) ≤ _
      rw [← hscore]
      exact le_iSup (fun f : {f : α → ℝ // IsBoundedTest f} =>
        ENNReal.ofReal (entropyScore μ ν f)) ⟨f n,hf n⟩

end KineticRiesz.Impl.LaneH.SlowUltra
