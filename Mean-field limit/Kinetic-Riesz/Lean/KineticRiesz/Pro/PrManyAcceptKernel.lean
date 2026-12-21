module
public import KineticRiesz.Pro.PrManyEntropyCore
public import Mathlib.Probability.Independence.Integration

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory
open KineticRiesz.Impl.LaneF KineticRiesz.Pro.ThMain
open scoped ENNReal NNReal ProbabilityTheory

section General
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Keep the displayed output with weight w and otherwise draw a fresh independent
reference sample. The latter is only a comparison device in the entropy proof. -/
def completedKernel (g : α → β) (hg : Measurable g) (w : α → ℝ≥0∞)
    (hw : Measurable w) (π : Measure β) : Kernel α β where
  toFun := fun a => w a • Measure.dirac (g a) + (1-w a) • π
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS => by
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact (hw.mul ((Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp hg))).add
      ((measurable_const.sub hw).mul measurable_const)

theorem completedKernel_markov (g : α → β) (hg : Measurable g)
    (w : α → ℝ≥0∞) (hw : Measurable w) (h1 : ∀ x, w x ≤ 1)
    (π : Measure β) [IsProbabilityMeasure π] :
    IsMarkovKernel (completedKernel g hg w hw π) := by
  constructor
  intro a
  constructor
  change (w a • Measure.dirac (g a) + (1-w a) • π) univ = 1
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),
    measure_univ,mul_one]
  exact add_tsub_cancel_of_le (h1 a)

theorem completedKernel_law (g : α → β) (hg : Measurable g)
    (w : α → ℝ≥0∞) (hw : Measurable w) (π : Measure β) (P : Measure α) :
    completedKernel g hg w hw π ∘ₘ P =
      (P.withDensity w).map g + (∫⁻ a, 1-w a ∂P) • π := by
  ext U hU
  rw [Measure.bind_apply hU (completedKernel g hg w hw π).aemeasurable,
    Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.map_apply hg hU,
    withDensity_apply _ (hg hU)]
  change (∫⁻ a, (w a • Measure.dirac (g a) + (1-w a) • π) U ∂P) = _
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hU]
  have hi : Measurable (fun a => w a * U.indicator (fun _ : β => (1 : ℝ≥0∞)) (g a)) :=
    hw.mul ((measurable_const.indicator hU).comp hg)
  calc
    _ = (∫⁻ a, w a * U.indicator (fun _ : β => (1 : ℝ≥0∞)) (g a) ∂P) +
        ∫⁻ a, (1-w a) * π U ∂P := lintegral_add_left hi _
    _ = _ := by
      have hm : (∫⁻ a, (1-w a) * π U ∂P) = (∫⁻ a, 1-w a ∂P) * π U :=
        lintegral_mul_const (π U) (f := fun a : α => 1-w a) (measurable_const.sub hw)
      rw [hm]
      congr 1
      rw [← lintegral_indicator (hg hU)]
      exact lintegral_congr fun a => by
        by_cases ha : g a ∈ U <;> simp [ha]

/-- No conditional law of discarded representatives is needed. Compare any
sublaw below the selected-representative experiment, ignoring its other
acceptance factors, and pay only the actual normalization deficit. -/
theorem completed_accept_entropy {γ : Type*} [MeasurableSpace γ]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ν : Measure β) [IsProbabilityMeasure ν] {F : α × β → γ} (hF : Measurable F)
    {π S : Measure γ} [IsProbabilityMeasure π]
    {w : α × β → ℝ≥0∞} (hw : Measurable w) (hw1 : ∀ x, w x ≤ 1)
    (hS : S ≤ ((P.prod ν).withDensity w).map F)
    (hQ : ((Q.prod ν).withDensity w).map F ≤ π)
    (ha : 0 < S univ) (ha1 : S univ < 1) :
    S univ * klDiv ((S univ)⁻¹ • S) π ≤ klDiv P Q +
      ENNReal.ofReal (Real.log (1+(∫⁻ a, 1-w a ∂(Q.prod ν)).toReal)) +
      ENNReal.ofReal (Real.binEntropy (1-(S univ).toReal)) := by
  let κ := completedKernel F hF w hw π
  have hκ : IsMarkovKernel κ := completedKernel_markov F hF w hw hw1 π
  let Q' := κ ∘ₘ (Q.prod ν)
  let P' := κ ∘ₘ (P.prod ν)
  have hP' : IsProbabilityMeasure P' := ⟨by simp [P']⟩
  have hQ' : IsProbabilityMeasure Q' := ⟨by simp [Q']⟩
  have hs' : S ≤ P' := by
    dsimp only [P',κ]
    rw [completedKernel_law]
    exact hS.trans (fun _ => le_self_add)
  set R := ∫⁻ a, 1-w a ∂(Q.prod ν)
  have hRf : R ≠ ⊤ := (lt_of_le_of_lt
    ((lintegral_mono (fun a => show 1-w a ≤ 1 from tsub_le_self)).trans_eq (by simp))
    ENNReal.one_lt_top).ne
  have hC : Q' ≤ (1+R) • π := by
    dsimp only [Q',κ]
    rw [completedKernel_law, add_smul,one_smul]
    exact add_le_add hQ le_rfl
  have hd : klDiv P' Q' ≤ klDiv P Q := by
    rw [← klDiv_prod_common P Q ν]
    exact klDiv_comp_right_le _ _ κ
  by_cases htop : klDiv P Q = ⊤
  · simp [htop]
  have hPq := (klDiv_ne_top_iff.1 (hd.trans_lt (lt_top_iff_ne_top.mpr htop)).ne).1
  have hdom : P' ≪ π := hPq.trans (restore_ac_of_le_smul hC)
  have hcost := ref_shift (P := P') (by positivity : 1+R ≠ 0)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,hRf⟩) hC
  rw [ENNReal.toReal_add ENNReal.one_ne_top hRf,ENNReal.toReal_one] at hcost
  exact (retained_kl_lower hs' hdom ha ha1).trans
    (add_le_add (hcost.trans (add_le_add hd le_rfl)) le_rfl)

end General

end KineticRiesz.Pro.PrMany
