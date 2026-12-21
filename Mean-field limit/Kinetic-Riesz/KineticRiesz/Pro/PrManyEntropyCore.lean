module
public import KineticRiesz.Pro.PrManyMass
public import KineticRiesz.Pro.ClassLabelKL
public import KineticRiesz.Impl.LaneG.FailEntLabelMix
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Removing extra acceptances after obtaining a comparison law costs only binary entropy,
not the joint density bound for colliding grid labels. -/
theorem retained_kl_lower {α : Type*} [MeasurableSpace α] {S W ν : Measure α}
    [IsProbabilityMeasure W] [IsProbabilityMeasure ν]
    (hS : S ≤ W) (hW : W ≪ ν) (ha : 0 < S univ) (ha1 : S univ < 1) :
    S univ * klDiv ((S univ)⁻¹ • S) ν ≤
      klDiv W ν + ENNReal.ofReal (Real.binEntropy (1-(S univ).toReal)) := by
  let a := S univ
  have haf : a ≠ ⊤ := ne_top_of_lt ha1
  have h0 : 0 < a.toReal := ENNReal.toReal_pos ha.ne' haf
  have h1 : a.toReal < 1 := (ENNReal.toReal_lt_toReal haf ENNReal.one_ne_top).mpr ha1
  have hγ : 0 < 1-a.toReal := sub_pos.mpr h1
  have hγ1 : 1-a.toReal < 1 := sub_lt_self _ h0
  have he : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal haf
  have he' : ENNReal.ofReal (1-a.toReal) = 1-a := by
    rw [ENNReal.ofReal_sub 1 h0.le,ENNReal.ofReal_one,he]
  let A := a⁻¹ • S
  let B := (1-a)⁻¹ • (W-S)
  haveI : IsFiniteMeasure S := isFiniteMeasure_of_le W hS
  have hBmass : (W-S) univ = 1-a := by
    rw [Measure.sub_apply MeasurableSet.univ hS,measure_univ]
  have hA : IsProbabilityMeasure A := normalize_mass ha ha1.le
  have hB : IsProbabilityMeasure B := by
    constructor
    dsimp only [B]
    rw [Measure.smul_apply,smul_eq_mul,hBmass,
      ENNReal.inv_mul_cancel (by rw [←he']; exact (ENNReal.ofReal_pos.mpr hγ).ne')
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  have hsum : ENNReal.ofReal (1-(1-a.toReal)) • A +
      ENNReal.ofReal (1-a.toReal) • B = W := by
    rw [sub_sub_cancel,he,he']
    dsimp only [A,B]
    rw [smul_smul,smul_smul,ENNReal.mul_inv_cancel ha.ne' haf,
      ENNReal.mul_inv_cancel (by rw [←he']; exact (ENNReal.ofReal_pos.mpr hγ).ne')
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),one_smul,one_smul,add_comm,
      Measure.sub_add_cancel_of_le hS]
  have hAA : A ≪ ν := ((Measure.absolutelyContinuous_of_le hS).trans hW).smul_left _
  have hBB : B ≪ ν := ((Measure.absolutelyContinuous_of_le Measure.sub_le).trans hW).smul_left _
  have hk := restore_klDiv_mix_lower A B ν hAA hBB hγ hγ1
  rw [hsum,sub_sub_cancel,he] at hk
  exact hk

/-- A shared product of auxiliary random variables has no information cost. -/
theorem klDiv_prod_common {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (ν : Measure β) [IsProbabilityMeasure ν] :
    klDiv (P.prod ν) (Q.prod ν) = klDiv P Q := by
  rw [← Measure.compProd_const, ← Measure.compProd_const]
  exact klDiv_compProd_left P Q (ProbabilityTheory.Kernel.const α ν)

/-- Use a comparison map on only the observed representatives and common noise. A
dominating comparison experiment may keep its rejected cases as fresh reference samples
to avoid ever assuming absolute continuity of a conditional representative law. -/
theorem retained_kl_comparison {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ν : Measure β) [IsProbabilityMeasure ν] {F : α × β → γ} (hF : Measurable F)
    {S π : Measure γ} [IsProbabilityMeasure π]
    (hS : S ≤ (P.prod ν).map F) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCf : C ≠ ⊤)
    (hC : (Q.prod ν).map F ≤ C • π) (ha : 0 < S univ) (ha1 : S univ < 1) :
    S univ * klDiv ((S univ)⁻¹ • S) π ≤ klDiv P Q +
      ENNReal.ofReal (Real.log C.toReal) + ENNReal.ofReal (Real.binEntropy (1-(S univ).toReal)) := by
  have hW : IsProbabilityMeasure ((P.prod ν).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hZ : IsProbabilityMeasure ((Q.prod ν).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  by_cases htop : klDiv P Q = ⊤
  · simp [htop]
  have hdp : klDiv ((P.prod ν).map F) ((Q.prod ν).map F) ≤ klDiv P Q := by
    rw [← klDiv_prod_common P Q ν]
    exact klDiv_map_le (P.prod ν) (Q.prod ν) hF
  have hpq' := (klDiv_ne_top_iff.1 (hdp.trans_lt (lt_top_iff_ne_top.mpr htop)).ne).1
  have hb := retained_kl_lower hS (hpq'.trans (restore_ac_of_le_smul hC)) ha ha1
  exact hb.trans (add_le_add ((ref_shift hC0 hCf hC).trans (add_le_add hdp le_rfl)) le_rfl)

/-- Averaging exact marginal entropies over uniform relabelling. Good lists no
longer need a pointwise RN bound; this is crucial for arbitrary correlated inputs. -/
theorem avg_label_kl {ι α : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace α]
    (B : Finset ι) (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    (ν : Measure α) [IsProbabilityMeasure ν] {K J : ℝ≥0∞}
    (hgood : ∀ i, i ∉ B → klDiv (P i) ν ≤ K)
    (hbad : ∀ i, i ∈ B → klDiv (P i) ν ≤ J) :
    klDiv ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, P i) ν ≤
      K + ((Fintype.card ι : ℝ≥0∞)⁻¹ * B.card) * J := by
  classical
  have h := KineticRiesz.Impl.LaneG.FailEnt.klDiv_avg_le ν P Finset.univ Finset.univ_nonempty
  simp only [Finset.card_univ] at h
  refine h.trans ?_
  have hh (i : ι) : klDiv (P i) ν ≤ K + (if i ∈ B then J else 0) := by
    by_cases hi : i ∈ B
    · simp only [if_pos hi]
      exact (hbad i hi).trans le_add_self
    · simpa [hi] using hgood i hi
  refine (mul_le_mul_right (Finset.sum_le_sum (fun i _ => hh i)) _).trans_eq ?_
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, ← Finset.sum_filter,
    show Finset.univ.filter (fun i => i ∈ B) = B by ext; simp,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,mul_add,
    ← mul_assoc,ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _),one_mul,← mul_assoc]

end KineticRiesz.Pro.PrMany
