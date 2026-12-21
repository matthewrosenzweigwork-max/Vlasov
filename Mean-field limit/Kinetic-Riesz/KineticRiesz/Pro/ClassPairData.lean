module

public import KineticRiesz.Pro.ClassPairSum

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open ProbabilityTheory KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {n : ℕ}


/-- The precise nonidentical pair hypotheses from lem:mom with
measurability for the stopped law. -/
structure PairData (μ : Fin n → Measure E) (B : Fin n → Fin n → E → E → ℝ)
    (C L M : ℝ) : Prop where
  centered : ∀ i j, i < j → IsCentered (μ i) (μ j) (B i j)
  meas : ∀ i j, i < j → Measurable (Function.uncurry (B i j))
  normB : kernelB μ B ≤ ENNReal.ofReal C
  normL : kernelL μ B ≤ ENNReal.ofReal L
  normM : kernelM μ B ≤ ENNReal.ofReal M

variable {μ : Fin n → Measure E} {B : Fin n → Fin n → E → E → ℝ} {C L M : ℝ}

theorem PairData.mono (h : PairData μ B C L M)
    {C' L' M' : ℝ} (hc : C ≤ C') (hl : L ≤ L') (hm : M ≤ M') :
    PairData μ B C' L' M' :=
  ⟨h.centered, h.meas, h.normB.trans (ENNReal.ofReal_le_ofReal hc),
    h.normL.trans (ENNReal.ofReal_le_ofReal hl), h.normM.trans (ENNReal.ofReal_le_ofReal hm)⟩

theorem PairData.of_pointwise [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i j, i < j → IsCentered (μ i) (μ j) (B i j) ∧ Measurable (Function.uncurry (B i j)) ∧
      eLpNorm (Function.uncurry (B i j)) 2 ((μ i).prod (μ j)) ≤ ENNReal.ofReal C ∧
      (∀ᵐ z ∂μ i, eLpNorm (B i j z) 2 (μ j) ≤ ENNReal.ofReal L) ∧
      (∀ᵐ y ∂μ j, eLpNorm (fun z => B i j z y) 2 (μ i) ≤ ENNReal.ofReal L) ∧
      (∀ᵐ p ∂((μ i).prod (μ j)), |B i j p.1 p.2| ≤ M)) : PairData μ B C L M := by
  refine ⟨fun i j hij => (h i j hij).1, fun i j hij => (h i j hij).2.1,
    iSup_le fun i => iSup_le fun j => iSup_le fun hij => (h i j hij).2.2.1,
    iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_,
    iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_⟩
  · exact max_le (essSup_le_of_ae_le _ (h i j hij).2.2.2.1)
      (essSup_le_of_ae_le _ (h i j hij).2.2.2.2.1)
  · rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [(h i j hij).2.2.2.2.2] with p hp
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hp
    exact (h i j hij).2.1.aestronglyMeasurable

theorem PairData.stat_meas (h : PairData μ B C L M) :
    Measurable (ustatNonident B (fun i (x : Fin n → E) => x i)) := by
  unfold ustatNonident
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun p hp => ?_)
  exact (h.meas p.1 p.2 (Finset.mem_filter.mp hp).2).comp
    ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2) : Measurable (fun x : Fin n → E => (x p.1,x p.2)))

theorem PairData.sum [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ℕ) (B : ℕ → Fin n → Fin n → E → E → ℝ)
    {C L M : ℕ → ℝ} (hpos : ∀ k ∈ S, 0 ≤ C k ∧ 0 ≤ L k ∧ 0 ≤ M k)
    (h : ∀ k ∈ S, PairData μ (B k) (C k) (L k) (M k)) :
    PairData μ (fun i j z y => ∑ k ∈ S, B k i j z y)
      (∑ k ∈ S, C k) (∑ k ∈ S, L k) (∑ k ∈ S, M k) := by
  obtain ⟨hc,hl,hm⟩ := pair_sum_bounds μ S B hpos
    (fun k hk => (h k hk).normB) (fun k hk => (h k hk).normL) (fun k hk => (h k hk).normM)
  exact ⟨fun i j hij => pair_center_sum _ _ S (fun k => B k i j) (fun k hk => (h k hk).centered i j hij),
    fun i j hij => Finset.measurable_fun_sum S (fun k hk => (h k hk).meas i j hij),hc,hl,hm⟩

end KineticRiesz.Pro.Class
