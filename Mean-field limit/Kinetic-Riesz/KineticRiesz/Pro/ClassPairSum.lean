module

public import KineticRiesz.Impl.LaneB.LemStatsA

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open ProbabilityTheory KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {n : ℕ}


theorem ae_finset {μ : Measure E} (S : Finset ℕ) {G : ℕ → E → Prop}
    (h : ∀ k ∈ S, ∀ᵐ z ∂μ, G k z) : ∀ᵐ z ∂μ, ∀ k ∈ S, G k z := by
  refine ae_all_iff.mpr fun k => ?_
  by_cases hk : k ∈ S
  · exact (h k hk).mono fun z hz _ => hz
  · exact Eventually.of_forall fun z hz => (hk hz).elim

theorem pair_center_sum (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Finset ℕ) (B : ℕ → E → E → ℝ)
    (hc : ∀ k ∈ S, IsCentered μ ν (B k)) :
    IsCentered μ ν (fun z y => ∑ k ∈ S, B k z y) := by
  refine ⟨integrable_finsetSum S fun k hk => (hc k hk).1, ?_, ?_⟩
  · have h : ∀ k ∈ S, ∀ᵐ z ∂μ, Integrable (B k z) ν ∧ ∫ y, B k z y ∂ν = 0 :=
      fun k hk => (hc k hk).1.prod_right_ae.and (hc k hk).2.1
    filter_upwards [ae_finset S h] with z hz
    rw [integral_finsetSum S (fun k hk => (hz k hk).1)]
    exact Finset.sum_eq_zero fun k hk => (hz k hk).2
  · have h : ∀ k ∈ S, ∀ᵐ y ∂ν, Integrable (fun z => B k z y) μ ∧ ∫ z, B k z y ∂μ = 0 :=
      fun k hk => (hc k hk).1.prod_left_ae.and (hc k hk).2.2
    filter_upwards [ae_finset S h] with y hy
    rw [integral_finsetSum S (fun k hk => (hy k hk).1)]
    exact Finset.sum_eq_zero fun k hk => (hy k hk).2

theorem bound_sum (μ : Measure E) {p : ℝ≥0∞} (hp : 1 ≤ p) (S : Finset ℕ)
    {B : ℕ → E → ℝ} {C : ℕ → ℝ} (hC : ∀ k ∈ S, 0 ≤ C k)
    (h : ∀ k ∈ S, eLpNorm (B k) p μ ≤ ENNReal.ofReal (C k)) :
    eLpNorm (fun z => ∑ k ∈ S, B k z) p μ ≤ ENNReal.ofReal (∑ k ∈ S, C k) := by
  rw [← show (∑ k ∈ S, B k) = (fun z => ∑ k ∈ S, B k z) from funext fun z =>
    Finset.sum_apply z S B, ENNReal.ofReal_sum_of_nonneg hC]
  exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum h)

theorem pair_sum_bounds (μ : Fin n → Measure E)
    (S : Finset ℕ) (B : ℕ → Fin n → Fin n → E → E → ℝ)
    {C L M : ℕ → ℝ} (hpos : ∀ k ∈ S, 0 ≤ C k ∧ 0 ≤ L k ∧ 0 ≤ M k)
    (hb : ∀ k ∈ S, kernelB μ (B k) ≤ ENNReal.ofReal (C k))
    (hl : ∀ k ∈ S, kernelL μ (B k) ≤ ENNReal.ofReal (L k))
    (hm : ∀ k ∈ S, kernelM μ (B k) ≤ ENNReal.ofReal (M k)) :
    let b := fun i j z y => ∑ k ∈ S, B k i j z y
    kernelB μ b ≤ ENNReal.ofReal (∑ k ∈ S, C k) ∧
    kernelL μ b ≤ ENNReal.ofReal (∑ k ∈ S, L k) ∧
    kernelM μ b ≤ ENNReal.ofReal (∑ k ∈ S, M k) := by
  refine ⟨iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_,
    iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_,
    iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_⟩
  · refine bound_sum ((μ i).prod (μ j)) (by norm_num : (1 : ℝ≥0∞) ≤ 2) S
      (B := fun k => Function.uncurry (B k i j)) (fun k hk => (hpos k hk).1) ?_
    intro k hk
    exact iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp (hb k hk) i) j) hij
  · have h (k) (hk : k ∈ S) := iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp (hl k hk) i) j) hij
    have hL := fun k hk => (hpos k hk).2.1
    refine max_le (essSup_le_of_ae_le _ ?_) (essSup_le_of_ae_le _ ?_)
    · have hsec : ∀ k ∈ S, ∀ᵐ z ∂μ i, eLpNorm (B k i j z) 2 (μ j) ≤ ENNReal.ofReal (L k) := by
        intro k hk
        filter_upwards [ENNReal.ae_le_essSup (fun z => eLpNorm (B k i j z) 2 (μ j))] with z hz
        exact hz.trans (le_trans (le_max_left _ _) (h k hk))
      filter_upwards [ae_finset S hsec] with z hz
      exact bound_sum (μ j) (by norm_num) S (B := fun k => B k i j z) hL hz
    · have hsec : ∀ k ∈ S, ∀ᵐ y ∂μ j, eLpNorm (fun z => B k i j z y) 2 (μ i) ≤ ENNReal.ofReal (L k) := by
        intro k hk
        filter_upwards [ENNReal.ae_le_essSup (fun y => eLpNorm (fun z => B k i j z y) 2 (μ i))] with y hy
        exact hy.trans (le_trans (le_max_right _ _) (h k hk))
      filter_upwards [ae_finset S hsec] with y hy
      exact bound_sum (μ i) (by norm_num) S (B := fun k z => B k i j z y) hL hy
  · refine bound_sum ((μ i).prod (μ j)) le_top S
      (B := fun k => Function.uncurry (B k i j)) (fun k hk => (hpos k hk).2.2) ?_
    intro k hk
    exact iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp (hm k hk) i) j) hij

end KineticRiesz.Pro.Class
