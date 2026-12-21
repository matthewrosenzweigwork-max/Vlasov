module
public import KineticRiesz.Pro.ClassProjectMerge
/-! Averaging the pair contractions in both label orders. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {d n : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
variable {K : E → E → Pos d} {L : E → E → Pos d →L[ℝ] ℝ}
variable {B C M B' C' M' : ℝ≥0∞} {P Q : E → E → ℝ}
lemma shrink_card (S : Finset (Fin n)) (A : ℝ≥0∞) :
    ‖(n:ℝ)⁻¹‖ₑ * ((S.card:ℝ≥0∞) * A) ≤ A := by
  rw [← mul_assoc,Real.enorm_eq_ofReal (by positivity)]
  refine le_trans ?_ (one_mul A).le
  apply mul_le_mul_left
  have h : (S.card:ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_one.mpr (by
    by_cases hn : n = 0
    · simp [hn]
    · rw [inv_mul_le_iff₀ (by positivity),mul_one]; exact h)

lemma bounds_mean (S : Finset (Fin n)) (F : Fin n → E → E → ℝ)
    (h : ∀ i ∈ S, Bounds μ ν (F i) B C M) :
    Bounds μ ν (fun x y => (n:ℝ)⁻¹ * ∑ i ∈ S, F i x y) B C M := by
  have b := (bounds_sum S F h).mul (n:ℝ)⁻¹
  exact ⟨b.center,b.meas,b.joint.trans (shrink_card S _),
    b.row.mono fun _ hu => hu.trans (shrink_card S _),
    b.col.mono fun _ hu => hu.trans (shrink_card S _),
    b.sup.mono fun _ hu => hu.trans (shrink_card S _)⟩

def average (P : Fin n → Fin n → Fin n → E → E → ℝ) (j k : Fin n) (y z : E) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ i ≠ k), P i j k y z

def symAverage (P : Fin n → Fin n → Fin n → E → E → ℝ) (j k : Fin n) (y z : E) : ℝ :=
  average P j k y z + average P k j z y

theorem symAverage_data (m : Fin n → Measure E) [∀ i, IsProbabilityMeasure (m i)]
    (P : Fin n → Fin n → Fin n → E → E → ℝ)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Bounds (m j) (m k) (P i j k) B C M)
    {b c u : ℝ} (hb : B+B ≤ ENNReal.ofReal b) (hc : C+C ≤ ENNReal.ofReal c)
    (hu : M+M ≤ ENNReal.ofReal u) (hu0 : 0 ≤ u) :
    PairData m (symAverage P) b c u := by
  have ha (j k) (hjk : j ≠ k) : Bounds (m j) (m k) (average P j k) B C M :=
    bounds_mean (Finset.univ.filter (fun i => i ≠ j ∧ i ≠ k)) (fun i => P i j k)
      (fun i hi => h i j k (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2 hjk)
  apply PairData.of_pointwise
  intro j k hjk
  have g := (ha j k hjk.ne).add (ha k j hjk.ne').swap
  refine ⟨g.center,g.meas,g.joint.trans hb,g.row.mono fun x hx => hx.trans hc,
    g.col.mono fun x hx => hx.trans hc,?_⟩
  filter_upwards [g.sup] with p hp
  rw [Real.enorm_eq_ofReal_abs] at hp
  exact (ENNReal.ofReal_le_ofReal_iff hu0).mp (hp.trans hu)

#print axioms symAverage_data
end KineticRiesz.Pro.Class.Triple
