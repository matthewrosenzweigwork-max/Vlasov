module
public import KineticRiesz.Pro.ClassRepKernel
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClass

def repAcc (K : Pos d → Pos d) (hq : 2*q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (exc : Finset (Fin n)) (x : Fin n → Pos d) (i : Fin n) : Pos d :=
  (N : ℝ)⁻¹ • ∑ α ∈ nzIdx (side i), repK K hq i i (gridAngle α) x +
    ∑ j ∈ Finset.univ.erase i, gridWeight N side j •
      (if i ∉ exc ∧ j ∉ exc then
        (Fintype.card (GridIdx (side j)) : ℝ)⁻¹ •
          ∑ α : GridIdx (side j), repK K hq i j (gridAngle α) x
       else ((2 * Real.pi) ^ q)⁻¹ • ∫ α in torusBox q, repK K hq i j α x)

theorem repAcc_bound {K : Pos d → Pos d} {L : ℝ≥0} {B : ℝ}
    (hK : LipschitzWith L K) (hb : ∀ x, ‖K x‖ ≤ B)
    (hq : 2*q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ) (exc : Finset (Fin n)) :
    ∃ L : ℝ≥0, ∃ B : ℝ, LipschitzWith L (repAcc K hq N side exc) ∧
      ∀ x, ‖repAcc K hq N side exc x‖ ≤ B := by
  have hp (i j : Fin n) α : RepBound (repK K hq i j α) :=
    ⟨⟨_,repK_lip hK hq i j α⟩,B,fun _ => hb _⟩
  refine repBound_pi (f := fun i x => repAcc K hq N side exc x i) (fun i => ?_)
  unfold repAcc
  apply RepBound.add
  · exact (repBound_sum _ (fun α _ => hp i i (gridAngle α))).smul _
  · refine repBound_sum _ (fun j _ => ?_)
    apply RepBound.smul
    by_cases h : i ∉ exc ∧ j ∉ exc
    · simp only [if_pos h]
      exact (repBound_sum _ (fun α _ => hp i j (gridAngle α))).smul _
    · simp only [if_neg h]
      exact (repBound_avg hK hb hq i j).smul _

theorem self_recovered {δ : ℝ} (hδ : 0 < δ) (hq : 2*q ≤ d) (S : Fin q → ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ α ∈ nzIdx S, ∀ x : Pos d, (∀ l, δ ≤ planeRadius q hq l x) →
      2 ≤ R * ‖x - planeRotation q hq (gridAngle α) x‖ := by
  refine (eventually_all_finite (nzIdx S).finite_toSet).2 ?_
  intro α hα
  let u := fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)
  have hu : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro hz
    obtain ⟨l,hl⟩ := (Finset.mem_filter.mp hα).2
    have hS : (0:ℝ) < S l := by exact_mod_cast Nat.zero_lt_of_lt (α l).isLt
    have hne := abs_pos.mp (lt_of_lt_of_le zero_lt_one (one_le_abs_shortRep _ hl))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hne)
      hS.ne' (congrFun hz l)
  have hc : 0 < 2 * δ / Real.pi * ‖u‖ := by positivity
  filter_upwards [eventually_ge_atTop (2 / (2 * δ / Real.pi * ‖u‖)),
    eventually_ge_atTop (0:ℝ)] with R hR hR' x hx
  exact ((div_le_iff₀ hc).1 hR).trans
    (mul_le_mul_of_nonneg_left (r_le_norm_sub_rot hq α hδ x hx).1 hR')

theorem repAcc_recover {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (s : ℝ)
    (hq : 2*q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ) (exc : Finset (Fin n)) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Fin n → Pos d,
      (∀ i l, δ ≤ planeRadius q hq l (x i)) →
      (∀ i j, i ≠ j → ρ ≤ gridDist q hq (x i) (x j)) →
      repAcc (truncK R (rieszForce s)) hq N side exc x = accR s hq N side exc x := by
  have hs : ∀ᶠ R : ℝ in atTop, ∀ i : Fin n, ∀ α ∈ nzIdx (side i), ∀ y : Pos d,
      (∀ l, δ ≤ planeRadius q hq l y) → 2 ≤ R * ‖y - planeRotation q hq (gridAngle α) y‖ :=
    eventually_all.mpr (fun i => self_recovered hδ hq (side i))
  filter_upwards [hs,eventually_ge_atTop (2 / ρ),eventually_gt_atTop (0:ℝ)] with R hr hR hR' x hx hd
  have he (i j : Fin n) (hij : i ≠ j) (α : Fin q → ℝ) :
      repK (truncK R (rieszForce s)) hq i j α x =
        rieszForce s (x i - planeRotation q hq α (x j)) :=
    truncK_eq hR' _ (((div_le_iff₀ hρ).mp hR).trans
      (mul_le_mul_of_nonneg_left ((hd i j hij).trans
        (gridDist_le_dist_rot q hq (x i) (x j) α)) hR'.le))
  funext i
  unfold repAcc accR selfForce
  congr 1
  · exact congrArg (fun y : Pos d => (N:ℝ)⁻¹ • y) (Finset.sum_congr rfl fun α hα =>
      truncK_eq hR' _ (hr i α hα (x i) (hx i)))
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hh := he i j (Finset.mem_erase.mp hj).1.symm
    unfold angAvgForce
    simp_rw [hh]

theorem exists_rep_flow {δ ρ T s : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hq : 2*q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ) (exc : Finset (Fin n)) (hT : 0 ≤ T) :
    ∃ (Y : ℝ → Config d n → Config d n) (A : (Fin n → Pos d) → Fin n → Pos d),
      (∀ z, Y 0 z = z) ∧ Continuous (fun p : ℝ × Config d n => Y p.1 p.2) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Y u z)
        (repField A (Y t z)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Y t) volume volume) ∧
      Continuous A ∧
      ∀ x : Fin n → Pos d, (∀ i l, δ ≤ planeRadius q hq l (x i)) →
      (∀ i j, i ≠ j → ρ ≤ gridDist q hq (x i) (x j)) → A x = accR s hq N side exc x := by
  obtain ⟨R,hR,hrec⟩ := ((eventually_ge_atTop 1).and
    (repAcc_recover hδ hρ s hq N side exc)).exists
  obtain ⟨CK,-,hK⟩ := Impl.LaneG.Failure.kernelBounds_rieszForce (d := d) hs
  obtain ⟨L,hL⟩ := exists_lipschitz_truncK (Impl.LaneG.Failure.contDiffOn_rieszForce s) hK hs hR
  obtain ⟨B,hB⟩ := exists_bound_truncK hK hs hR
  obtain ⟨L',B',hL',hB'⟩ := repAcc_bound hL hB hq N side exc
  obtain ⟨Y,hY,hc,hd,hm⟩ := rep_flow hT hL' hB'
  exact ⟨Y,_,hY,hc,hd,hm,hL'.continuous,hrec⟩

#print axioms exists_rep_flow
end KineticRiesz.Pro.Class
