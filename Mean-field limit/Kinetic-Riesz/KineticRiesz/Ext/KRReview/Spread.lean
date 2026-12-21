module
public import KineticRiesz.Ext.KRReview.FromPick
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.FailEnt Traj
variable {s lam h B R η c K ℓ A L U V : ℝ} {τ : Fin n → ℝ}
  {g x y : ℝ → Config d (2*n)} {δ : FailData d} {j : ℕ}
local notation "J" => Fin (2*n)
local notation "Conf" => Config d (2*n)
local notation "Ω" => (Fin n → Param d)


theorem delta_spread (hd : 2 ≤ d) (hs : 0 < s) (hlam : 0 < lam) (hδ : IsFailData d s δ) :
  ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ}, 0 < n → ∀ {a B R c U V : ℝ} {j : ℕ} {o : Bool}
    {Q Q' : Fin n → Param d} {W W' : Fin n → ℝ → Config d 2},
    (∀ i, Q i ∈ core δ j) → (∀ i, Q' i ∈ core δ j) → (coords o Q).2 = (coords o Q').2 →
    Traj.Admissible s lam (stepH a (2*n)) B R c (stepH (1/s) (2*n)) U V Q W →
    Traj.Admissible s lam (stepH a (2*n)) B R c (stepH (1/s) (2*n)) U V Q' W' →
    Traj.Delta (stepH a (2*n)) (stepH (1/s) (2*n)) (D * spread a o Q Q') Q Q' W W' := by
  obtain ⟨T,hT,hdom,hcut⟩ := compact_cut hd hs hδ
  obtain ⟨α,hα,hmin⟩ := compact_pos_lower hT (f:=fun k : PairParam d => k.1) continuous_fst
    (fun k hk => (hdom k hk).1)
  obtain ⟨L,hL,hf⟩ := pair_lipschitz hd hs hlam hδ
  let D := max 1 (L * max 1 (2 / α))
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro n hn a B R c U V j o Q Q' W W' hQ hQ' he F F'
  have hN : 0 < 2*n := by positivity
  have hh : 0 < stepH a (2*n) := by unfold stepH; positivity
  have hl : 0 < stepH (1/s) (2*n) := by unfold stepH; positivity
  let E := spread a o Q Q'
  have hE : 0 ≤ E := dist_nonneg
  have hDE : E ≤ D * E := le_mul_of_one_le_left hE (le_max_left _ _)
  have hctrl := spread_control (o:=o) (Q:=Q) (Q':=Q') hh
  have hcoord (i : Fin n) : L * dist (Q i).2.1 (Q' i).2.1 ≤ D * E := by
    obtain ⟨k,hk,heq⟩ := hcut j _ (hQ i).2.1
    have hi : α ≤ (Q i).2.1.1 := (congrArg Prod.fst heq : k.1 = (Q i).2.1.1) ▸ hmin k hk
    have hf := pick_inverse hα (hQ i).2.1 (hQ' i).2.1 hi (o:=o)
      (congrFun he i) (hctrl i).2.2.1
    apply (mul_le_mul_of_nonneg_left hf hL.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hE
  refine ⟨mul_nonneg hD.le hE,?_,?_,?_,?_,?_⟩
  · intro i
    rw [(F.hw i).h0,(F'.hw i).h0]
    exact (hf _ hN j _ (hQ i).2.1 _ (hQ' i).2.1).1.trans
      (mul_le_mul_of_nonneg_left (hcoord i) hl.le)
  · intro i
    rw [(F.hw i).h0,(F'.hw i).h0]
    exact (hf _ hN j _ (hQ i).2.1 _ (hQ' i).2.1).2.trans (hcoord i)
  · exact fun i => (hctrl i).1.trans (mul_le_mul_of_nonneg_left hDE hh.le)
  · exact fun i => (hctrl i).2.1.trans hDE
  · exact fun i => (hctrl i).2.2.2.trans (mul_le_mul_of_nonneg_left hDE hh.le)

#print axioms delta_spread
end KineticRiesz.Pro.Round
