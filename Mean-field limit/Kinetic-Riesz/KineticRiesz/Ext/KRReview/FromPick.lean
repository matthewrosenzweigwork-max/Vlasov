module
public import KineticRiesz.Ext.KRReview.CorePair
public import KineticRiesz.Ext.KRFinal.Branch
public import KineticRiesz.Ext.KRTraj.Delta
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


theorem pick_inverse {q p : AtPair d} {α D : ℝ} (hα : 0 < α)
    (hq : q ∈ pairCut δ j) (hp : p ∈ pairCut δ j)
    (hu : α ≤ q.1) {o : Bool} (he : (pick o q).2 = (pick o p).2)
    (hb : dist (pick o q).1 (pick o p).1 ≤ D) :
    dist q p ≤ max 1 (2/α) * D := by
  have hd := dist_nonneg.trans hb
  have ht : D ≤ max 1 (2/α) * D := le_mul_of_one_le_left hd (le_max_left _ _)
  have hm : 2/α * D ≤ max 1 (2/α) * D := mul_le_mul_of_nonneg_right (le_max_right _ _) hd
  have h0 : 0 ≤ max 1 (2/α) * D := hd.trans ht
  simp only [Prod.dist_eq,max_le_iff]
  cases o
  · simp only [pick, Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at he hb
    obtain ⟨h1,h2⟩ := unit_step hq.2.2.1 hp.2.2.1 hα hu hp.1.le hb
    rw [(srcS d).injective he.1,he.2,dist_self,dist_self,Real.dist_eq]
    exact ⟨h1.trans ht,h2.trans hm,h0,h0⟩
  · simp only [pick, ↓reduceIte,Prod.mk.injEq] at he hb
    obtain ⟨h1,h2⟩ := unit_step hq.2.2.2.2.1 hp.2.2.2.2.1 hα hu hp.1.le hb
    rw [LinearIsometryEquiv.dist_map] at h2
    rw [he.1,he.2,dist_self,dist_self,Real.dist_eq]
    exact ⟨h1.trans ht,h0,h2.trans hm,h0⟩

theorem turned_dist (o : Bool) (x y : Pos d) : dist (turned o x) (turned o y) = dist x y := by
  cases o <;> simp [turned,LinearIsometryEquiv.dist_map]

theorem spread_control {a : ℝ} {o : Bool} {Q Q' : Ω} (hh : 0 < stepH a (2*n)) (i : Fin n) :
    ‖origin Q i - origin Q' i‖ ≤ stepH a (2*n) * spread a o Q Q' ∧
    ‖boost Q i - boost Q' i‖ ≤ spread a o Q Q' ∧
    dist (pick o (Q i).2.1).1 (pick o (Q' i).2.1).1 ≤ spread a o Q Q' ∧
    |shift (stepH a (2*n)) Q i - shift (stepH a (2*n)) Q' i| ≤ stepH a (2*n) * spread a o Q Q' := by
  let h := stepH a (2*n)
  let D := spread a o Q Q'
  have hl : dist (KRObs.scaleA h⁻¹ (coord o (Q i)).1) (KRObs.scaleA h⁻¹ (coord o (Q' i)).1) ≤ D :=
    dist_le_pi_dist (KRObs.normalize h (coords o Q).1) (KRObs.normalize h (coords o Q').1) i
  simp only [KRObs.scaleA,coord,Prod.dist_eq,max_le_iff] at hl
  obtain ⟨h1,h2,h3,h4⟩ := hl
  have h' : 0 < h := hh
  rw [dist_eq_norm, ← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h'.le),
    ← dist_eq_norm,turned_dist,dist_eq_norm,inv_mul_le_iff₀ h'] at h1
  rw [turned_dist,dist_eq_norm] at h2
  rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm] at h4
  refine ⟨h1,h2,h3,?_⟩
  rw [shift, shift, ← mul_sub,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left h4 hh.le

#print axioms spread_control
end KineticRiesz.Pro.Round
