module
public import KineticRiesz.Ext.KRObs.Box
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


theorem box_cells {V : Bool} {I : Finset (Fin d)} {u h : ℝ} {z : Duo d} {r : Noise d}
    (hu : 0 < u) (hh : 0 < h) (hr : r ∈ box V I u h z) :
    cells V u (scaleZ h z) (scaleZ h (z + kick V I r)) := by
  intro i hi
  have H : r i ∈ fibers V I u h z i := mem_univ_pi.mp hr i
  simp only [fibers,hi,↓reduceIte] at H
  have he := (in_cell hu (side_pos V hh) H).2
  by_cases hI : i ∈ I <;> cases V <;>
    simp [select,scaleZ,scaleP,side,kick,part,hI,hi] at he ⊢ <;> exact he

theorem box_observed {V : Bool} {I : Finset (Fin d)} {u h : ℝ} {z : Duo d} {r : Noise d}
    (hu : 0 < u) (hh : 0 < h) (hr : r ∈ box V I u h z) (hz : signOK z) :
    observe V I u (scaleZ h (z + kick V I r)) = observe V I u (scaleZ h z) :=
  (observe_eq (z := scaleZ h z) hz (agree_scale (kick_agree V I z r) h) (box_cells hu hh hr)).symm

theorem box_dist {V : Bool} {I : Finset (Fin d)} {u h : ℝ} {z : Duo d} {r : Noise d}
    (hu : 0 < u) (hh : 0 < h) (hh' : h ≤ 1) (hr : r ∈ box V I u h z) :
    dist (scaleZ h (z + kick V I r)) (scaleZ h z) ≤ (d+1)*(u/side V h) := by
  have hg : dist (scaleZ h (z + kick V I r)) (scaleZ h z) ≤ dist (z + kick V I r) z := by
    have hp (p q : Phase d) : dist (scaleP h p) (scaleP h q) ≤ dist p q := by
      simp only [scaleP,Prod.dist_eq]
      apply max_le_max _ le_rfl
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hh,←dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg hh'
    rw [Prod.dist_eq, Prod.dist_eq (x := z + kick V I r)]
    exact max_le_max (hp _ _) (hp _ _)
  rw [dist_eq_norm (z + kick V I r) z,add_sub_cancel_left] at hg
  apply hg.trans
  have hm := box_part hu hh hr (· ∈ I)
  have hn := box_part hu hh hr (· ∉ I)
  cases V <;> simp only [kick,Bool.false_eq_true,↓reduceIte,Prod.norm_def,norm_zero,
      max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _)] <;> exact max_le hm hn

end KRObs
