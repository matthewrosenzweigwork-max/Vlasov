module
public import KineticRiesz.Ext.KRObs.Chart
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

theorem select_dist (V : Bool) {h : ℝ} (hh : 0 < h) (j : Fin d) (z y : Phase d) :
    |select V (scaleP h z) j - select V (scaleP h y) j| ≤ side V h * dist z y := by
  have A (x y : Pos d) : |x j - y j| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) j
  cases V
  · simp only [select,side,scaleP,Bool.false_eq_true,↓reduceIte,PiLp.smul_apply,smul_eq_mul,
      ← mul_sub,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((A _ _).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)) hh.le
  simp only [select,side,scaleP,↓reduceIte,one_mul]
  exact (A _ _).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)

def free (V : Bool) (u r : ℝ) (z : Duo d) : Prop :=
  ∀ j : Fin d, j.val ≠ d - 1 → clear u r (select V z.1 j) ∧ clear u r (select V z.2 j)

theorem cell_match {V : Bool} {h u r : ℝ} (hh : 0 < h) (hu : 0 < u)
    {z y : Duo d} (hc : free V u (side V h * r) (scaleZ h z)) (he : dist y z < r) :
    cells V u (scaleZ h z) (scaleZ h y) := by
  have hs : 0 < side V h := by cases V <;> simp [side,hh]
  intro j hj
  exact ⟨(hc _ hj).1.floor_eq hu ((select_dist V hh _ _ _).trans_lt
    ((mul_lt_mul_iff_right₀ hs).mpr ((max_lt_iff.mp (by rw [Prod.dist_eq] at he; exact he)).1))),
    (hc _ hj).2.floor_eq hu ((select_dist V hh _ _ _).trans_lt
    ((mul_lt_mul_iff_right₀ hs).mpr ((max_lt_iff.mp (by rw [Prod.dist_eq] at he; exact he)).2)))⟩

theorem match_one (V : Bool) (I : Finset (Fin d)) {h u r : ℝ} (hh : 0 < h) (hu : 0 < u)
    {p : Active d} {e : Duo d}
    (hc : free V u (side V h * r) (broken h p)) (he : ‖e‖ < r)
    (he' : dist (broken 1 (recover V I (broken 1 (scaleA h⁻¹ p) + e)))
      (broken 1 (scaleA h⁻¹ p)) < r)
    (ha : agree V I (broken 1 (scaleA h⁻¹ p) + e)
      (broken 1 (recover V I (broken 1 (scaleA h⁻¹ p) + e))))
    (hs : signOK (broken 1 (scaleA h⁻¹ p) + e)) :
    observe V I u (scaleZ h (broken 1 (scaleA h⁻¹ p) + e)) =
    observe V I u (broken h (scaleA h (recover V I (broken 1 (scaleA h⁻¹ p) + e)))) := by
  rw [←scale_broken]
  refine observe_eq (z := scaleZ h _) hs (agree_scale ha h) ?_
  have H : free V u (side V h * r) (scaleZ h (broken 1 (scaleA h⁻¹ p))) := by
    rwa [scale_broken, scaleA_inv hh.ne']
  have hf : dist (broken 1 (scaleA h⁻¹ p)+e) (broken 1 (scaleA h⁻¹ p)) < r := by simpa
  intro j hj
  obtain ⟨hx,hy⟩ := cell_match hh hu H hf _ hj
  obtain ⟨hx',hy'⟩ := cell_match hh hu H he' _ hj
  exact ⟨hx.symm.trans hx',hy.symm.trans hy'⟩

theorem unscale_dist {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (p q : Active d) :
    dist (scaleA h p) (scaleA h q) ≤ dist p q := by
  simp only [scaleA,Prod.dist_eq]
  have h' : dist (h • p.1) (h • q.1) ≤ dist p.1 q.1 := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hh,←dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg hh'
  exact max_le_max h' le_rfl

end KRObs
