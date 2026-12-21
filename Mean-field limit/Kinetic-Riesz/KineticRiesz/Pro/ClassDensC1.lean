module

public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicOrder2
public import KineticRiesz.Impl.LaneP.LemEst.LE10f

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

open Metric KineticRiesz.Impl.LaneA.LemEstPicClass

theorem continuous_spatial_derivative {f : ℝ → Phase d → ℝ} {B R : ℝ}
    (hf : Continuous (Function.uncurry f))
    (hd : ∀ t, ContDiff ℝ 2 (f t))
    (hB : ∀ t z, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ B)
    (hR : ∀ t z, f t z ≠ 0 → ‖z‖ ≤ R) :
    Continuous (fun p : ℝ × Phase d => fderiv ℝ (f p.1) p.2) := by
  have hB0 := (norm_nonneg _).trans (hB 0 0)
  have hlip : ∀ t z w, ‖fderiv ℝ (f t) z - fderiv ℝ (f t) w‖ ≤ B * ‖z - w‖ := by
    intro t
    refine Impl.LaneA.LemEstPicOrder2.lip_of_d2 (hd t) (fun z => ?_)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hB t z
  refine continuous_iff_continuousAt.2 fun p => Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hint⟩ := interp_small (X := Phase d) (Y := ℝ) (M := B+B) (by positivity) (half_pos hε)
  let K := closedBall p.1 1 ×ˢ closedBall (0 : Phase d) R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨r,hr,huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) δ hδ
  have hc := (hd p.1).continuous_fderiv (by norm_num)
  obtain ⟨r',hr',huc'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := p.2)) (ε/2) (half_pos hε)
  refine ⟨min (min r r') 1, by positivity, fun y hy => ?_⟩
  rw [Prod.dist_eq] at hy
  obtain ⟨hfst,hsnd⟩ := max_lt_iff.mp hy
  have hsup : ∀ z, ‖f y.1 z - f p.1 z‖ ≤ δ := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · have hy' : (y.1,z) ∈ K := ⟨(lt_min_iff.mp hfst).2.le, mem_closedBall_zero_iff.mpr hz⟩
      have hp' : (p.1,z) ∈ K := ⟨mem_closedBall_self (by norm_num), mem_closedBall_zero_iff.mpr hz⟩
      have ht : dist (y.1,z) (p.1,z) < r := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (lt_min_iff.mp (lt_min_iff.mp hfst).1).1
      rw [← dist_eq_norm]
      exact (huc _ hy' _ hp' ht).le
    · have he : ∀ t, f t z = 0 := fun t => Classical.byContradiction fun hh => hz (hR t z hh)
      rw [he, he, sub_self, norm_zero]; exact hδ.le
  have hdz := fun t z => ((hd t).differentiable (by norm_num) z).hasFDerivAt
  have hdiff : ‖fderiv ℝ (f y.1) y.2 - fderiv ℝ (f p.1) y.2‖ ≤ ε/2 := by
    refine hint _ _ (fun z => (hdz y.1 z).sub (hdz p.1 z)) hsup (fun z w => ?_) y.2
    rw [add_mul]
    exact (norm_sub_sub_le (fderiv ℝ (f y.1)) (fderiv ℝ (f p.1)) z w).trans
      (add_le_add (hlip _ _ _) (hlip _ _ _))
  have hz := huc' (lt_min_iff.mp (lt_min_iff.mp hsnd).1).2
  rw [← dist_eq_norm] at hdiff
  exact (dist_triangle _ (fderiv ℝ (f p.1) y.2) _).trans_lt
    ((add_lt_add_of_le_of_lt hdiff hz).trans_eq (add_halves ε))

end KineticRiesz.Pro.Class
