module
public import KineticRiesz.Ext.KRRec.Clock
public import KineticRiesz.Frozen.LaneG.IsCFSolutionIcc
public import KineticRiesz.LaneG.PerturbMotion
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

@[expose] def extSum (s : ℝ) (X : Config d (2*n)) (j : Fin (2*n)) :=
  ∑ k ∈ Finset.univ.filter (fun k => grpOf k ≠ grpOf j),
    ‖(X j).1 - (X k).1‖ ^ (-(s+2))

lemma ext_le (hs : 0 ≤ s) (hh : 0 < h) (hp : 0 < δ)
    {X Y : Config d (2*n)} (hX : NoCollision X) (hY : NoCollision Y)
    (hd : ∀ j, ‖(X j).1 - (Y j).1‖ ≤ 12 * h * δ)
    (j : Fin (2*n)) (hx : extSum s X j ≤ S) (hy : extSum s Y j ≤ S) :
    ‖extForce s X j - extForce s Y j‖ ≤ (s + 3)*(24*h*δ)*(S+S) := by
  unfold extForce
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)))
  unfold extSum
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hne : j ≠ k := fun h => (Finset.mem_filter.mp hk).2 (by rw [h])
  have hdif : ‖((X j).1 - (X k).1) - ((Y j).1 - (Y k).1)‖ ≤ 24*h*δ := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (hd j) (hd k)).trans_eq (by ring))
  exact (rieszForce_sub_le hs (sub_ne_zero.mpr (hX j k hne))
    (sub_ne_zero.mpr (hY j k hne))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdif (by positivity)) (by positivity))

@[expose] def coeff (s lam c : ℝ) := 16*(s+3)*lam*c^(-(s+2))

lemma coeff_nonneg (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hc : 0 < c) :
    0 ≤ coeff s lam c := by unfold coeff; positivity

lemma int_le (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hc : 0 < c) (hp : 0 < δ)
    {r : ℝ} (hr : 0 < r) (hsmall : (N:ℝ)⁻¹ ≤ r ^ s) :
    lam/N * (2 * ((s+3)*(2*(4*δ*r))*(c*r)^(-(s+2)))) ≤ δ * coeff s lam c * r⁻¹ := by
  rw [Real.mul_rpow hc.le hr.le, div_eq_mul_inv]
  calc _ ≤ lam * (r ^ s) * (2 * ((s+3)*(2*(4*δ*r))*(c^(-(s+2)) * r^(-(s+2))))) := by
          gcongr
       _ = _ := by
          rw [Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_two]
          have hr' := Real.rpow_pos_of_pos hr s
          unfold coeff
          field_simp
          ring

end KineticRiesz.Pro.Round.Recovery

