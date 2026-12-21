module
public import KineticRiesz.Ext.KRTraj.Weight
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z v a : ℝ → E} {s c ℓ T D : ℝ}

theorem majorant {r q : ℝ → ℝ} {u : ℝ} (hu : u ≤ T)
    (hv : ∀ t ∈ Icc u T, HasDerivAt v (a t) t)
    (hr : ∀ t ∈ Icc u T, HasDerivAt r (q t) t)
    (hc : ContinuousOn a (Icc u T))
    (hq : ContinuousOn q (Icc u T))
    (hb : ∀ t ∈ Icc u T, ‖a t‖ ≤ q t) :
    ‖v T - v u‖ ≤ r T - r u := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := a) (by rwa [uIcc_of_le hu])
    (hc.intervalIntegrable_of_Icc hu),
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := q) (by rwa [uIcc_of_le hu])
      (hq.intervalIntegrable_of_Icc hu)]
  exact intervalIntegral.norm_integral_le_of_norm_le hu
    (ae_of_all _ fun x hx => hb x (Ioc_subset_Icc_self hx))
    (hq.intervalIntegrable_of_Icc hu)

def vW (s c ℓ t : ℝ) : ℝ :=
  Real.exp (2*c/s*ℓ^s*(ℓ^(-s) - (ℓ+t)^(-s)))

def vW' (s c ℓ t : ℝ) : ℝ := vW s c ℓ t * (2*c*ℓ^s*(ℓ+t)^(-s-1))

theorem vW_der (hs : 0 < s) (hl : 0 < ℓ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (vW s c ℓ) (vW' s c ℓ t) t := by
  have hr := ((hasDerivAt_id' t).const_add ℓ).rpow_const
    (p := -s) (Or.inl (by positivity))
  refine ((((hr.const_sub (ℓ^(-s))).const_mul (2*c/s*ℓ^s)).exp)).congr_deriv ?_
  unfold vW' vW
  congr 1
  field_simp

theorem vW_cont (hs : 0 < s) (hl : 0 < ℓ) (c : ℝ) :
    ContinuousOn (vW s c ℓ) (Icc 0 T) := fun t ht => (vW_der hs hl c ht.1).continuousAt.continuousWithinAt

theorem vW'_cont (hs : 0 < s) (hl : 0 < ℓ) (c : ℝ) :
    ContinuousOn (vW' s c ℓ) (Icc 0 T) := by
  apply (vW_cont hs hl c).mul
  exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_id' _)).rpow_const
    (fun t ht => Or.inl (by change ℓ + t ≠ 0; linarith [ht.1])))

theorem vW_ge (hs : 0 < s) (hc : 0 ≤ c) (hl : 0 < ℓ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ vW s c ℓ t := by
  apply Real.one_le_exp
  have := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hl (le_add_of_nonneg_right ht) (neg_nonpos.mpr hs.le))
  positivity

theorem vW_le (hs : 0 < s) (hc : 0 ≤ c) (hl : 0 < ℓ) {t : ℝ} (ht : 0 ≤ t) :
    vW s c ℓ t ≤ Real.exp (2*c/s) := by
  apply Real.exp_le_exp.mpr
  apply le_trans (b := 2*c/s*ℓ^s*ℓ^(-s))
  · gcongr
    exact sub_le_self _ (by positivity)
  · rw [mul_assoc, ← Real.rpow_add hl,add_neg_cancel,Real.rpow_zero,mul_one]

theorem vW_mono (hs : 0 < s) (hc : 0 ≤ c) (hl : 0 < ℓ) {x t : ℝ} (hx : x ∈ Icc 0 t) :
    vW s c ℓ x ≤ vW s c ℓ t := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)

