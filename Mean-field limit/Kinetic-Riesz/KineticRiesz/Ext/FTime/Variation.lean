module
public import KineticRiesz.Ext.FTime.Scalar

/-! Scalar complex variation by the fundamental theorem of calculus. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {k : ℕ} {ν T s t : ℝ} {Y D : ℝ → ℂ}

theorem scalar_variation (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hc : ContinuousOn Y (Icc 0 T))
    (hd : ∀ r ∈ Ioo 0 T, HasDerivAt Y (D r) r)
    (hm : Measurable D) {C : ℝ → ℝ}
    (hi : IntegrableOn C (Icc 0 T))
    (h : ∀ r, ‖D r‖ ≤ C r) :
    ‖Y t - Y s‖ ≤ ∫ r in Icc s t, C r := by
  have hi' : IntegrableOn C (Icc s t) := hi.mono_set (Icc_subset_Icc hs.1 ht.2)
  have hD : IntegrableOn D (Icc s t) :=
    hi'.mono' hm.aestronglyMeasurable (Eventually.of_forall h)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hc.mono (Icc_subset_Icc hs.1 ht.2))
    (fun r hr => hd r (Ioo_subset_Ioo hs.1 ht.2 hr))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hD)
  rw [← hftc,intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hD.norm hi' h)

theorem scalar_uniform (hν : 1 ≤ ν) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hc : ContinuousOn Y (Icc 0 T))
    (hd : ∀ r ∈ Ioo 0 T, HasDerivAt Y (D r) r)
    (hy : Measurable Y) (hm : Measurable D)
    (hi : IntegrableOn (fun r => scalarCost k ν (Y r) (D r)) (Icc 0 T)) :
    ‖Y t‖^k ≤ ν * ((1/T + (k:ℝ)+1) * ∫ r in Icc 0 T, scalarCost k ν (Y r) (D r)) := by
  have hν' : 0 < ν := one_pos.trans_le hν
  let C := fun r => scalarCost k ν (Y r) (D r)
  let W := ∫ r in Icc 0 T, C r
  have hW : 0 ≤ W := integral_nonneg (fun r => (by positivity : 0 ≤ ‖Y r‖^k).trans
    (scalar_small k hν' (Y r) (D r)))
  let E := fun r => (k:ℂ) * Y r^(k-1) * D r
  have hE : Measurable E := (measurable_const.mul (hy.pow_const _)).mul hm
  have hC : ∀ r, 0 ≤ C r := fun r =>
    (by positivity : 0 ≤ ‖Y r‖^k).trans (scalar_small k hν' (Y r) (D r))
  have hvar (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      ‖Y b^k - Y a^k‖ ≤ (k:ℝ)*ν*W := by
    have hi' : IntegrableOn (fun r => (k:ℝ)*ν*C r) (Icc 0 T) := hi.const_mul _
    refine le_trans (scalar_variation (Y := fun r => Y r^k) ha hb hab (hc.pow _)
      (fun r hr => (hd r hr).pow k) hE hi' (fun r => scalar_large k hν' (Y r) (D r))) ?_
    refine le_trans (setIntegral_mono_set hi'
      (Eventually.of_forall (fun r => mul_nonneg (by positivity) (hC r)))
      (Eventually.of_forall (fun _ h => Icc_subset_Icc ha.1 hb.2 h))) ?_
    rw [integral_const_mul]
  have hu (r : ℝ) (hr : r ∈ Icc 0 T) : ‖Y t‖^k - (k:ℝ)*ν*W ≤ C r := by
    have hu : ‖Y t^k - Y r^k‖ ≤ (k:ℝ)*ν*W := by
      rcases le_total r t with hrt|hrt
      · exact hvar r t hr ht hrt
      rw [norm_sub_rev]
      exact hvar t r ht hr hrt
    have hj := norm_sub_norm_le (Y t^k) (Y r^k)
    rw [norm_pow,norm_pow] at hj
    linarith [show ‖Y r‖^k ≤ C r from scalar_small k hν' (Y r) (D r)]
  have hg : (∫ _r in Icc 0 T, ‖Y t‖^k - (k:ℝ)*ν*W) ≤ W :=
    integral_mono_ae (integrableOn_const (by simp)) hi
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using hu r hr)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le,sub_zero,smul_eq_mul] at hg
  have hr : ‖Y t‖^k - (k:ℝ)*ν*W ≤ W / T := (le_div_iff₀' hT).mpr hg
  have hh := le_mul_of_one_le_left (div_nonneg hW hT.le) hν
  change _ ≤ ν * ((1/T+(k:ℝ)+1)*W)
  simp only [div_eq_mul_inv] at hr hh ⊢
  linarith [mul_nonneg hν'.le hW]

theorem scalar_increment (hν : 1 ≤ ν) (hT : 0 < T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s < t)
    (hc : ContinuousOn Y (Icc 0 T))
    (hd : ∀ r ∈ Ioo 0 T, HasDerivAt Y (D r) r)
    (hm : Measurable D)
    (hi : IntegrableOn (fun r => scalarCost k ν (Y r) (D r)) (Icc 0 T)) :
    ‖Y t - Y s‖ ≤ (t-s)^((2:ℝ)/7) *
      (ν*((1/T + (k:ℝ)+1) * ∫ r in Icc 0 T, scalarCost k ν (Y r) (D r))) := by
  have hν' : 0 < ν := one_pos.trans_le hν
  let C := fun r => scalarCost k ν (Y r) (D r)
  let W := ∫ r in Icc 0 T, C r
  have hC (r : ℝ) : 1 ≤ C r := (le_add_of_nonneg_right (by positivity)).trans
    (scalar_one k hν' (Y r) (D r))
  have hW : T ≤ W := by
    have h : (∫ _r in Icc 0 T, (1:ℝ)) ≤ W := integral_mono
      (integrableOn_const (by simp)) hi hC
    simpa [setIntegral_const,Real.volume_real_Icc_of_le hT.le] using h
  have hw : (∫ r in Icc s t, C r) ≤ W := setIntegral_mono_set hi
    (Eventually.of_forall (fun r => zero_le_one.trans (hC r)))
    (Eventually.of_forall (fun _ h => Icc_subset_Icc hs.1 ht.2 h))
  have ha := sub_pos.mpr hst
  have hi' : IntegrableOn (fun r => ν * ((t-s)^((2:ℝ)/7) * C r + (t-s)^(-(5:ℝ)/7)))
      (Icc 0 T) :=
    ((hi.const_mul _).add (integrableOn_const (by simp))).const_mul _
  refine le_trans (scalar_variation hs ht hst.le hc hd hm hi'
    (fun r => scalar_deriv k hν' (Y r) (D r) ha)) ?_
  rw [integral_const_mul,integral_add
      ((hi.mono_set (Icc_subset_Icc hs.1 ht.2)).const_mul _) (integrableOn_const (by simp)),
    integral_const_mul,setIntegral_const,Real.volume_real_Icc_of_le hst.le,smul_eq_mul,
    show (t-s)*(t-s)^(-(5:ℝ)/7) = (t-s)^((2:ℝ)/7) by
      conv_lhs => lhs; rw [← Real.rpow_one (t-s)]
      rw [← Real.rpow_add ha]; norm_num]
  have hj : 1 ≤ W / T := (one_le_div hT).mpr hW
  have hk : 0 ≤ (k:ℝ)*W := mul_nonneg (by positivity) (hT.le.trans hW)
  rw [mul_left_comm ((t-s)^((2:ℝ)/7)) ν]
  change _ ≤ _ * (_ * ((1/T+(k:ℝ)+1)*W))
  apply mul_le_mul_of_nonneg_left _ hν'.le
  have hf : (∫ r in Icc s t, C r) + 1 ≤ (1/T+(k:ℝ)+1)*W := by
    simp only [div_eq_mul_inv] at hj ⊢
    linarith
  linarith [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (t-s)^((2:ℝ)/7))]

#print axioms scalar_uniform
#print axioms scalar_increment
end KineticRiesz.Pro.Fluct
