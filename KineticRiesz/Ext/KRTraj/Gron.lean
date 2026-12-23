module
public import KineticRiesz.Ext.KRTraj.Compare
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z v a : ℝ → E} {s c ℓ T D : ℝ}

theorem pos_var {M : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hl : 0 < ℓ)
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (v t) t) (hz0 : ‖z 0‖ ≤ ℓ*D)
    (hv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M*vW s c ℓ t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖z t‖ ≤ (D+M)*vW s c ℓ t*(ℓ+t) := by
  have h1 := vW_ge hs hc hl ht.1
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (f' := v) (C := M*vW s c ℓ t)
    (fun u hu => (hz u ⟨hu.1,hu.2.trans ht.2⟩).hasDerivWithinAt)
    (fun u hu => (hv u ⟨hu.1,hu.2.le.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (vW_mono hs hc hl ⟨hu.1,hu.2.le⟩) hM)) t ⟨ht.1,le_rfl⟩
  have h3 : 0 ≤ vW s c ℓ t := zero_le_one.trans h1
  linarith [norm_le_norm_sub_add (z t) (z 0), mul_le_mul_of_nonneg_right h1 (mul_nonneg hD hl.le),
    mul_nonneg (mul_nonneg hD h3) ht.1, mul_nonneg (mul_nonneg hM h3) hl.le]

theorem variation (hs : 0 < s) (hc : 0 ≤ c) (hl : 0 < ℓ) (hD : 0 ≤ D) (ht : 0 ≤ T)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (v t) t) (hz0 : ‖z 0‖ ≤ ℓ*D)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (a t) t) (hv0 : ‖v 0‖ ≤ D)
    (ha : ContinuousOn a (Icc 0 T))
    (hacc : ∀ t ∈ Icc 0 T, ‖a t‖ ≤ c * ℓ^s * (ℓ+t)^(-(s+2)) * ‖z t‖) :
    ‖z T‖ ≤ 4*Real.exp (2*c/s)*D*(ℓ+T) := by
  have hvcont : ContinuousOn v (Icc 0 T) := fun t h => (hv t h).continuousAt.continuousWithinAt
  have hw (t : ℝ) : 0 < vW s c ℓ t := Real.exp_pos _
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (hvcont.norm.div (vW_cont hs hl c) (fun t _ => (hw t).ne'))
  let M := ‖v t‖ / vW s c ℓ t
  have hM : 0 ≤ M := div_nonneg (norm_nonneg _) (hw t).le
  have hm' : ∀ y ∈ Icc 0 T, ‖v y‖ ≤ M*vW s c ℓ y :=
    fun y hy => (div_le_iff₀ (hw y)).mp (hm hy)
  have hp : ∀ {u}, u ∈ Icc 0 T → ‖z u‖ ≤ (D+M)*vW s c ℓ u*(ℓ+u) := fun hu => pos_var hs hc hl hD hM hz hz0 hm' hu

  let r (y : ℝ) := (D+M)/2 * vW s c ℓ y
  let q (y : ℝ) := (D+M)/2 * vW' s c ℓ y
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht'.2
  have hh : ‖v t - v 0‖ ≤ r t - r 0 := by
    refine majorant (q := q) ht'.1 (fun y hy => hv y (hsub hy))
      (fun y hy => (vW_der hs hl c hy.1).const_mul _)
      (ha.mono hsub) (continuousOn_const.mul (vW'_cont hs hl c)) ?_
    intro u hu
    have hu' := hsub hu
    have hr : 0 < ℓ + u := by linarith [hu.1]
    refine (hacc u hu').trans ((mul_le_mul_of_nonneg_left (hp hu') (by positivity)).trans_eq ?_)
    have hstep : (ℓ+u)^(-(s+2)) * (ℓ+u) = (ℓ+u)^(-s-1) := by
      rw [← Real.rpow_add_one hr.ne']; ring_nf
    unfold q vW'
    rw [← hstep]
    ring
  have hM3 : M ≤ 3 * D := by
    apply le_of_mul_le_mul_right _ (hw t)
    have he : M*vW s c ℓ t = ‖v t‖ := div_mul_cancel₀ _ (hw t).ne'
    have hr : 0 ≤ r 0 := mul_nonneg (by positivity) (hw _).le
    unfold r at hh hr
    linarith only [norm_le_norm_sub_add (v t) (v 0), hv0, hr, hh, he,
      mul_le_mul_of_nonneg_left (vW_ge hs hc hl ht'.1) hD]
  refine (hp (u := T) ⟨ht,le_rfl⟩).trans ?_
  rw [mul_right_comm 4 _ D]
  have hW := hw T
  gcongr
  · linarith
  · exact vW_le hs hc hl ht

