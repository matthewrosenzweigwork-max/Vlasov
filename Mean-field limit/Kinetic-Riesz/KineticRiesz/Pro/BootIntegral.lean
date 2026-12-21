module
public import KineticRiesz.Impl.LaneH.Packet.Scalar

/-! Time integration of a packet average. We include integrability so that
the bound is a genuine integral estimate even when σ ≥ 1. The average itself
need not be integrable without the vanishing factor τ−u. Manuscript lines
7513–7521, 7579–7591. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Packet
open Set Filter MeasureTheory
open KineticRiesz.Impl.LaneH.Packet

@[expose] def timeConstant (s δ σ : ℝ) : ℝ :=
  max 1 (2 ^ (s - 2 - δ)) * (1 / (2 - σ) + 1 / δ)

theorem timeConstant_nonneg {s δ σ : ℝ} (hδ : 0 < δ) (hσ2 : σ < 2) :
    0 ≤ timeConstant s δ σ := by
  have := sub_pos.2 hσ2
  unfold timeConstant
  positivity

theorem time_envelope {τ σ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) (hσ2 : σ < 2) (e : ℝ) :
    IntervalIntegrable (fun u => (τ-u)^(1-σ) * (1-u)^e) volume 0 τ := by
  have hi : IntervalIntegrable (fun r : ℝ => r^(1-σ)) volume 0 τ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hr : IntervalIntegrable (fun r : ℝ => (τ-r)^(1-σ)) volume 0 τ := by
    simpa only [sub_zero,sub_self] using (hi.comp_sub_left τ).symm
  apply hr.mul_continuousOn
  rw [uIcc_of_le hτ]
  refine ContinuousOn.rpow_const (by fun_prop) ?_
  intro u hu
  exact Or.inl (sub_ne_zero.2 (hu.2.trans_lt hτ1).ne')

theorem packet_time_integral {s δ σ τ C : ℝ} (hδ : 0 < δ)
    (hσ2 : σ < 2) (hσs : σ ≤ s) (hτ : 1/2 ≤ τ) (hτ1 : τ < 1) (hC : 0 ≤ C)
    {H : ℝ → ℝ} (hmeas : AEStronglyMeasurable
      (fun u => (τ-u) * (1-u)^(s-2) * H u) (volume.restrict (Ioc 0 τ)))
    (hH : ∀ u ∈ Ioo 0 τ, |H u| ≤ C * (1-u)^(-δ) * (τ-u)^(-σ)) :
    IntervalIntegrable (fun u => (τ-u) * (1-u)^(s-2) * H u) volume 0 τ ∧
    |∫ u in (0:ℝ)..τ, (τ-u) * (1-u)^(s-2) * H u| ≤ C * timeConstant s δ σ * (1-τ)^(-δ) := by
  have hτ0 : 0 ≤ τ := by linarith
  let F := fun u => (τ-u) * (1-u)^(s-2) * H u
  let g := fun u => C * ((τ-u)^(1-σ) * (1-u)^(s-2-δ))
  have hg : IntervalIntegrable g volume 0 τ :=
    (time_envelope hτ0 hτ1 hσ2 _).const_mul C
  have he : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc 0 τ → ‖F u‖ ≤ g u := by
    have h1 : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({τ} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 Real.volume_singleton
    filter_upwards [h1] with u hu hmem
    have hur := hmem.2.lt_of_ne (fun h => hu (mem_singleton_iff.2 h))
    have hr : 0 < τ-u := sub_pos.2 hur
    have hq : 0 < 1-u := sub_pos.2 (hur.trans hτ1)
    unfold F g
    rw [Real.norm_eq_abs, abs_mul,abs_of_pos (by positivity : 0 < (τ-u) * (1-u)^(s-2))]
    refine (mul_le_mul_of_nonneg_left (hH u ⟨hmem.1,hur⟩) (by positivity)).trans (le_of_eq ?_)
    rw [sub_eq_add_neg (1:ℝ) σ, Real.rpow_add hr, Real.rpow_one,
      sub_eq_add_neg (s-2) δ,Real.rpow_add hq]
    ring
  constructor
  · apply hg.mono_fun'
    · rwa [uIoc_of_le hτ0]
    · rw [uIoc_of_le hτ0]
      exact (ae_restrict_iff' measurableSet_Ioc).2 he
  · rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hτ0 he hg).trans ?_
    have h := time_integral_le (q := 1-τ) (s := s) hδ hσ2 hσs (sub_pos.2 hτ1) (by linarith)
    rw [sub_sub_cancel] at h
    unfold g
    rw [intervalIntegral.integral_const_mul,mul_assoc C]
    exact mul_le_mul_of_nonneg_left h hC

#print axioms packet_time_integral
end KineticRiesz.Pro.Packet
