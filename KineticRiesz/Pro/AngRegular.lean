module

public import KineticRiesz.Pro.AngField

/-! Static regular part and linear decomposition for the angular cutoff. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

theorem field_ok_compact {f : Phase d → ℝ} (hf : ContDiff ℝ 1 f) {R : ℝ}
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) : FieldOK f := by
  have hc : HasCompactSupport f := HasCompactSupport.intro
    (isCompact_closedBall (0 : Phase d) R) (fun z hz => by
      by_contra hne; exact hz (mem_closedBall_zero_iff.2 (hR _ hne)))
  obtain ⟨G,hG⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  exact fieldOK_of_c1 hf hR hG (fun z => by simpa only [Real.norm_eq_abs] using hB z)

theorem regular_scale (hs0 : 0 ≤ s) (hs : s + 1 < d) (hs' : (d : ℝ) < s + 2)
    (hM : ∀ y, ‖fderiv ℝ (sbump d) y‖ ≤ M) (G R : ℝ) :
    ∃ a > 0, ∀ f : Phase d → ℝ, ContDiff ℝ 1 f →
      (∀ z, f z ≠ 0 → ‖z‖ ≤ R) → (∀ z, |f z| ≤ a) → (∀ z, ‖fderiv ℝ f z‖ ≤ G) →
      ∀ x, ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤ 1 := by
  let V := volume.real (closedBall (0 : Pos d) R)
  let J := angCoeff d s M * ((1 + G) * V)
  have hlim : Tendsto (fun a : ℝ => J * a ^ ((d : ℝ) - (s+1))) (𝓝 0) (𝓝 0) := by
    have h : 0 < (d : ℝ) - (s+1) := sub_pos.mpr hs
    have hc : ContinuousAt (fun a : ℝ => J * a ^ ((d : ℝ) - (s+1))) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr h.le))
    simpa [Real.zero_rpow h.ne'] using hc.tendsto
  have hl : ∀ᶠ a in 𝓝[>] (0 : ℝ), J * a ^ ((d : ℝ) - (s+1)) < 1 :=
    (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨a,hsmall,ha⟩ := (hl.and self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha
  obtain ⟨hi,he⟩ := angK_integral hs0 hs hs' ha0 M
  refine ⟨a,ha0,fun f hf hR hB hG x => ?_⟩
  have hsupp (x v) (hv : (x,v) ∈ tsupport f) : v ∈ closedBall (0 : Pos d) R :=
    mem_closedBall_zero_iff.mpr ((norm_snd_le _).trans (mem_closedBall_zero_iff.mp
      (tsupport_subset_ball hR hv)))
  have hρ (y : Pos d) : |spatialDensity f y| ≤ a * V :=
    abs_spatialDensity_le hB (S := fun _ => closedBall 0 R) (fun _ => measurableSet_closedBall)
      (fun _ => measure_closedBall_lt_top.ne) (fun y v hv => hsupp y v (subset_tsupport _ hv)) y
  have hD (y : Pos d) : ‖fderiv ℝ (spatialDensity f) y‖ ≤ G * V :=
    norm_fderiv_spatialDensity_le hf hR hG hB (S := fun _ => closedBall 0 R)
      (fun _ => measurableSet_closedBall) (fun _ => measure_closedBall_lt_top.ne) hsupp y
  refine (ang_grad_bound hs0 hs ha0 hM (fieldOK_of_c1 hf hR hG hB) x
    (fun _ => a * V + a * (G * V)) (fun y => add_le_add (hρ _)
      (mul_le_mul_of_nonneg_left (hD _) ha0.le)) (hi.mul_const _)).trans ?_
  rw [integral_mul_const,he]
  refine le_trans (le_of_eq ?_) (le_of_lt hsmall)
  change _ = J * a ^ ((d : ℝ) - (s+1))
  rw [show (d : ℝ) - (s+1) = (d : ℝ) - (s+2) + 1 by ring, Real.rpow_add_one ha0.ne']
  unfold J
  ring


end KineticRiesz.Impl.LaneE.C4
