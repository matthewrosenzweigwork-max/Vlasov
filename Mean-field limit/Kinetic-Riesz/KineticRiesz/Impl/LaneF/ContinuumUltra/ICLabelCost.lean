module
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICLabelInterior
public import KineticRiesz.Ext.ICLocal.IC5

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory KineticRiesz.Impl.LaneI
open X7gIC5
open scoped ENNReal

variable {d : ℕ}

/-- The bound for the time-dilated stress of a single initial velocity cell. -/
theorem labelCost_le {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hn : ∀ z, 0 ≤ f₀ z) (hc : HasCompactSupport f₀)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
    {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d) {a R : ℝ} (ha : 1 ≤ a)
    (hR : 0 ≤ R) (hh : ∀ z ∈ H, a ≤ accel s f Φ b z ∧ ‖z.2 - ν‖ ≤ R)
    (hJ : IntegrableOn (fun z => f₀ z * accel s f Φ b z) H) :
    KineticRiesz.Pro.IC.Applications.labelCost a s f (labelDensity H f₀ Yi ν) ν b ≤
      (2 * (1 + (d : ℝ) * (R + 1)) + d) * ∫ z in H, f₀ z * accel s f Φ b z := by
  let J := ∫ z in H, f₀ z * accel s f Φ b z
  let D : ℝ := d
  let C := 1 + D * (R + 1)
  have hrange : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0,by linarith⟩
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hCc : Continuous f₀ := by
    have h := (LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl,hb.le⟩) hf.smooth).continuous
    rwa [hf.initial] at h
  have hEndpoint (t : ℝ) (ht : t ∈ Icc 0 b) :
      (∫ w, labelDensity H f₀ Yi ν t w * (a + D * ‖w.2‖)) ≤ C * J := by
    rw [X7gIC5Push.label_integral hrange hb hf hΦ hYi H ν ht
      (fun w => a + D * ‖w.2‖)]
    obtain ⟨R₀,hR₀⟩ := hc.isCompact.isBounded.exists_norm_le
    obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hCc
    have hA : Integrable (fun z => H.indicator f₀ z * (a + D * ‖(Φ t z).2 - ν‖)) :=
      X7gIC5Meas.integrable_mul_cont ((hCc.measurable).indicator hH)
        (R := R₀) (C := max 0 M)
        (fun z hz => by
          have hmem : z ∈ H := by
            by_contra h
            exact hz (indicator_of_notMem h _)
          rw [indicator_of_mem hmem] at hz
          exact hR₀ z (subset_tsupport _ hz))
        (fun z => by
          by_cases hmem : z ∈ H
          · rw [indicator_of_mem hmem]
            exact (hM z).trans (le_max_right _ _)
          · rw [indicator_of_notMem hmem,abs_zero]
            exact le_max_left _ _)
        (continuous_const.add (continuous_const.mul
          ((continuous_snd.comp (X7gIC5Push.continuous_flow hrange hb hf hΦ ht)).sub
            continuous_const).norm))
    change (∫ z, H.indicator f₀ z * (a + D * ‖(Φ t z).2 - ν‖)) ≤ C * J
    have hJ' := hJ.integrable_indicator hH
    unfold J
    rw [← integral_indicator hH, ← integral_const_mul]
    apply integral_mono_ae hA (hJ'.const_mul C)
    filter_upwards with z
    by_cases hz : z ∈ H
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      obtain ⟨haz,hRz⟩ := hh z hz
      have hv := (norm_sub_le_norm_sub_add_norm_sub _ z.2 _).trans
        (add_le_add (velocity_le_accel hs0 hsd hb hf hΦ ht z) hRz)
      have h1 : 1 ≤ accel s f Φ b z := ha.trans haz
      have hm := mul_le_mul_of_nonneg_left hv hD
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hD hR)
      have h3 : a + D * ‖(Φ t z).2 - ν‖ ≤ C * accel s f Φ b z := by
        unfold C
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (hn z)]
    · simp [hz]
  have hEnd := hEndpoint b ⟨hb.le,le_rfl⟩
  have hStart := hEndpoint 0 ⟨le_rfl,hb.le⟩
  unfold KineticRiesz.Pro.IC.Applications.labelCost
  rw [labelInterior_eq hs0 hsd hn hc hb hf hΦ hYi hH ν]
  change _ + _ + D * J ≤ _
  calc
    _ ≤ C * J + C * J + D * J := add_le_add_left (add_le_add hEnd hStart) _
    _ = _ := by simp only [C,D]; ring

end KineticRiesz.Impl.LaneF.ContinuumUltra
