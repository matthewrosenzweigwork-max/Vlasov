module
public import KineticRiesz.Impl.LaneK.X7gGP5a
public import KineticRiesz.Impl.LaneI.X7gIC9b

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneI.X7gIC5
open KineticRiesz.Impl.LaneK.X7gGP5a

variable {d : ℕ}

/-- Lagrangian cost on subintervals of the same actual smooth solution. -/
theorem velocity_cost {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (z : Phase d) :
    ‖(Φ t z).2 - (Φ a z).2‖ ≤ ∫ u in a..t, ‖rieszFieldSmooth s (f u) (Φ u z).1‖ := by
  have hIb : Icc a t ⊆ Icc (0 : ℝ) b := Icc_subset_Icc ha htb
  have hVc : ContinuousOn (fun u => (Φ u z).2) (Icc a t) := fun u hu =>
    (hasDerivWithin_velocity hΦ z (hIb hu)).continuousWithinAt.mono hIb
  have hFc : ContinuousOn (fun u => rieszFieldSmooth s (f u) (Φ u z).1) (Icc a t) :=
    (continuousOn_field_along hs0 hsd hb hf hΦ z).mono hIb
  have hder : ∀ u ∈ Ioo a t,
      HasDerivAt (fun u => (Φ u z).2) (rieszFieldSmooth s (f u) (Φ u z).1) u := by
    intro u hu
    have hmem : u ∈ Icc (0 : ℝ) b := hIb (Ioo_subset_Icc_self hu)
    exact (hasDerivWithin_velocity hΦ z hmem).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt ha hu.1) (lt_of_lt_of_le hu.2 htb))
  have hint : IntervalIntegrable (fun u => rieszFieldSmooth s (f u) (Φ u z).1) volume a t :=
    hFc.intervalIntegrable_of_Icc hat
  have hftc : ∫ u in a..t, rieszFieldSmooth s (f u) (Φ u z).1 = (Φ t z).2 - (Φ a z).2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hVc hder hint
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm hat

/-- The finite smooth acceleration majorizes all increments on the interval. -/
theorem velocity_le_accel {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) (z : Phase d) :
    ‖(Φ t z).2 - z.2‖ ≤ accel s f Φ b z := by
  have h := velocity_cost hs0 hsd hb hf hΦ le_rfl ht.1 ht.2 z
  rw [hΦ.1 z] at h
  refine h.trans ?_
  have hc := (continuousOn_field_along hs0 hsd hb hf hΦ z).norm
  have hI0 : IntervalIntegrable (fun u => ‖rieszFieldSmooth s (f u) (Φ u z).1‖) volume 0 t := (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hI1 : IntervalIntegrable (fun u => ‖rieszFieldSmooth s (f u) (Φ u z).1‖) volume t b := (hc.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
  unfold accel
  rw [← intervalIntegral.integral_add_adjacent_intervals hI0 hI1]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 fun _ _ => norm_nonneg _)

end KineticRiesz.Impl.LaneF.ContinuumUltra
