module

public import KineticRiesz.Impl.LaneE.X5dDensP
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICVelocity
public import KineticRiesz.Impl.LaneI.X7gIC5Int

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric KineticRiesz
open KineticRiesz.Impl.LaneI.X7gIC5
open scoped ENNReal

/-- Density bound from the actual velocity envelope on the retained labels only.
The inverse can be replaced by the identity outside the selected labels for this inequality,
so the existing all-point velocity envelope is used without requiring all labels to be slow. -/
theorem lintegral_slice_le_on_labels {d : ℕ} {f₀ : Phase d → ℝ}
    (h0 : ∀ z, 0 ≤ f₀ z) {P : ℝ} (hP0 : 0 ≤ P) {A : Set (Phase d)}
    {Ψ : Phase d → Phase d} (hP : ∀ y, Ψ y ∈ A → ‖(Ψ y).2 - y.2‖ ≤ P)
    (x : Pos d) :
    ∫⁻ v, ENNReal.ofReal (A.indicator f₀ (Ψ (x, v))) ≤
      KineticRiesz.Impl.LaneE.X5d.densPConstE f₀ 1 P := by
  classical
  let Ψ' := fun y => if Ψ y ∈ A then Ψ y else y
  have hin : ∀ y, ‖(Ψ' y).2 - y.2‖ ≤ P := by
    intro y
    by_cases hy : Ψ y ∈ A
    · exact by simpa only [Ψ', ite_eq_left hy] using hP y hy
    · simp only [Ψ', ite_eq_right hy, sub_self, norm_zero]
      exact hP0
  have hfg : ∀ z, A.indicator f₀ z ≤ 1 * f₀ z := fun z => by
    rw [one_mul]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      exact h0 z
  refine (lintegral_mono fun v => ?_).trans
    (KineticRiesz.Impl.LaneE.X5d.lintegral_slice_le zero_le_one hfg hin x)
  by_cases hv : Ψ (x, v) ∈ A
  · rw [show Ψ' (x, v) = Ψ (x, v) by simp [Ψ', hv]]
  · rw [indicator_of_notMem hv, ENNReal.ofReal_zero]
    exact zero_le

/-- The low-acceleration complement after transport has the slab density bound at the
chosen cutoff, not at the maximum velocity of the full ensemble. -/
theorem low_acceleration_slice {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (h0 : ∀ z, 0 ≤ f₀ z) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) {Yi : Phase d → Phase d}
    (hYi : ∀ w, Φ t (Yi w) = w) {L : ℝ} (hL : 0 ≤ L) (x : Pos d) :
    ∫⁻ v, ENNReal.ofReal ((tailSet (accel s f Φ b) L)ᶜ.indicator f₀ (Yi (x, v))) ≤
      KineticRiesz.Impl.LaneE.X5d.densPConstE f₀ 1 L := by
  refine lintegral_slice_le_on_labels h0 hL (Ψ := Yi) ?_ x
  intro y hy
  have h := velocity_le_accel hs0 hsd hb hf hΦ ht (Yi y)
  rw [hYi y, norm_sub_rev] at h
  exact h.trans (le_of_lt (lt_of_not_ge hy))

/-- The exact Chebyshev step on the retained-label set. -/
theorem tailMass_mul_le_cost {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℝ} (ha : Measurable a) {g : α → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ENNReal.ofReal lam * (∫⁻ z in {z | lam ≤ a z}, ENNReal.ofReal (g z) ∂μ) ≤
      ∫⁻ z in {z | lam ≤ a z}, ENNReal.ofReal (a z * g z) ∂μ := by
  rw [← lintegral_const_mul _ hg.ennreal_ofReal]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const ha)] with z hz
  rw [← ENNReal.ofReal_mul hlam]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hz (hg0 z))

end KineticRiesz.Impl.LaneF.ContinuumUltra
