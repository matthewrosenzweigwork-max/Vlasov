module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC8Context
public import KineticRiesz.Impl.LaneI.X7gHBofHS
public import KineticRiesz.Impl.LaneK.X7gGP5a

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric KineticRiesz
open KineticRiesz.Impl.LaneI X7gIC5 KineticRiesz.Impl.LaneD.X7g
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def pairMin {d : ℕ} (s : ℝ) (b : ℝ) (f : ℝ → Phase d → ℝ)
    (Φ : ℝ → Phase d → Phase d) (z₀ : Phase d) (t : ℝ) (z : Phase d) : ℝ :=
  min (accel s f Φ b z) ‖(Φ t z).2 - (Φ t z₀).2‖

@[expose] def IC9DensConstant (d : ℕ) (S : ℝ) : ℝ≥0∞ :=
  (IC8DensConstant d S + ENNReal.ofReal S * volume (ball (0 : Pos d) 1)) * ENNReal.ofReal ((2 : ℝ) ^ d)

theorem IC9DensConstant_finite (d : ℕ) (S : ℝ) : IC9DensConstant d S ≠ ⊤ := by
  unfold IC9DensConstant IC8DensConstant
  exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩)
    ENNReal.ofReal_ne_top

/-- Small absolute velocity increment or small relative velocity: the union is bounded by
the restricted slab envelope plus one velocity ball. The estimate is for original labels. -/
theorem ic9_screened_density {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) {S : ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (ctx : IC8Context s f₀ b f Φ Yi)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) (z₀ : Phase d) {W : ℝ} (hW : 1 ≤ W)
    {G : Set (Phase d)} (_hG : MeasurableSet G) (hGW : ∀ z ∈ G, pairMin s b f Φ z₀ t z < 2 * W)
    {ψ : Pos d → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ z in G, ENNReal.ofReal (f₀ z) * ψ (Φ t z).1 ≤
      IC9DensConstant d S * ENNReal.ofReal (W ^ d) * ∫⁻ x, ψ x := by
  let P := 2 * W
  let A := (tailSet (accel s f Φ b) P)ᶜ
  let V := closedBall (Φ t z₀).2 P
  let B := {z : Phase d | (Φ t z).2 ∈ V}
  have hP : 1 ≤ P := by linarith
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have ham := measurable_accel hs0 hsd hb hf hΦ
  have hA : MeasurableSet A := (measurableSet_le measurable_const ham).compl
  have hB : MeasurableSet B := (measurable_snd.comp
    (X7gIC5Push.continuous_flow hr hb hf hΦ ht).measurable) measurableSet_closedBall
  have hLow : ∫⁻ z in A, ENNReal.ofReal (f₀ z) * ψ (Φ t z).1 ≤
        IC8DensConstant d S * ENNReal.ofReal (P ^ d) * ∫⁻ x, ψ x := by
    rw [← ctx.test ht hA hψ]
    calc
      _ ≤ ∫⁻ x, (IC8DensConstant d S * ENNReal.ofReal (P ^ d)) * ψ x := by
          refine lintegral_mono fun x => mul_le_mul_left ?_ _
          exact (low_acceleration_slice hs0 hsd hp.1 hb hf hΦ ht (ctx.inv t ht).2
            (zero_le_one.trans hP) x).trans (densPConstE_le_pow hP hS)
      _ = _ := lintegral_const_mul _ hψ
  have hRel : ∫⁻ z in B, ENNReal.ofReal (f₀ z) * ψ (Φ t z).1 ≤
        ENNReal.ofReal S * volume (ball (0 : Pos d) 1) * ENNReal.ofReal (P ^ d) * ∫⁻ x, ψ x := by
    rw [← lintegral_indicator hB]
    have he : (fun z => B.indicator (fun y => ENNReal.ofReal (f₀ y) * ψ (Φ t y).1) z) =
        fun z => B.indicator (fun y => ENNReal.ofReal (f₀ y)) z * ψ (Φ t z).1 := by
      funext z
      by_cases hz : z ∈ B <;> simp [hz]
    rw [he]
    refine (lintegral_label_le hr hb hf hΦ ht (X7gHBofHS.hB_of_hS hp hS)
      (V := V) measurableSet_closedBall (fun z hz _ => hz) ψ hψ).trans_eq ?_
    change _ * volume (closedBall (Φ t z₀).2 P) * _ = _
    rw [Measure.addHaar_closedBall volume _ (zero_le_one.trans hP), finrank_euclideanSpace_fin]
    ac_rfl
  have hUnion : G ⊆ A ∪ B := by
    intro z hz
    rcases min_lt_iff.mp (hGW z hz) with ha | hv
    · exact Or.inl (not_le.mpr ha)
    · exact Or.inr (by
        change (Φ t z).2 ∈ closedBall (Φ t z₀).2 P
        rw [mem_closedBall, dist_eq_norm]
        exact hv.le)
  calc
    _ ≤ ∫⁻ z in A ∪ B, ENNReal.ofReal (f₀ z) * ψ (Φ t z).1 := lintegral_mono_set hUnion
    _ ≤ (∫⁻ z in A, ENNReal.ofReal (f₀ z) * ψ (Φ t z).1) +
        (∫⁻ z in B, ENNReal.ofReal (f₀ z) * ψ (Φ t z).1) := lintegral_union_le _ _ _
    _ ≤ _ := (add_le_add hLow hRel).trans_eq (by
      unfold IC9DensConstant P
      rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
      ring)

theorem inversecube_kernel_eq_rieszTwo (x : Pos d) :
    ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) = ‖rieszForce 2 x‖ₑ := by
  by_cases hx : x = 0
  · subst x
    simp [rieszForce, Real.zero_rpow (by norm_num : (-3 : ℝ) ≠ 0)]
  · rw [← ofReal_norm, norm_rieszForce_eq hx]
    norm_num

/-- Spatial integral of the screened inverse-cube kernel inside the target ball. -/
theorem ic9_screened_near {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) {S : ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (ctx : IC8Context s f₀ b f Φ Yi)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) (z₀ : Phase d) {W : ℝ} (hW : 1 ≤ W)
    {G : Set (Phase d)} (hG : MeasurableSet G) (hGW : ∀ z ∈ G, pairMin s b f Φ z₀ t z < 2 * W)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in G, ENNReal.ofReal (f₀ z) * ENNReal.ofReal
        (if ‖(Φ t z).1 - (Φ t z₀).1‖ < R then ‖(Φ t z).1 - (Φ t z₀).1‖ ^ (-3 : ℝ) else 0) ≤
      IC9DensConstant d S * ENNReal.ofReal (W ^ d) *
        (ENNReal.ofReal (R ^ ((d : ℝ) - 3)) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce 2 y‖ₑ) := by
  set x₀ := (Φ t z₀).1
  let ψ := (ball x₀ R).indicator (fun y => ENNReal.ofReal (‖y - x₀‖ ^ (-3 : ℝ)))
  have hψ : Measurable ψ :=
    (((measurable_id.sub measurable_const).norm.pow_const _).ennreal_ofReal).indicator measurableSet_ball
  have hψval (y : Pos d) : ψ y =
        ENNReal.ofReal (if ‖y - x₀‖ < R then ‖y - x₀‖ ^ (-3 : ℝ) else 0) := by
    change (ball x₀ R).indicator (fun y => ENNReal.ofReal (‖y - x₀‖ ^ (-3 : ℝ))) y = _
    by_cases hy : ‖y - x₀‖ < R
    · rw [ indicator_of_mem (show y ∈ ball x₀ R by rwa [mem_ball, dist_eq_norm]), ite_eq_left hy]
    · rw [indicator_of_notMem (show y ∉ ball x₀ R by rwa [mem_ball, dist_eq_norm]),
        ite_eq_right hy, ENNReal.ofReal_zero]
  have hI : (∫⁻ y, ψ y) =
      ENNReal.ofReal (R ^ ((d : ℝ) - 3)) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce 2 y‖ₑ := by
    change (∫⁻ y, (ball x₀ R).indicator (fun y => ENNReal.ofReal (‖y - x₀‖ ^ (-3 : ℝ))) y) = _
    rw [lintegral_indicator measurableSet_ball,
      show (d : ℝ) - 3 = (d : ℝ) - 1 - 2 by ring,
      ← lintegral_ball_rieszForce (s := (2 : ℝ)) hR]
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_right_eq_self _ x₀]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball (0 : Pos d) R
    · have hy' : y + x₀ ∈ ball x₀ R := by
        simpa only [mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right] using hy
      rw [indicator_of_mem hy, indicator_of_mem hy', add_sub_cancel_right, inversecube_kernel_eq_rieszTwo]
    · have hy' : y + x₀ ∉ ball x₀ R := by
        simpa only [mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right] using hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  have h := ic9_screened_density hs0 hsd hp hS hb hf hΦ ctx ht z₀ hW hG hGW hψ
  rw [hI] at h
  simpa only [hψval] using h

end KineticRiesz.Impl.LaneF.ContinuumUltra
