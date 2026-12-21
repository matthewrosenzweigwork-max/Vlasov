module

public import KineticRiesz.Impl.LaneD.CharWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# lem:local, node L4 step 3c (part 4): weights along backward characteristics (lane D)

Source: proof of lem:local, l.9632-9633 and l.9736-9740 (weight comparison along characteristics).
- `one_add_norm_rpow_prod_le`: `(1 + ‖(x, v)‖)^{-(L + D)} ≤ (1 + ‖x‖)^{-L} (1 + ‖v‖)^{-D}`.
- `flow_backward_eq`: for a flow `Y` with right inverse `Yi`, `Y r (Yi t z) = z - ∫_r^t H σ (Y σ (Yi t z))`.
- `one_add_norm_le_backward`: for a kinetic field `H σ p = (p.2, G σ p.1)` with `‖G‖ ≤ a` on `[0, t]`,
  `1 + ‖z‖ ≤ (1 + t)(1 + a t)(1 + ‖Y 0 (Yi t z)‖)` (CharWeight).
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Wt

open KineticRiesz.Impl.LaneD.CharWeight

variable {d : ℕ}

theorem one_add_norm_rpow_prod_le {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (x v : Pos d) :
    (1 + ‖((x, v) : Phase d)‖) ^ (-(L + D)) ≤ (1 + ‖x‖) ^ (-L) * (1 + ‖v‖) ^ (-D) := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hv : 0 < 1 + ‖v‖ := by positivity
  have hz : 0 < 1 + ‖((x, v) : Phase d)‖ := by positivity
  have h1 : 1 + ‖x‖ ≤ 1 + ‖((x, v) : Phase d)‖ := by
    have := norm_fst_le ((x, v) : Phase d); simp only at this; linarith
  have h2 : 1 + ‖v‖ ≤ 1 + ‖((x, v) : Phase d)‖ := by
    have := norm_snd_le ((x, v) : Phase d); simp only at this; linarith
  rw [neg_add, Real.rpow_add hz]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx h1 (by linarith))
    (Real.rpow_le_rpow_of_nonpos hv h2 (by linarith)) (by positivity) (by positivity)

theorem flow_backward_eq {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {H : ℝ → B → B} (hHc : Continuous (fun p : ℝ × B => H p.1 p.2)) {Y Yi : ℝ → B → B}
    (hYc : Continuous (fun p : ℝ × B => Y p.1 p.2))
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z))
    (hinv : ∀ t, RightInverse (Yi t) (Y t)) (t r : ℝ) (z : B) :
    Y r (Yi t z) = z - ∫ σ in r..t, H σ (Y σ (Yi t z)) := by
  set y := Yi t z
  have hc : Continuous (fun σ => H σ (Y σ y)) :=
    hHc.comp (continuous_id.prodMk (hYc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => y))))
  have hsub := intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) 0 r)
  have ht : Y t y = z := hinv t z
  have e1 := hY t y
  have e2 := hY r y
  rw [ht] at e1
  rw [e2, ← hsub]
  rw [e1]
  abel

theorem one_add_norm_le_backward {G : ℝ → Pos d → Pos d} (hGc : Continuous (fun p : ℝ × Pos d => G p.1 p.2))
    {Y Yi : ℝ → Phase d → Phase d} (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, G u (Y u z).1) : Phase d))
    (hinv : ∀ t, RightInverse (Yi t) (Y t)) {t a : ℝ} (ht : 0 ≤ t)
    (ha : ∀ σ ∈ Icc 0 t, ∀ x, ‖G σ x‖ ≤ a) (z : Phase d) :
    1 + ‖z‖ ≤ (1 + t) * (1 + a * t) * (1 + ‖Y 0 (Yi t z)‖) := by
  have hHc : Continuous (fun p : ℝ × Phase d => (((p.2).2, G p.1 (p.2).1) : Phase d)) :=
    (continuous_snd.comp continuous_snd).prodMk
      (hGc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  set Zc : ℝ → Phase d := fun σ => Y σ (Yi t z) with hZc
  have hZcc : Continuous Zc :=
    hYc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => Yi t z))
  have hwc : Continuous (fun σ => G σ (Zc σ).1) :=
    hGc.comp (continuous_id.prodMk (continuous_fst.comp hZcc))
  have hZ : ∀ r ∈ Icc 0 t, Zc r = z - ∫ σ in r..t, ((Zc σ).2, G σ (Zc σ).1) := fun r _ =>
    flow_backward_eq (H := fun u (p : Phase d) => ((p.2, G u p.1) : Phase d)) hHc hYc hY hinv t r z
  have h := one_add_norm_le hZcc hwc (fun σ hσ => ha σ hσ _) hZ (r := 0) (s := t)
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  have hzt : Zc t = z := hinv t z
  rw [hzt, sub_zero, abs_of_nonneg ht] at h
  exact h

end KineticRiesz.Impl.LaneD.L4Wt
