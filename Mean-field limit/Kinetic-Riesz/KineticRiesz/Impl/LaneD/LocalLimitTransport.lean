module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# lem:local, node L5 (ε → 0), part F: the transport equation along a flow (lane F)

Source: proof of lem:local, l.9612-9618 (the regularized solution is transported by its
characteristic flow, `f^ε_t = f₀ ∘ X_t^{-1}`, and solves the regularized Vlasov equation).

`hasDerivAt_of_transport`. Let `Y` solve `Y t z = z + ∫_0^t H r (Y r z) dr`, with `Y`, `H` and
the inverse `Yi` jointly continuous. If `u t (Y t z) = g z`, then
`∂_t u t y = -D(u t) y · H t y` at every `t` where `u t` is differentiable at `y`.

Proof: `u t y = u t₀ (Y t₀ (Yi t y))`, and the chain rule applies.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology Metric MeasureTheory

variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace B] in
theorem flow_sub_eq_integral {Y H : ℝ → B → B}
    (hY : ∀ t z, Y t z = z + ∫ r in (0 : ℝ)..t, H r (Y r z))
    (hYc : Continuous (fun p : ℝ × B => Y p.1 p.2)) (hH : Continuous (fun p : ℝ × B => H p.1 p.2))
    (t t₀ : ℝ) (z : B) : Y t z - Y t₀ z = ∫ r in t₀..t, H r (Y r z) := by
  have hc : Continuous (fun r => H r (Y r z)) :=
    hH.comp (continuous_id.prodMk (hYc.comp (continuous_id.prodMk continuous_const)))
  rw [hY t z, hY t₀ z, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]

/-- The transported function solves the transport equation. -/
theorem hasDerivAt_of_transport {Y Yi H : ℝ → B → B} {u : ℝ → B → F} {g : B → F}
    (hY : ∀ t z, Y t z = z + ∫ r in (0 : ℝ)..t, H r (Y r z))
    (hYc : Continuous (fun p : ℝ × B => Y p.1 p.2)) (hH : Continuous (fun p : ℝ × B => H p.1 p.2))
    (hYi : Continuous (fun p : ℝ × B => Yi p.1 p.2)) (hinv : ∀ t y, Y t (Yi t y) = y)
    (hu : ∀ t z, u t (Y t z) = g z) {t₀ : ℝ} {y : B} (hd : DifferentiableAt ℝ (u t₀) y) :
    HasDerivAt (fun t => u t y) (-(fderiv ℝ (u t₀) y (H t₀ y))) t₀ := by
  set W : ℝ → B := fun t => Y t₀ (Yi t y) with hWdef
  have hfun : (fun t => u t y) = fun t => u t₀ (W t) := by
    funext t
    simp only [hWdef]
    rw [hu t₀ (Yi t y), ← hu t (Yi t y), hinv t y]
  have hW0 : W t₀ = y := hinv t₀ y
  -- the map `(r, t) ↦ H r (Y r (Yi t y))`
  have hGc : Continuous (fun q : ℝ × ℝ => H q.1 (Y q.1 (Yi q.2 y))) :=
    hH.comp (continuous_fst.prodMk (hYc.comp (continuous_fst.prodMk
      (hYi.comp (continuous_snd.prodMk continuous_const)))))
  have hG0 : H t₀ (Y t₀ (Yi t₀ y)) = H t₀ y := by rw [hinv t₀ y]
  have hWd : HasDerivAt W (-H t₀ y) t₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (hGc.continuousAt (x := (t₀, t₀))) ε hε
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    rw [mem_ball] at ht
    set z := Yi t y
    have hcz : Continuous (fun r => H r (Y r z)) :=
      hH.comp (continuous_id.prodMk (hYc.comp (continuous_id.prodMk continuous_const)))
    have e : W t - W t₀ - (t - t₀) • (-H t₀ y) =
        -(∫ r in t₀..t, (H r (Y r z) - H t₀ y)) := by
      rw [intervalIntegral.integral_sub (hcz.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, ← flow_sub_eq_integral hY hYc hH t t₀ z, hinv t y, hW0]
      simp only [hWdef]
      rw [smul_neg]
      abel
    rw [e, norm_neg, Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_).trans
      (by rw [abs_sub_comm])
    have hr' : |r - t₀| < δ := by
      rcases le_total t₀ t with h | h
      · rw [uIoc_of_le h] at hr
        rw [abs_lt]
        rw [Real.dist_eq, abs_lt] at ht
        constructor <;> linarith [hr.1, hr.2]
      · rw [uIoc_of_ge h] at hr
        rw [abs_lt]
        rw [Real.dist_eq, abs_lt] at ht
        constructor <;> linarith [hr.1, hr.2]
    have hd' : dist (r, t) (t₀, t₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hr', ht⟩
    have := hc hd'
    rw [hG0, dist_eq_norm] at this
    exact this.le
  have hd' : HasFDerivAt (u t₀) (fderiv ℝ (u t₀) y) (W t₀) := by rw [hW0]; exact hd.hasFDerivAt
  rw [hfun]
  have := hd'.comp_hasDerivAt t₀ hWd
  simpa only [Function.comp_def, map_neg] using this

end KineticRiesz.Impl.LaneD.LocalLimit
