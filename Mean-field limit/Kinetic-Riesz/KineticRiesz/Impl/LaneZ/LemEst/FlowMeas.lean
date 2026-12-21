module

public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneF.DyadicBounds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# lem:est, LE-18c: joint measurability of the comparison flow (lane Z, Sonnet 5.5)

LE-16 (`TimeAvg.lintegral_sq_timeInt_le`) needs `hX : Measurable (Function.uncurry X)`.  For the flows of `IsCompFlow` the map
`(u, z) ↦ Ψ_{i,t,t+u}(z)` (time clamped to `[t, T*]`) is continuous in `u` for each `z` (the characteristic ODE `flow_ode` gives a
`HasDerivWithinAt` on `[0, T*]`) and continuous in `z` for each `u` (`flow_continuous`), hence jointly measurable
(`measurable_uncurry_of_continuous_of_measurable`).  The grid distance to a fixed position is `2`-Lipschitz, so its composition is measurable too.
Statements by lane T (`Workers/T/notes/LE18_SPLIT.txt`, node LE-18c).
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

namespace KineticRiesz.Impl.LaneZ.LemEst

/-- The clamped time `max t (min (t+u) T*)` lies in `[0, T*]` when `t ∈ [0, T*]`. -/
theorem clampTime_mem {t Tst : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (u : ℝ) :
    max t (min (t + u) Tst) ∈ Icc (0 : ℝ) Tst :=
  ⟨ht.1.trans (le_max_left _ _), max_le ht.2 (min_le_right _ _)⟩

/-- LE-18c: the clamped comparison flow is jointly measurable in `(u, z)`. -/
theorem measurable_flow_uncurry {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) :
    Measurable (fun p : ℝ × Phase d => Ψ i t (max t (min (t + p.1) Tst)) p.2) := by
  have hcl : Continuous (fun u : ℝ => max t (min (t + u) Tst)) := by fun_prop
  have hcont : ∀ z : Phase d, Continuous (fun u : ℝ => Ψ i t (max t (min (t + u) Tst)) z) := by
    intro z
    have hon : ContinuousOn (fun u' : ℝ => Ψ i t u' z) (Icc (0 : ℝ) Tst) :=
      fun u hu => (hΨ.flow_ode i z t ht u hu).continuousWithinAt
    exact hon.comp_continuous hcl (fun u => clampTime_mem ht u)
  have hmeas : ∀ u : ℝ, Measurable (fun z : Phase d => Ψ i t (max t (min (t + u) Tst)) z) :=
    fun u => (hΨ.flow_continuous i t ht _ (clampTime_mem ht u)).measurable
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun (u : ℝ) (z : Phase d) => Ψ i t (max t (min (t + u) Tst)) z) hcont hmeas

/-- LE-18c, consequence: the grid distance of the clamped flow to a fixed position is jointly measurable in `(u, z)`. -/
theorem measurable_gridDist_flow_uncurry {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (p₀ : Pos d) :
    Measurable (fun p : ℝ × Phase d =>
      gridDist q hq (Ψ i t (max t (min (t + p.1) Tst)) p.2).1 p₀) := by
  have hc : Continuous (fun x : Pos d => gridDist q hq x p₀) := by
    have h1 : Continuous (fun y : Pos d × Pos d => gridDist q hq y.1 y.2) :=
      (lipschitzWith_gridDist q hq).continuous
    have hg : Continuous fun x : Pos d => ((x, p₀) : Pos d × Pos d) :=
      Continuous.prodMk continuous_id continuous_const
    simpa only [Function.comp_def] using h1.comp hg
  exact hc.measurable.comp (measurable_fst.comp (measurable_flow_uncurry hΨ i ht))

end KineticRiesz.Impl.LaneZ.LemEst
