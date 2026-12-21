module

public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Impl.LaneI.X7gIC2Basic
public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# X7g IC.5, definitions only (statement carriers of the label-restricted Galilean estimate)

Source: `Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex` l.8997-9030.  Definitions only; no theorem.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5

open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
open scoped ENNReal

/-- The Galilean shift: the point `(y, u)` of the frame `(X_t - t ν, V_t - ν)` at time `t` is the point `(y + t ν, u + ν)`. -/
noncomputable def galShift {d : ℕ} (ν : Pos d) (t : ℝ) (w : Phase d) : Phase d :=
  (w.1 + t • ν, w.2 + ν)

/-- The phase density `h_t` in the Galilean frame of `ν` obtained by transporting `1_H F₀` by the flow `Φ`, whose inverse is `Yi`:
`h_t(w) = (1_H F₀)(Φ_t^{-1}(w + (tν, ν)))`. -/
noncomputable def labelDensity {d : ℕ} (H : Set (Phase d)) (f₀ : Phase d → ℝ)
    (Yi : ℝ → Phase d → Phase d) (ν : Pos d) (t : ℝ) (w : Phase d) : ℝ :=
  H.indicator f₀ (Yi t (galShift ν t w))

/-- The matrix field `A_h` on the open slab `0 < t < T` (zero outside), `A_h = ∫ (1,u)^{⊗2} h_t(x,u) du`. -/
noncomputable def labelField {d : ℕ} (H : Set (Phase d)) (f₀ : Phase d → ℝ)
    (Yi : ℝ → Phase d → Phase d) (ν : Pos d) (T : ℝ) :
    ℝ × Pos d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun p => if p.1 ∈ Set.Ioo 0 T then
    phaseMat (fun u => labelDensity H f₀ Yi ν p.1 (p.2, u)) else 0

/-- `a(z) = ∫_0^b |E_t(X_t(z))| dt`. -/
noncomputable def accel {d : ℕ} (s : ℝ) (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (b : ℝ)
    (z : Phase d) : ℝ :=
  ∫ t in (0 : ℝ)..b, ‖rieszFieldSmooth s (f t) (Φ t z).1‖

/-- `G_λ = {a ≥ λ}`. -/
def tailSet {d : ℕ} (a : Phase d → ℝ) (lam : ℝ) : Set (Phase d) :=
  {z | lam ≤ a z}

end KineticRiesz.Impl.LaneI.X7gIC5
