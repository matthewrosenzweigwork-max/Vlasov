module

public import KineticRiesz.Impl.LaneD.X7gCont
public import KineticRiesz.Impl.LaneI.X7gGP6
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd

/-!
# X7g.1 closed from the verified GP.6: the GP case of the smooth global existence

Span of record (QB-approved): l.364-367 (eq:life), l.8725-8734, l.8869-8872, l.9226-9238 (the boundary `s ≤ d - 2`, "At and below Coulomb"), l.9396-9415.

Statement: `Workers/I/shared/X7g1_stmt_v1.lean.txt` (the statement of record).
Composition of the staged conditional theorem `LaneD.X7g.smoothLifespanFwd_eq_top_of_velBound` (X7g.1, `hP` the output shape of eq:globalP) with the
accepted GP.6 `X7gGP6.X7gGP6_globalP`, which supplies `hP` verbatim.  No IC module, no IC.1.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7g1GP

/-- **X7g.1 (GP case).** For `3 ≤ d`, `0 < s ≤ min (d-2) (3(d-1)/(d+2))` the smooth `κ = 1` lifespan of a `C_c^∞` probability density is infinite. -/
theorem X7g1_globalP_GP :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 < s → s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) →
    s ≤ (d : ℝ) - 2 →
    ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      HasCompactSupport f₀ → smoothLifespanFwd s 1 f₀ = ⊤ := by
  intro d s hd hs0 hsr hsd f₀ hf₀ hsm hcs
  exact KineticRiesz.Impl.LaneD.X7g.smoothLifespanFwd_eq_top_of_velBound hs0 hsd hf₀ hsm hcs
    (fun T => KineticRiesz.Impl.LaneI.X7gGP6.X7gGP6_globalP d s hd hs0 hsr f₀ hf₀ hsm hcs T)

end KineticRiesz.Impl.LaneI.X7g1GP
