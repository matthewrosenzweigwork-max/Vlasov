module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICUniform
public import KineticRiesz.Impl.LaneI.X7g1GP
public import KineticRiesz.Frozen.LaneH.EqLifeRange

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open KineticRiesz
open scoped ContDiff

/-- The final smooth-continuation composition. This private typed fixture uses the exact IC.9
inequality as an explicit input until its physical proof is available. -/
theorem X7g0_lifespan_top_of_closing (hclose : ICClosing) :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 < s → KineticRiesz.LaneH.EqLifeRange d s →
      ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → HasCompactSupport f₀ →
      smoothLifespanFwd s 1 f₀ = ⊤ := by
  intro d s hd hs hr f₀ hf hsm hcs
  obtain ⟨hsd, hsmx⟩ := le_min_iff.mp hr.2
  by_cases hgp : s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2)
  · exact KineticRiesz.Impl.LaneI.X7g1GP.X7g1_globalP_GP d s hd hs hgp hsd f₀ hf hsm hcs
  have hs2 : s ≤ 2 := (le_max_iff.mp hsmx).resolve_right hgp
  have hd4 : 4 ≤ d := by
    by_contra h
    have hd3 : d = 3 := by omega
    subst d
    norm_num at hsd hgp
    linarith
  exact KineticRiesz.Impl.LaneD.X7g.smoothLifespanFwd_eq_top_of_velBound hs hsd hf hsm hcs
    (ic10_of_ic10u (ic10u_of_closing hclose) d s hd4 hs hs2 f₀ hf hsm hcs)

end KineticRiesz.Impl.LaneF.ContinuumUltra
