module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# LE-10c (lane J, helper H1 for lem:est, author lane A): log of a C² density is differentiable in the velocity

Statement: Workers/J/notes/LE10c_STATEMENT.lean.txt (sha256 c01e1677...). Generic in the density ρ;
the consumer instantiates ρ = compDens f₀ Ψ l t' and takes ContDiff ℝ 2 from IsCompFlow.regular.
No hypothesis beyond the statement's own binders is used.
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneJ.LemEst.TenC

theorem lemEst_10c {d : ℕ} (ρ : KineticRiesz.Phase d → ℝ) (hρ : ContDiff ℝ 2 ρ)
    (z : KineticRiesz.Phase d) (hz : 0 < ρ z) :
    DifferentiableAt ℝ (fun v : KineticRiesz.Pos d => Real.log (ρ (z.1, v))) z.2 := by
  have hd : DifferentiableAt ℝ ρ z := (hρ.differentiable (by norm_num)) z
  have hg : DifferentiableAt ℝ (fun v : KineticRiesz.Pos d => ((z.1, v) : KineticRiesz.Phase d)) z.2 :=
    (differentiableAt_const z.1).prodMk differentiableAt_id
  have hc : DifferentiableAt ℝ (fun v : KineticRiesz.Pos d => ρ (z.1, v)) z.2 := hd.comp z.2 hg
  exact hc.log hz.ne'

end KineticRiesz.Impl.LaneJ.LemEst.TenC
