import Mathlib
import TerminalFieldCoulomb.Frozen.PhasePos
import TerminalFieldCoulomb.Frozen.PhaseVel
import TerminalFieldCoulomb.Frozen.CoulombField

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `Φ z` is the Vlasov characteristic from `z` on `[0,T]` in the field `K*ρ_f`:
`Ẋ = V`, `V̇ = (K*ρ_t)(X)`, in integral form. -/
def IsCharacteristicFlow (T : ℝ) (f : ℝ → Phase → ℝ) (Φ : Phase → ℝ → Phase) : Prop :=
  ∀ z, ContinuousOn (Φ z) (Icc 0 T) ∧ ∀ s ∈ Icc (0 : ℝ) T,
    (Φ z s).pos = z.pos + ∫ r in (0 : ℝ)..s, (Φ z r).vel ∧
    (Φ z s).vel = z.vel + ∫ r in (0 : ℝ)..s, coulombField f r (Φ z r).pos

end TerminalFieldCoulomb
