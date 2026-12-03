import Mathlib
import TerminalFieldCoulomb.Frozen.PathSpace
import TerminalFieldCoulomb.Frozen.PhasePoint

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The phase path of particle `i` on `[0,T]`, as an element of `𝒞`. -/
def particlePath (T : ℝ) {Ω : Type*} {N : ℕ} (X V : ℝ≥0 → Ω → Fin N → Space)
    (h : ∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i)) (ω : Ω) (i : Fin N) :
    PathSpace T :=
  ⟨fun s => phase (X (s : ℝ).toNNReal ω i) (V (s : ℝ).toNNReal ω i), by
    have hx := (h ω i).1; have hv := (h ω i).2
    unfold phase
    fun_prop⟩

end TerminalFieldCoulomb
