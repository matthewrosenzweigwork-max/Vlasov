module

public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.LaneG.FailureKernel
public import KineticRiesz.Frozen.Shared.particlePathC
public import KineticRiesz.Frozen.Shared.odeField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# th:class TC-24 ingredient (author A): measurability of the path map

The conjunct `∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))` of `th_class`. The path map
`Z ↦ particlePathC (odeField s 1) T Z` is Borel measurable into `C([0,T], Config d N)` for `s ≥ 0` and every `T` and
every `N`, so it is a.e.-measurable for every measure. Proof: Mathlib's `ContinuousMap.measurable_iff_eval` and E's
staged per-time measurability `Criterion.measurable_particlePath`. Here `odeField s 1 = pairField (1/N) (rieszForce s)`,
and `rieszForce` has `KernelBounds` (`Failure.kernelBounds_rieszForce`) and is `C^∞` off `0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set

namespace KineticRiesz.Impl.LaneA.ThClassPathMeas

open KineticRiesz

theorem measurable_particlePathC_ode {d N : ℕ} {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    Measurable (particlePathC (odeField (d := d) (N := N) s 1) T) := by
  obtain ⟨CK, -, hKb⟩ := Impl.LaneG.Failure.kernelBounds_rieszForce (d := d) hs
  have hK2 : ContDiffOn ℝ 2 (rieszForce (d := d) s) {0}ᶜ := Impl.LaneG.Failure.contDiffOn_rieszForce s
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hT : 0 ≤ T := t.2.1.trans t.2.2
  exact (Impl.LaneE.Criterion.measurable_particlePath (N := N) ((1 : ℝ) / N) hK2 hKb hs hT).2 t

theorem aemeasurable_particlePathC_ode {d N : ℕ} {s : ℝ} (hs : 0 ≤ s) (T : ℝ) (μ : Measure (Config d N)) :
    AEMeasurable (particlePathC (odeField (d := d) (N := N) s 1) T) μ :=
  (measurable_particlePathC_ode hs T).aemeasurable

end KineticRiesz.Impl.LaneA.ThClassPathMeas
