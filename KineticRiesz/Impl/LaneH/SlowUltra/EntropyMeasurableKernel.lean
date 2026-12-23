module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyJointExact

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem measurable_kl_kernel_of_ac [MeasurableSpace.CountablyGenerated X]
    (κ : Kernel Ω X) [IsMarkovKernel κ] (Q : Measure X) [IsProbabilityMeasure Q]
    (hκ : ∀ w, κ w ≪ Q) : Measurable (fun w => klDiv (κ w) Q) := by
  let η : Kernel Ω X := Kernel.const Ω Q
  let J : Ω → X → ℝ≥0∞ := fun w z => ENNReal.ofReal (klFun ((κ.rnDeriv η w z).toReal))
  have hm : Measurable (Function.uncurry J) :=
    (continuous_klFun.measurable.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  have hK (w : Ω) : klDiv (κ w) Q = ∫⁻ z, J w z ∂η w := by
    rw [klDiv_eq_lintegral_klFun_of_ac (hκ w)]
    exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure (κ:=κ) (η:=η) (a:=w)).symm.mono
      (fun _ h => congrArg (fun E => ENNReal.ofReal (klFun E.toReal)) h))
  simp_rw [hK]
  exact hm.lintegral_kernel_prod_right

/-- A Markov kernel built from a measurable family, keeping the exact probability
law (not a pointwise selected or renormalized substitute). -/
def probKernelOfFamily (P : Ω → Measure X) (hP : Measurable P)
    (_hp : ∀ w, IsProbabilityMeasure (P w)) : Kernel Ω X := ⟨P,hP⟩

theorem probKernelOfFamily_markov (P : Ω → Measure X) (hP : Measurable P)
    (hp : ∀ w, IsProbabilityMeasure (P w)) : IsMarkovKernel (probKernelOfFamily P hP hp) :=
  ⟨hp⟩

end KineticRiesz.Impl.LaneH.SlowUltra
