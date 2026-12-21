module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyJointExact

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem klDiv_tensor_two (P Q : Measure X) (R S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    klDiv (P.prod R) (Q.prod S) = klDiv P Q + klDiv R S := by
  have ha := klDiv_compProd_eq_add P Q (Kernel.const X R) (Kernel.const X S)
  simp only [Measure.compProd_const] at ha
  rw [ha]
  congr 1
  rw [← klDiv_map_swap (P.prod R) (P.prod S),Measure.prod_swap,Measure.prod_swap]
  simpa only [Measure.compProd_const] using klDiv_compProd_left R S (Kernel.const Y P)

theorem klDiv_tensor_fin (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ k : ℕ, klDiv (Measure.pi (fun _ : Fin k => P)) (Measure.pi (fun _ : Fin k => Q)) =
        (k:ℝ≥0∞) * klDiv P Q
  | 0 => by
    rw [Nat.cast_zero,zero_mul,show Measure.pi (fun _ : Fin 0 => P) =
      Measure.pi (fun _ : Fin 0 => Q) from congrArg Measure.pi (Subsingleton.elim _ _)]
    exact klDiv_self _
  | k+1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) 0
    rw [← klDiv_map_measEquiv e,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) 0).map_eq,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => Q) 0).map_eq,
      klDiv_tensor_two,klDiv_tensor_fin P Q k,Nat.cast_succ,add_mul,one_mul,add_comm]

end KineticRiesz.Impl.LaneH.SlowUltra
