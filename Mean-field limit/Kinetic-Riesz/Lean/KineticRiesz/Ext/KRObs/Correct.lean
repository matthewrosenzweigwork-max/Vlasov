module
public import KineticRiesz.Ext.KRObs.Stable
public import KineticRiesz.Ext.KRObs.Rescale
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

open KineticRiesz.Impl.LaneG.Round

@[fun_prop] theorem meas_mix {E : Type*} [MeasurableSpace E] (I : Finset (Fin d))
    {x y : E → Pos d} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun e => mix I (x e) (y e)) := by
  unfold mix
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  by_cases hi : i ∈ I
  · simp only [hi,↓reduceIte]
    exact (EuclideanSpace.proj i).continuous.measurable.comp hy
  simp only [hi,↓reduceIte]
  exact (EuclideanSpace.proj i).continuous.measurable.comp hx

@[fun_prop] theorem meas_tau : Measurable (tau (d := d)) := by
  unfold tau
  apply Measurable.div
  all_goals apply Measurable.sub <;> apply measurable_lastCoord'.comp <;> fun_prop

@[fun_prop] theorem meas_recover (V : Bool) (I : Finset (Fin d)) : Measurable (recover V I) := by
  unfold recover half diff
  cases V <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

def err (h : ℝ) (p : Active d) (z : Duo d) : Duo d :=
  scaleZ h⁻¹ z - broken 1 (scaleA h⁻¹ p)

def corrected (V : Bool) (I : Finset (Fin d)) (h : ℝ) (z : Duo d) : Active d :=
  scaleA h (recover V I (scaleZ h⁻¹ z))

@[fun_prop] theorem meas_corrected (V : Bool) (I : Finset (Fin d)) (h : ℝ) :
    Measurable (corrected V I h) := (meas_A _).comp ((meas_recover V I).comp (meas_Z _))

theorem correction (V : Bool) (I : Finset (Fin d)) {h : ℝ} (hh : 0 < h)
    (p : Active d) (z : Duo d) :
    scaleA h⁻¹ (corrected V I h z) = scaleA h⁻¹ p + delta V I (p.2, err h p z) := by
  have := recover_delta V I (scaleA h⁻¹ p) (err h p z)
  have h1 : scaleA h⁻¹ (scaleA h (recover V I (scaleZ h⁻¹ z))) =
      recover V I (scaleZ h⁻¹ z) := by simp [scaleA,inv_smul_smul₀ hh.ne']
  rw [corrected,h1]
  refine Eq.trans ?_ this
  rw [err,add_sub_cancel]

end KRObs
