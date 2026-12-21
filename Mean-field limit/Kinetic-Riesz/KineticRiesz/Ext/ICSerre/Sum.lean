module
public import KineticRiesz.Ext.ICSerre.Algebra
public import KineticRiesz.Ext.ICSerre.Witness
public import KineticRiesz.Ext.ICMatrix.Trace
public import KineticRiesz.Ext.ICMatrix.Volume
public import KineticRiesz.Ext.ICProof.TestBound

/-! Summation over disjoint ellipsoids. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff Function
namespace KineticRiesz.Pro.IC
variable {n d : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

theorem ic_trace_sum {A : X → Mat} {M : ℝ} (hc : Continuous A)
    (hs : HasCompactSupport A) (hp : ∀ y, (A y).PosSemidef)
    (h : testBound A M) {F : X → X}
    (hF : ContDiff ℝ ∞ F) (hF1 : ∀ y, ‖F y‖ ≤ 1)
    (hD : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ F y v) v)
    (x : ι → X) (r : ι → ℝ) (T : ι → X ≃L[ℝ] X)
    (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise (Disjoint on
      (fun i => (fun z => x i + r i • T i z) '' ball (0:X) 1))) :
    ∑ i, (∫ y in (fun z => x i + r i • T i z) '' ball (0:X) 1, icTrace A F y) ≤ M := by
  have hmeas (i : ι) :
      MeasurableSet ((fun z => x i + r i • T i z) '' ball (0:X) 1) := by
    have ho : IsOpenMap (fun z : X => x i + r i • T i z) :=
      (isOpenMap_add_left (x i)).comp
        ((Homeomorph.smulOfNeZero (α := X) (r i) (hr i).ne').isOpenMap.comp (T i).isOpenMap)
    exact (ho _ isOpen_ball).measurableSet
  have hc1 : ContDiff ℝ 1 F := hF.of_le (by simp)
  have hint := icTrace_integrable hc hs hc1
  rw [← integral_iUnion_fintype hmeas hdisj (fun _ => hint.integrableOn)]
  exact (setIntegral_le_integral hint
    (Filter.Eventually.of_forall (ic_trace_nonneg hp hc1 hD))).trans (h F hF hF1)

#print axioms ic_trace_sum
end KineticRiesz.Pro.IC
