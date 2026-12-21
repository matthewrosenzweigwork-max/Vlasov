module
public import KineticRiesz.Frozen.LaneE.IsMultiTimeExtension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Products of single-coordinate tests and elementary closure properties. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped BoundedContinuousFunction
namespace KineticRiesz.Pro.Fluct.Ext
variable {m : ℕ} {H : Type} [PseudoMetricSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
local notation "X" => (Fin m → H)
local notation "Tests" => (Fin m → H →ᵇ ℝ)

def eval (w : Tests) (x : X) : ℝ := ∏ i, w i (x i)

theorem eval_integrable (w : Tests) (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable (eval w) ν := by
  have hc : Continuous (eval w) :=
    continuous_finsetProd _ fun i _ => (w i).continuous.comp (continuous_apply i)
  refine (integrable_const (∏ i, ‖w i‖)).mono' hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [eval,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (w i).norm_coe_le_norm (x i))

def Good (μ : ℕ → Measure X) (ν : Measure X) (u : X → ℝ) : Prop :=
  ∀ w : Tests,
    (∀ n, Integrable (fun x => u x * eval w x) (μ n)) ∧
    Integrable (fun x => u x * eval w x) ν ∧
    Tendsto (fun n => ∫ x, u x * eval w x ∂μ n) atTop (𝓝 (∫ x, u x * eval w x ∂ν))

variable {μ : ℕ → Measure (Fin m → H)} {ν : Measure (Fin m → H)} {u v : (Fin m → H) → ℝ}

theorem good_const [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (h : ∀ f : Tests, Tendsto (fun n => ∫ x, eval f x ∂μ n) atTop (𝓝 (∫ x, eval f x ∂ν)))
    (c : ℝ) : Good (m := m) (H := H) μ ν (fun _ => c) := by
  intro w
  refine ⟨fun n => (eval_integrable w (μ n)).const_mul c, (eval_integrable w ν).const_mul c, ?_⟩
  simp only [integral_const_mul]
  exact (tendsto_const_nhds (x := c)).mul (h w)

theorem Good.sub (hu : Good (m := m) (H := H) μ ν u) (hv : Good (m := m) (H := H) μ ν v) :
    Good (m := m) (H := H) μ ν (fun x => u x - v x) := by
  intro w
  obtain ⟨hu1,hu2,hu3⟩ := hu w
  obtain ⟨hv1,hv2,hv3⟩ := hv w
  simp only [sub_mul]
  refine ⟨fun n => (hu1 n).sub (hv1 n),hu2.sub hv2,?_⟩
  simp only [integral_sub (hu1 _) (hv1 _),integral_sub hu2 hv2]
  exact hu3.sub hv3

theorem Good.mul_eval (hu : Good (m := m) (H := H) μ ν u) (w : Tests) :
    Good (m := m) (H := H) μ ν (fun x => u x * eval w x) := by
  intro f
  simpa only [eval,Pi.mul_apply,BoundedContinuousFunction.mul_apply,Finset.prod_mul_distrib,
    mul_assoc] using hu (w*f)

theorem Good.result (hu : Good (m := m) (H := H) μ ν u) :
    (∀ n, Integrable u (μ n)) ∧ Integrable u ν ∧
    Tendsto (fun n => ∫ x, u x ∂μ n) atTop (𝓝 (∫ x, u x ∂ν)) := by
  simpa [eval] using hu (fun _ => BoundedContinuousFunction.const H 1)

#print axioms Good.result
#print axioms Good.mul_eval
end KineticRiesz.Pro.Fluct.Ext
