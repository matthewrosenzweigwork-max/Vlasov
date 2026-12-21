module
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrate a Lipschitz vector field over a segment. Its derivative
in the segment direction exists at every point, and is a difference.
This allows classical line integration by parts before differentiation
in the segment length. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
variable {d : ℕ} {b : Pos d → Pos d} {M : ℝ}

def linePrimitive (b : Pos d → Pos d) (c : Pos d) (t : ℝ) (x : Pos d) : Pos d :=
  ∫ s in (0:ℝ)..t, b (x + s • c)

lemma linePrimitive_cont (hb : Continuous b) (c : Pos d) (t : ℝ) :
    Continuous (linePrimitive b c t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (Function.uncurry fun x : Pos d => fun s : ℝ => b (x + s • c))
      from hb.comp (continuous_fst.add (continuous_snd.smul continuous_const))) 0 t

lemma linePrimitive_bound (hM : ∀ v, ‖b v‖ ≤ M) (c : Pos d) (t : ℝ) (x : Pos d) :
    ‖linePrimitive b c t x‖ ≤ M * |t| := by
  unfold linePrimitive
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun s => b (x + s • c)) (fun s _ => hM _)

lemma linePrimitive_deriv (hb : Continuous b) (c : Pos d) (x : Pos d) (t : ℝ) :
    HasDerivAt (fun r => linePrimitive b c r x) (b (x+t • c)) t := by
  have h : Continuous fun r : ℝ => b (x+r • c) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma linePrimitive_lip (hb : Continuous b) (hM : ∀ v, ‖b v‖ ≤ M) (c x : Pos d) (s t : ℝ) :
    ‖linePrimitive b c t x - linePrimitive b c s x‖ ≤ M * |t-s| := by
  have h : Continuous fun r : ℝ => b (x+r • c) := by fun_prop
  unfold linePrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 s)
    (h.intervalIntegrable s t),add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => hM _

lemma linePrimitive_direction (hb : Continuous b) (c : Pos d) (t : ℝ) (x : Pos d) :
    HasLineDerivAt ℝ (linePrimitive b c t) (b (x+t • c) - b x) x c := by
  have h : Continuous fun r : ℝ => b (x+r • c) := by fun_prop
  have he : (fun s : ℝ => linePrimitive b c t (x+s • c)) =
      fun s : ℝ => linePrimitive b c (s+t) x - linePrimitive b c s x := by
    funext s
    unfold linePrimitive
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 s)
      (h.intervalIntegrable s (s+t)),add_sub_cancel_left]
    simpa only [add_smul,add_assoc,add_zero] using intervalIntegral.integral_comp_add_left
      (a := 0) (b := t) (fun r => b (x+r • c)) s
  unfold HasLineDerivAt
  rw [he]
  have hd := (linePrimitive_deriv hb c x (0+t)).scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const t)
  simpa only [Function.comp_def,zero_add,zero_smul,add_zero,one_smul]
    using! hd.sub (linePrimitive_deriv hb c x 0)

#print axioms linePrimitive_direction
end KineticRiesz.Pro.Tagged
