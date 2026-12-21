module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric
public import KineticRiesz.Impl.Holtsmark.FlowDiffM
public import KineticRiesz.Impl.Holtsmark.FlowField

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowFieldM.lean, source sha256 0e7d3441038dbe413c8a778ecb6b9a8ad244600d4adf5d3eafb27c24cdac4686.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: the kinetic field as an `IsC1FieldM` (no joint continuity of `D_x E`)

Hypotheses are exactly those of the graph node: `E` jointly continuous on `[0,T] × V`,
`C¹` in `x` (`DE r` is the derivative and continuous in `x`), `‖DE r x‖ ≤ L`, fixed continuous
noise path.  Joint measurability of `D_x E` is derived from joint continuity of `E`
(`measurable_fderiv_with_param`).  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval NNReal

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]

/-- The kinetic ODE field is an `IsC1FieldM` with constant `max 1 L`. -/
theorem isC1FieldM_kin {E : ℝ → V → V} {DE : ℝ → V → V →L[ℝ] V} {w : ℝ → V} {T s₀ L : ℝ}
    (hT : 0 ≤ T)
    (hEc : ContinuousOn (fun p : ℝ × V => E p.1 p.2) (Icc 0 T ×ˢ univ))
    (hEd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E r) (DE r x) x)
    (hDx : ∀ r ∈ Icc (0 : ℝ) T, Continuous (DE r))
    (hL : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖DE r x‖ ≤ L) (hw : ContinuousOn w (Icc 0 T)) :
    IsC1FieldM (kinH E w T s₀) (kinD DE w T s₀) (max 1 L) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, hT⟩ 0)
  have hn := continuous_noiseInc hT hw s₀
  have hcl : Continuous fun τ : ℝ => max 0 (min (s₀ + τ) T) := by fun_prop
  have hlip : ∀ s ∈ Icc (0 : ℝ) T, LipschitzWith L.toNNReal (E s) := fun s hs =>
    lipschitz_of_bound (hEd s hs) (hL s hs) hL0
  have hcont : ∀ x, ContinuousOn (fun s => E s x) (Icc 0 T) := fun x =>
    (hEc.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ x⟩))
  have hG := liftedField_continuous hT hlip hcont
  have hmap : Continuous (fun p : ℝ × (V × V) => (s₀ + p.1, p.2 + noiseInc w T s₀ p.1)) :=
    (continuous_const.add continuous_fst).prodMk (continuous_snd.add (hn.comp continuous_fst))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hG.comp hmap
  · intro τ y
    have hc := clamp_mem hT (s₀ + τ)
    have h1 : HasFDerivAt (fun y : V × V => (y.2, E (max 0 (min (s₀ + τ) T)) y.1))
        (kinD DE w T s₀ τ y) (y + noiseInc w T s₀ τ) :=
      hasFDerivAt_lifted (hEd _ hc _)
    have h2 := h1.comp y ((hasFDerivAt_id y).add_const (noiseInc w T s₀ τ))
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2
  · -- joint measurability of `kinD`
    set f : ℝ → V → V := fun r x => E (max 0 (min r T)) x with hf
    have hfc : Continuous (Function.uncurry f) := by
      have : Continuous (fun p : ℝ × V => (max 0 (min p.1 T), p.2)) := by fun_prop
      exact hEc.comp_continuous this (fun p => ⟨clamp_mem hT _, mem_univ _⟩)
    have hm := measurable_fderiv_with_param ℝ hfc
    have hid : ∀ p : ℝ × (V × V), kinD DE w T s₀ p.1 p.2 =
        liftedDeriv (fderiv ℝ (f (s₀ + p.1)) (p.2 + noiseInc w T s₀ p.1).1) := by
      intro p
      simp only [kinD, hf]
      rw [(hEd _ (clamp_mem hT (s₀ + p.1)) _).fderiv]
    have hmap2 : Measurable (fun p : ℝ × (V × V) =>
        (s₀ + p.1, (p.2 + noiseInc w T s₀ p.1).1)) := by
      exact (hmap.measurable.fst.prodMk
        (continuous_fst.comp (continuous_snd.add (hn.comp continuous_fst))).measurable)
    have hlc : Measurable (fun A : V →L[ℝ] V => liftedDeriv A) :=
      (continuous_liftedDeriv (continuous_id : Continuous (id : (V →L[ℝ] V) → (V →L[ℝ] V)))).measurable
    have := hlc.comp (hm.comp hmap2)
    simpa only [Function.comp_def, hid] using this
  · intro τ
    have hc := clamp_mem hT (s₀ + τ)
    exact continuous_liftedDeriv
      ((hDx _ hc).comp (continuous_fst.comp (continuous_id.add continuous_const)))
  · intro τ y
    exact norm_liftedDeriv_le _ (hL _ (clamp_mem hT _) _)

end KineticRiesz.Impl.Holtsmark
