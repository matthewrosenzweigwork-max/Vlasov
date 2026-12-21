module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric
public import KineticRiesz.Impl.Holtsmark.FlowDiff

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowField.lean, source sha256 8f70f5f1acba781ef5d0e69fd95a5e635baa3f9f3fcc637351ba2a14eb8996b7.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: the kinetic field as an `IsC1Field`

For a prescribed field `E r x` (continuous, `C¹` in `x` with `‖D_x E‖ ≤ L`, jointly continuous
derivative on `[0,T] × V`) and a continuous noise path `w`, the kinetic flow started at time `s₀`,
written as `y = u + n` with `n τ = (0, w (s₀+τ) - w s₀)`, solves an ODE `u' = H(τ, u)` whose field
`H` is an `IsC1Field` with constant `max 1 L`.  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval NNReal

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of the lifted field `(x, v) ↦ (v, E x)` for `D E = A`. -/
@[expose] def liftedDeriv (A : V →L[ℝ] V) : V × V →L[ℝ] V × V :=
  (ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.snd ℝ V V) +
    (ContinuousLinearMap.inr ℝ V V).comp (A.comp (ContinuousLinearMap.fst ℝ V V))

lemma liftedDeriv_apply (A : V →L[ℝ] V) (p : V × V) : liftedDeriv A p = (p.2, A p.1) := by
  simp [liftedDeriv]

lemma norm_liftedDeriv_le (A : V →L[ℝ] V) {L : ℝ} (hA : ‖A‖ ≤ L) :
    ‖liftedDeriv A‖ ≤ max 1 L := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun p => ?_
  rw [liftedDeriv_apply, Prod.norm_def]
  have h1 : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have h2 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  refine max_le ?_ ?_
  · exact h1.trans (by
      calc ‖p‖ = 1 * ‖p‖ := (one_mul _).symm
        _ ≤ max 1 L * ‖p‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · calc ‖A p.1‖ ≤ ‖A‖ * ‖p.1‖ := A.le_opNorm _
      _ ≤ L * ‖p‖ := mul_le_mul hA h2 (norm_nonneg _) ((norm_nonneg _).trans hA)
      _ ≤ max 1 L * ‖p‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma continuous_liftedDeriv {X : Type*} [TopologicalSpace X] {A : X → V →L[ℝ] V}
    (hA : Continuous A) : Continuous (fun x => liftedDeriv (A x)) := by
  unfold liftedDeriv
  exact continuous_const.add (continuous_const.clm_comp (hA.clm_comp continuous_const))

lemma hasFDerivAt_lifted {E : V → V} {A : V →L[ℝ] V} {y : V × V} (h : HasFDerivAt E A y.1) :
    HasFDerivAt (fun y : V × V => (y.2, E y.1)) (liftedDeriv A) y := by
  have := (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V) (p := y)).prodMk
    (h.comp y (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V) (p := y)))
  exact this.congr_fderiv (by ext p <;> simp [liftedDeriv_apply])

/-- Time-clamped noise increment `n τ = (0, w (clamp (s₀+τ)) - w s₀)`. -/
@[expose] def noiseInc (w : ℝ → V) (T s₀ τ : ℝ) : V × V := (0, w (max 0 (min (s₀ + τ) T)) - w s₀)

/-- The ODE field for `u = y - n`. -/
@[expose] def kinH (E : ℝ → V → V) (w : ℝ → V) (T s₀ : ℝ) (τ : ℝ) (y : V × V) : V × V :=
  liftedField E T (s₀ + τ) (y + noiseInc w T s₀ τ)

/-- Its derivative. -/
@[expose] def kinD (DE : ℝ → V → V →L[ℝ] V) (w : ℝ → V) (T s₀ : ℝ) (τ : ℝ) (y : V × V) :
    V × V →L[ℝ] V × V :=
  liftedDeriv (DE (max 0 (min (s₀ + τ) T)) (y + noiseInc w T s₀ τ).1)

lemma continuous_noiseInc {w : ℝ → V} {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Icc 0 T))
    (s₀ : ℝ) : Continuous (noiseInc w T s₀) := by
  unfold noiseInc
  have : Continuous (fun τ : ℝ => w (max 0 (min (s₀ + τ) T))) :=
    hw.comp_continuous (by fun_prop) (fun τ => clamp_mem hT _)
  exact continuous_const.prodMk (this.sub continuous_const)

lemma lipschitz_of_bound {E : V → V} {DE : V → V →L[ℝ] V} {L : ℝ} (hd : ∀ x, HasFDerivAt E (DE x) x)
    (hL : ∀ x, ‖DE x‖ ≤ L) (hL0 : 0 ≤ L) : LipschitzWith L.toNNReal E := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := E) (f' := DE)
    (s := univ) (C := L) (fun x _ => (hd x).hasFDerivWithinAt) (fun x _ => hL x)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [dist_eq_norm, Real.coe_toNNReal _ hL0] using this

/-- The kinetic ODE field is an `IsC1Field` with constant `max 1 L`. -/
theorem isC1Field_kin {E : ℝ → V → V} {DE : ℝ → V → V →L[ℝ] V} {w : ℝ → V} {T s₀ L : ℝ}
    (hT : 0 ≤ T)
    (hEc : ContinuousOn (fun p : ℝ × V => E p.1 p.2) (Icc 0 T ×ˢ univ))
    (hEd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E r) (DE r x) x)
    (hDc : ContinuousOn (fun p : ℝ × V => DE p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖DE r x‖ ≤ L) (hw : ContinuousOn w (Icc 0 T)) :
    IsC1Field (kinH E w T s₀) (kinD DE w T s₀) (max 1 L) := by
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hG.comp hmap
  · intro τ y
    have hc := clamp_mem hT (s₀ + τ)
    have h1 : HasFDerivAt (fun y : V × V => (y.2, E (max 0 (min (s₀ + τ) T)) y.1))
        (kinD DE w T s₀ τ y) (y + noiseInc w T s₀ τ) :=
      hasFDerivAt_lifted (hEd _ hc _)
    have h2 := h1.comp y ((hasFDerivAt_id y).add_const (noiseInc w T s₀ τ))
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2
  · have : Continuous (fun p : ℝ × (V × V) =>
        DE (max 0 (min (s₀ + p.1) T)) (p.2 + noiseInc w T s₀ p.1).1) := by
      refine hDc.comp_continuous (hcl.comp continuous_fst |>.prodMk
        (continuous_fst.comp (continuous_snd.add (hn.comp continuous_fst)))) ?_
      intro p; exact ⟨clamp_mem hT _, mem_univ _⟩
    exact continuous_liftedDeriv this
  · intro τ y
    exact norm_liftedDeriv_le _ (hL _ (clamp_mem hT _) _)

end KineticRiesz.Impl.Holtsmark
