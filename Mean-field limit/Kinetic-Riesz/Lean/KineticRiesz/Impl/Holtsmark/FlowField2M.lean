module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric
public import KineticRiesz.Impl.Holtsmark.FlowDiff2M
public import KineticRiesz.Impl.Holtsmark.FlowFieldM

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowField2M.lean, source sha256 df0f72906390f7a06b3742ae95a03db7c341e75cdbcbcb6c8fe8708d787c6130.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: the kinetic field has bounded measurable second derivative (`IsC2DerivM`)

Hypotheses: those of `isC1FieldM_kin` plus: `DE r` has derivative `D2E r x`, continuous in `x`,
bounded by `L2`, for `r ∈ [0,T]` ("bounded first and second spatial derivatives",
EXT-FlowDifferentiability2).  Joint measurability of `D2E` is *derived* (difference quotients).
All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval NNReal

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]

/-- Joint measurability of the spatial derivative of a jointly measurable family of
(everywhere differentiable) maps, by difference quotients. -/
theorem measurable_fderiv_param {α : Type*} [MeasurableSpace α] {G : α → V → (V →L[ℝ] V)}
    (hG : Measurable (fun p : α × V => G p.1 p.2)) (hd : ∀ a x, DifferentiableAt ℝ (G a) x) :
    Measurable (fun p : α × V => fderiv ℝ (G p.1) p.2) := by
  refine measurable_clm_of_apply fun v => ?_
  let f : ℕ → α × V → (V →L[ℝ] V) := fun n p =>
    (((n : ℝ) + 1)⁻¹)⁻¹ • (G p.1 (p.2 + ((n : ℝ) + 1)⁻¹ • v) - G p.1 p.2)
  have hf : ∀ n, Measurable (f n) := by
    intro n
    have h1 : Measurable (fun p : α × V => G p.1 (p.2 + ((n : ℝ) + 1)⁻¹ • v)) :=
      hG.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact Measurable.const_smul (h1.sub hG) ((((n : ℝ) + 1)⁻¹)⁻¹)
  refine measurable_of_tendsto_metrizable (f := f) hf (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨a, x⟩ := p
  have h1 : HasFDerivAt (G a) (fderiv ℝ (G a) x) x := (hd a x).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h3 : HasDerivAt (fun t : ℝ => G a (x + t • v)) (fderiv ℝ (G a) x v) 0 :=
    h1.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have h4 := hasDerivAt_iff_tendsto_slope_zero.1 h3
  have h5 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simp only [mem_compl_iff, mem_singleton_iff]; positivity
  refine (h4.comp h5).congr fun n => ?_
  simp [f]

/-- The linear part of `A ↦ liftedDeriv A`. -/
@[expose] noncomputable def liftedLinL : (V →L[ℝ] V) →L[ℝ] ((V × V) →L[ℝ] (V × V)) :=
  (ContinuousLinearMap.compL ℝ (V × V) V (V × V) (ContinuousLinearMap.inr ℝ V V)).comp
    (ContinuousLinearMap.precomp V (ContinuousLinearMap.fst ℝ V V))

lemma liftedLinL_apply (A : V →L[ℝ] V) (p : V × V) : liftedLinL A p = (0, A p.1) := by
  simp [liftedLinL, ContinuousLinearMap.precomp_apply]

lemma liftedDeriv_eq (A : V →L[ℝ] V) :
    liftedDeriv A = (ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.snd ℝ V V) +
      liftedLinL A := by
  ext p <;> simp [liftedDeriv_apply, liftedLinL_apply]

lemma norm_liftedLinL_le (A : V →L[ℝ] V) : ‖liftedLinL A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => ?_
  rw [liftedLinL_apply, Prod.norm_def]
  have h2 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  refine max_le ?_ ?_
  · simp only [norm_zero]; positivity
  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- The second derivative of the lifted kinetic field. -/
@[expose] noncomputable def kinD2 (D2E : ℝ → V → V →L[ℝ] (V →L[ℝ] V)) (w : ℝ → V) (T s₀ : ℝ) (τ : ℝ)
    (y : V × V) : (V × V) →L[ℝ] ((V × V) →L[ℝ] (V × V)) :=
  liftedLinL.comp ((D2E (max 0 (min (s₀ + τ) T)) (y + noiseInc w T s₀ τ).1).comp
    (ContinuousLinearMap.fst ℝ V V))

/-- The kinetic ODE field has bounded, jointly measurable, state-continuous second derivative. -/
theorem isC2DerivM_kin {E : ℝ → V → V} {DE : ℝ → V → V →L[ℝ] V}
    {D2E : ℝ → V → V →L[ℝ] (V →L[ℝ] V)} {w : ℝ → V} {T s₀ L2 : ℝ}
    (hT : 0 ≤ T)
    (hEc : ContinuousOn (fun p : ℝ × V => E p.1 p.2) (Icc 0 T ×ˢ univ))
    (hEd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E r) (DE r x) x)
    (hD2 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (DE r) (D2E r x) x)
    (hD2x : ∀ r ∈ Icc (0 : ℝ) T, Continuous (D2E r))
    (hL2 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖D2E r x‖ ≤ L2) (hw : ContinuousOn w (Icc 0 T)) :
    IsC2DerivM (kinD DE w T s₀) (kinD2 D2E w T s₀) L2 := by
  have hn := continuous_noiseInc hT hw s₀
  have hcl : Continuous fun τ : ℝ => max 0 (min (s₀ + τ) T) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ y
    have hc := clamp_mem hT (s₀ + τ)
    have hx : HasFDerivAt (fun y : V × V => (y + noiseInc w T s₀ τ).1)
        (ContinuousLinearMap.fst ℝ V V) y := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V) (p := y + noiseInc w T s₀ τ)).comp y
        ((hasFDerivAt_id y).add_const (noiseInc w T s₀ τ))
      exact this
    have hA : HasFDerivAt (fun y : V × V => DE (max 0 (min (s₀ + τ) T)) (y + noiseInc w T s₀ τ).1)
        ((D2E (max 0 (min (s₀ + τ) T)) (y + noiseInc w T s₀ τ).1).comp
          (ContinuousLinearMap.fst ℝ V V)) y :=
      (hD2 _ hc _).comp y hx
    have hB := (liftedLinL.hasFDerivAt (x := DE (max 0 (min (s₀ + τ) T)) (y + noiseInc w T s₀ τ).1)).comp y hA
    have hC := hB.const_add ((ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.snd ℝ V V))
    have e : kinD DE w T s₀ τ = fun y : V × V =>
        (ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.snd ℝ V V) +
          liftedLinL (DE (max 0 (min (s₀ + τ) T)) (y + noiseInc w T s₀ τ).1) := by
      funext y'; simp only [kinD]; exact liftedDeriv_eq _
    rw [e]
    exact hC
  · -- joint measurability
    set f : ℝ → V → V := fun r x => E (max 0 (min r T)) x with hf
    have hfc : Continuous (Function.uncurry f) := by
      have : Continuous (fun p : ℝ × V => (max 0 (min p.1 T), p.2)) := by fun_prop
      exact hEc.comp_continuous this (fun p => ⟨clamp_mem hT _, mem_univ _⟩)
    have hm := measurable_fderiv_with_param ℝ hfc
    have hDEm : Measurable (fun q : ℝ × V => DE (max 0 (min q.1 T)) q.2) := by
      have : (fun q : ℝ × V => DE (max 0 (min q.1 T)) q.2) =
          fun p => fderiv ℝ (f p.1) p.2 := by
        funext q
        simp only [hf]
        exact ((hEd _ (clamp_mem hT q.1) q.2).fderiv).symm
      rw [this]; exact hm
    have hD2m : Measurable (fun q : ℝ × V =>
        fderiv ℝ (fun x => DE (max 0 (min q.1 T)) x) q.2) :=
      measurable_fderiv_param (G := fun r x => DE (max 0 (min r T)) x) hDEm
        (fun a x => (hD2 _ (clamp_mem hT a) x).differentiableAt)
    have hid : ∀ q : ℝ × V, fderiv ℝ (fun x => DE (max 0 (min q.1 T)) x) q.2 =
        D2E (max 0 (min q.1 T)) q.2 := fun q => (hD2 _ (clamp_mem hT q.1) q.2).fderiv
    have hmap2 : Measurable (fun p : ℝ × (V × V) =>
        (s₀ + p.1, (p.2 + noiseInc w T s₀ p.1).1)) :=
      ((continuous_const.add continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.add (hn.comp continuous_fst)))).measurable
    have hpost : Continuous (fun A' : V →L[ℝ] (V →L[ℝ] V) =>
        liftedLinL.comp (A'.comp (ContinuousLinearMap.fst ℝ V V))) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    have := hpost.measurable.comp (hD2m.comp hmap2)
    have e : (fun p : ℝ × (V × V) => kinD2 D2E w T s₀ p.1 p.2) =
        (fun A' : V →L[ℝ] (V →L[ℝ] V) =>
          liftedLinL.comp (A'.comp (ContinuousLinearMap.fst ℝ V V))) ∘
        ((fun q : ℝ × V => fderiv ℝ (fun x => DE (max 0 (min q.1 T)) x) q.2) ∘
          (fun p : ℝ × (V × V) => (s₀ + p.1, (p.2 + noiseInc w T s₀ p.1).1))) := by
      funext p
      simp only [Function.comp_apply, hid, kinD2]
    rw [e]; exact this
  · intro τ
    have hc := clamp_mem hT (s₀ + τ)
    have hcont : Continuous (fun y : V × V =>
        (D2E (max 0 (min (s₀ + τ) T)) (y + noiseInc w T s₀ τ).1).comp
          (ContinuousLinearMap.fst ℝ V V)) :=
      ((hD2x _ hc).comp (continuous_fst.comp (continuous_id.add continuous_const))).clm_comp
        continuous_const
    exact continuous_const.clm_comp hcont
  · intro τ y
    have hc := clamp_mem hT (s₀ + τ)
    have hL20 : 0 ≤ L2 := le_trans (norm_nonneg (D2E 0 0)) (hL2 0 ⟨le_rfl, hT⟩ 0)
    refine ContinuousLinearMap.opNorm_le_bound _ hL20 fun a => ?_
    have h1 : ‖a.1‖ ≤ ‖a‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    simp only [kinD2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
    refine (norm_liftedLinL_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    exact mul_le_mul (hL2 _ hc _) h1 (norm_nonneg _) hL20

end KineticRiesz.Impl.Holtsmark
