import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.FlowDeriv

/-!
# Liouville's theorem and measure preservation of the flow

Glassey §4.2.2, p. 120: `det U(t) = det U(0) exp ∫ tr A = 1` for the fundamental matrix of the
variational system when `tr A ≡ 0`; hence the flow map is measure preserving, giving the change
of variables formulas (4.5)–(4.7) (supporting estimate `g_char_measure`).

* `hasDerivAt_det_of_eq_id`: derivative of the determinant along a curve through the identity is
  the trace of the velocity (Jacobi's formula at the identity).
* `IsC1Field.det_jac`: if `tr (Df s x) = 0` everywhere, the Jacobian of the flow has determinant
  one.
* `IsC1Field.measurePreserving_flow`: the flow map preserves every additive Haar measure.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric Function MeasureTheory
open scoped NNReal ENNReal

section Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem differentiable_det_pi (d : ℕ) :
    Differentiable ℝ (fun M : Fin d → Fin d → ℝ => Matrix.det (Matrix.of M)) := by
  have : (fun M : Fin d → Fin d → ℝ => Matrix.det (Matrix.of M)) =
      fun M => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := by
    funext M; exact Matrix.det_apply' (Matrix.of M)
  rw [this]
  fun_prop

/-- Derivative of `det` at the identity matrix in the direction `B` is `trace B`. -/
theorem fderiv_det_pi_one (d : ℕ) (B : Fin d → Fin d → ℝ) :
    fderiv ℝ (fun M : Fin d → Fin d → ℝ => Matrix.det (Matrix.of M))
      (Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℝ)) B = Matrix.trace (Matrix.of B) := by
  set I : Fin d → Fin d → ℝ := Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℝ)
  have h1 : HasDerivAt (fun r : ℝ => Matrix.det (Matrix.of (I + r • B)))
      (fderiv ℝ (fun M : Fin d → Fin d → ℝ => Matrix.det (Matrix.of M)) I B) 0 := by
    have hc : HasDerivAt (fun r : ℝ => I + r • B) B 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add I
    have := ((differentiable_det_pi d) (I + (0 : ℝ) • B)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    simp only [zero_smul, add_zero] at this
    exact this
  set P := (1 + (Polynomial.X : Polynomial ℝ) • (Matrix.of B).map Polynomial.C).det.divX.divX
  have e : ∀ r : ℝ, Matrix.det (Matrix.of (I + r • B)) =
      1 + Matrix.trace (Matrix.of B) * r + P.eval r * r ^ 2 := by
    intro r
    have : Matrix.of (I + r • B) = 1 + r • Matrix.of B := by
      simp [I]; rfl
    rw [this, Matrix.det_one_add_smul]
  have h2 : HasDerivAt (fun r : ℝ => Matrix.det (Matrix.of (I + r • B)))
      (Matrix.trace (Matrix.of B)) 0 := by
    simp_rw [e]
    have hP := (P.hasDerivAt (0 : ℝ)).mul (hasDerivAt_pow 2 (0 : ℝ))
    have hl := ((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace (Matrix.of B))).const_add 1
    refine (hl.add hP).congr_deriv ?_
    simp
  exact h1.unique h2

/-- **Jacobi's formula at the identity.** Along a curve through the identity, the derivative of
the determinant is the trace of the velocity. -/
theorem hasDerivAt_det_of_eq_id {c : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {s : ℝ}
    (hc : HasDerivAt c A s) (h1 : c s = ContinuousLinearMap.id ℝ E) :
    HasDerivAt (fun t => (c t).det) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) s := by
  set d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let entL : (E →L[ℝ] E) →ₗ[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun M i j => b.repr (M (b j)) i
      map_add' := by intro M N; ext i j; simp
      map_smul' := by intro r M; ext i j; simp }
  let ent : (E →L[ℝ] E) →L[ℝ] (Fin d → Fin d → ℝ) := LinearMap.toContinuousLinearMap entL
  have hent : ∀ M : E →L[ℝ] E, Matrix.of (ent M) = LinearMap.toMatrix b b (M : E →ₗ[ℝ] E) := by
    intro M; ext i j; simp [ent, entL, LinearMap.toMatrix_apply]
  have hdet : ∀ M : E →L[ℝ] E, M.det = Matrix.det (Matrix.of (ent M)) := by
    intro M; rw [hent, LinearMap.det_toMatrix]
  have htr : LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = Matrix.trace (Matrix.of (ent A)) := by
    rw [hent, LinearMap.trace_eq_matrix_trace ℝ b]
  have hone : ent (c s) = Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [h1]
    apply Matrix.of.injective
    rw [hent, Equiv.apply_symm_apply, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]
  have hcomp := ((differentiable_det_pi d) (ent (c s))).hasFDerivAt.comp_hasDerivAt s
    (ent.hasFDerivAt.comp_hasDerivAt s hc)
  rw [hone, fderiv_det_pi_one] at hcomp
  rw [htr]
  convert hcomp using 1
  funext t
  simp only [Function.comp_apply, hdet]

end Det

section Liouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E}

namespace IsC1Field

variable (hf : IsC1Field f Df)

omit [FiniteDimensional ℝ E] in
theorem det_comp_clm (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det := by
  show LinearMap.det ((A : E →ₗ[ℝ] E).comp (B : E →ₗ[ℝ] E)) = _
  exact LinearMap.det_comp _ _

/-- **Liouville's theorem** (Glassey p. 120): for a trace-free field, the Jacobian of the flow
has determinant one. -/
theorem det_jac (htr : ∀ s x, LinearMap.trace ℝ E (Df s x : E →ₗ[ℝ] E) = 0)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) : (hf.jac t₀ x₀ t).det = 1 := by
  have hd : ∀ s, HasDerivAt (fun r => (hf.jac t₀ x₀ r).det) 0 s := by
    intro s
    set w := hf.lip.flow t₀ x₀ s
    have e : (fun r => (hf.jac t₀ x₀ r).det) =
        fun r => (hf.jac s w r).det * (hf.jac t₀ x₀ s).det := by
      funext r; rw [hf.jac_cocycle t₀ x₀ s r, det_comp_clm]
    have h1 := hasDerivAt_det_of_eq_id (hf.hasDerivAt_jac s w s) (hf.jac_self s w)
    rw [hf.jac_self, ContinuousLinearMap.comp_id, htr] at h1
    rw [e]
    simpa using h1.mul_const ((hf.jac t₀ x₀ s).det)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t t₀
  rw [hconst, hf.jac_self]
  simp [ContinuousLinearMap.det]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Measure preservation** of the flow map for a trace-free `C¹` field (Glassey §4.2.2). -/
theorem measurePreserving_flow (htr : ∀ s x, LinearMap.trace ℝ E (Df s x : E →ₗ[ℝ] E) = 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] (t₀ t : ℝ) :
    MeasurePreserving (fun x => hf.lip.flow t₀ x t) μ μ := by
  refine ⟨(hf.lip.continuous_flow_apply t₀ t).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (hf.lip.continuous_flow_apply t₀ t).measurable hA]
  have himg : (fun x => hf.lip.flow t₀ x t) ⁻¹' A = (fun x => hf.lip.flow t x t₀) '' A := by
    ext x
    constructor
    · intro hx; exact ⟨hf.lip.flow t₀ x t, hx, hf.lip.flow_flow_self t₀ x t⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [mem_preimage, hf.lip.flow_flow_self]; exact hy
  have hinj : InjOn (fun x => hf.lip.flow t x t₀) A := by
    intro x _ y _ hxy
    have := congrArg (fun z => hf.lip.flow t₀ z t) hxy
    simpa [hf.lip.flow_flow_self] using this
  rw [himg, ← lintegral_abs_det_fderiv_eq_addHaar_image μ hA
    (fun x _ => (hf.hasFDerivAt_flow t x t₀).hasFDerivWithinAt) hinj]
  simp [hf.det_jac htr]

/-- Change of variables along the flow, (4.5)–(4.7). -/
theorem integral_comp_flow (htr : ∀ s x, LinearMap.trace ℝ E (Df s x : E →ₗ[ℝ] E) = 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] (t₀ t : ℝ) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (g : E → G) :
    ∫ x, g (hf.lip.flow t₀ x t) ∂μ = ∫ x, g x ∂μ :=
  (hf.measurePreserving_flow htr μ t₀ t).integral_comp
    (hf.lip.flowHomeomorph t₀ t).measurableEmbedding g

theorem lintegral_comp_flow (htr : ∀ s x, LinearMap.trace ℝ E (Df s x : E →ₗ[ℝ] E) = 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] (t₀ t : ℝ) (g : E → ℝ≥0∞) :
    ∫⁻ x, g (hf.lip.flow t₀ x t) ∂μ = ∫⁻ x, g x ∂μ :=
  (hf.measurePreserving_flow htr μ t₀ t).lintegral_comp_emb
    (hf.lip.flowHomeomorph t₀ t).measurableEmbedding g

end IsC1Field

end Liouville

end TerminalFieldCoulomb.Glassey
