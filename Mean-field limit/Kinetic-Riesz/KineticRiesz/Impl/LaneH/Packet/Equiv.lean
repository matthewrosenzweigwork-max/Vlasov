module

public import KineticRiesz.Impl.LaneA.LocalUniqRev
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Lane H checked helper: lem:packet P24a/P24b (orthogonal equivariance of the Vlasov-Riesz class)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P24 (source l.7601-7606: "The law is invariant under
`(x,v) ↦ (-x,-v)` and `(x,v) ↦ (Sx,-Sv)`, so the first two assertions of eq:anis follow from uniqueness and time reversal").
* `diagO O`: the phase isometry `(x, v) ↦ (O x, O v)` of a linear isometry `O` of `ℝ^d`.
* `spatialDensity_diagO`, `gradient_comp_isometry`, `rieszFieldSmooth_diagO`: `ρ[f ∘ diagO O] = ρ[f] ∘ O` and
  `F[f ∘ diagO O] = O⁻¹ ∘ F[f] ∘ O`.
* `isSmoothRieszSol_diagO`: `f ∘ diagO O` solves from `f₀ ∘ diagO O` on the same `[a,b]`.
Template: staged `LaneA.LocalUniq.isSmoothRieszSol_rev` (time reversal). No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory KineticRiesz

variable {d : ℕ}

/-- The phase isometry `(x, v) ↦ (O x, O v)`. -/
@[expose] noncomputable def diagO (O : Pos d ≃ₗᵢ[ℝ] Pos d) : Phase d ≃ₗᵢ[ℝ] Phase d where
  toLinearEquiv := O.toLinearEquiv.prodCongr O.toLinearEquiv
  norm_map' := fun z => by simp [Prod.norm_def]

theorem diagO_apply (O : Pos d ≃ₗᵢ[ℝ] Pos d) (z : Phase d) : diagO O z = (O z.1, O z.2) := rfl

theorem spatialDensity_diagO (O : Pos d ≃ₗᵢ[ℝ] Pos d) (φ : Phase d → ℝ) :
    spatialDensity (fun z => φ (diagO O z)) = fun x => spatialDensity φ (O x) := by
  funext x
  simp only [spatialDensity, diagO_apply]
  exact (O.measurePreserving).integral_comp O.toHomeomorph.measurableEmbedding
    (fun v => φ (O x, v))

theorem gradient_comp_isometry (O : Pos d ≃ₗᵢ[ℝ] Pos d) (g : Pos d → ℝ) (z : Pos d) :
    gradient (fun y => g (O y)) z = O.symm (gradient g (O z)) := by
  have hF : fderiv ℝ (fun y => g (O y)) z =
      (fderiv ℝ g (O z)).comp ((O.toContinuousLinearEquiv : Pos d ≃L[ℝ] Pos d) : Pos d →L[ℝ] Pos d) :=
    O.toContinuousLinearEquiv.comp_right_fderiv (f := g) (x := z)
  apply (InnerProductSpace.toDual ℝ (Pos d)).injective
  ext w
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, gradient, hF,
    InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, gradient,
    InnerProductSpace.toDual_symm_apply]
  rfl

theorem rieszPotential_isometry (O : Pos d ≃ₗᵢ[ℝ] Pos d) (s : ℝ) (y : Pos d) :
    rieszPotential s (O y) = rieszPotential s y := by
  simp only [rieszPotential, LinearIsometryEquiv.norm_map]

theorem rieszFieldSmooth_diagO (O : Pos d ≃ₗᵢ[ℝ] Pos d) (s : ℝ) (φ : Phase d → ℝ) (x : Pos d) :
    rieszFieldSmooth s (fun z => φ (diagO O z)) x = O.symm (rieszFieldSmooth s φ (O x)) := by
  simp only [rieszFieldSmooth, spatialDensity_diagO, map_neg]
  congr 1
  have h1 : ∀ y, rieszPotential s y • gradient (fun x' => spatialDensity φ (O x')) (x - y) =
      O.symm (rieszPotential s (O y) • gradient (spatialDensity φ) (O x - O y)) := by
    intro y
    rw [gradient_comp_isometry, map_smul, rieszPotential_isometry, map_sub]
  simp_rw [h1]
  rw [show (∫ y, O.symm (rieszPotential s (O y) • gradient (spatialDensity φ) (O x - O y))) =
      O.symm (∫ y, rieszPotential s (O y) • gradient (spatialDensity φ) (O x - O y)) from
    O.symm.toLinearIsometry.integral_comp_comm _]
  congr 1
  exact (O.measurePreserving).integral_comp O.toHomeomorph.measurableEmbedding
    (fun y => rieszPotential s y • gradient (spatialDensity φ) (O x - y))

/-- Orthogonal equivariance of the smooth class (no external field). -/
theorem isSmoothRieszSol_diagO (O : Pos d ≃ₗᵢ[ℝ] Pos d) {s κ a b : ℝ} {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) :
    IsSmoothRieszSol s κ (fun z => f₀ (diagO O z)) a b (fun t z => f t (diagO O z)) := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × Phase d => (p.1, (diagO O : Phase d ≃ₗᵢ[ℝ] Phase d) p.2)) :=
      contDiff_fst.prodMk ((diagO O : Phase d ≃ₗᵢ[ℝ] Phase d).contDiff.comp contDiff_snd)
    exact hf'.smooth.comp hg.contDiffOn (fun p (hp : p ∈ Icc a b ×ˢ (univ : Set (Phase d))) =>
      (show (p.1, diagO O p.2) ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hp.1, mem_univ _⟩))
  · funext z
    rw [hf'.initial]
  · intro k L
    obtain ⟨C, hC⟩ := hf'.decay k L
    refine ⟨C, fun t ht z j hj => ?_⟩
    have e := LinearIsometryEquiv.norm_iteratedFDeriv_comp_right (𝕜 := ℝ)
      (diagO O : Phase d ≃ₗᵢ[ℝ] Phase d) (f t) z j
    have e' : (fun z => f t (diagO O z)) = f t ∘ (diagO O : Phase d ≃ₗᵢ[ℝ] Phase d) := rfl
    rw [e', e]
    have := hC t ht (diagO O z) j hj
    rwa [LinearIsometryEquiv.norm_map] at this
  · intro t ht x
    have h := (O.measurePreserving).integrable_comp_of_integrable (hf'.density_integrable t ht (O x))
    simpa [diagO_apply, Function.comp_def] using h
  · intro t ht x
    have h := (O.measurePreserving).integrable_comp_of_integrable (hf'.force_integrable t ht (O x))
    have h2 := (O.symm.toContinuousLinearEquiv : Pos d ≃L[ℝ] Pos d).toContinuousLinearMap.integrable_comp h
    refine h2.congr (Filter.Eventually.of_forall (fun y => ?_))
    simp only [Function.comp_apply, spatialDensity_diagO, gradient_comp_isometry, map_sub, map_smul,
      rieszPotential_isometry, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  · intro t ht z
    have h := hf'.equation t ht (diagO O z)
    have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) :=
      KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
    have hD : fderiv ℝ (fun z => f t (diagO O z)) z =
        (fderiv ℝ (f t) (diagO O z)).comp
          ((diagO O : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d) := by
      have := ((hsl.differentiable (by simp) (diagO O z)).hasFDerivAt.comp z
        ((diagO O : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d).hasFDerivAt)
      exact this.fderiv
    refine h.congr_deriv ?_
    simp only [add_zero]
    rw [rieszFieldSmooth_diagO, hD, ContinuousLinearMap.comp_apply]
    congr 2
    simp [diagO_apply, map_smul]

end KineticRiesz.Impl.LaneH.Packet
