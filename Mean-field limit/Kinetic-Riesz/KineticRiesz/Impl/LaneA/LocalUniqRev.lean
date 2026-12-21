module

public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A, L8 (lem:local uniqueness): time reversal

With the velocity flip `R (x, v) = (x, -v)`, `t ↦ f (-t) ∘ R` is a solution on `[-b, -a]` with
data `f₀ ∘ R` whenever `f` is a solution on `[a, b]` with data `f₀`. The density, hence the field,
is unchanged by the flip.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory

variable {d : ℕ}

/-- The velocity flip `(x, v) ↦ (x, -v)`. -/
@[expose] noncomputable def vflip : Phase d ≃ₗᵢ[ℝ] Phase d where
  toLinearEquiv := (LinearEquiv.refl ℝ (Pos d)).prodCongr (LinearEquiv.neg ℝ)
  norm_map' := fun z => by simp [Prod.norm_def]

theorem vflip_apply (z : Phase d) : vflip z = (z.1, -z.2) := rfl

theorem vflip_vflip (z : Phase d) : vflip (vflip z) = z := by
  simp [vflip_apply]

theorem spatialDensity_vflip (φ : Phase d → ℝ) :
    spatialDensity (fun z => φ (vflip z)) = spatialDensity φ := by
  funext x
  simp only [spatialDensity, vflip_apply]
  exact integral_neg_eq_self (fun v => φ (x, v)) volume

theorem rieszFieldSmooth_vflip (s : ℝ) (φ : Phase d → ℝ) :
    rieszFieldSmooth s (fun z => φ (vflip z)) = rieszFieldSmooth s φ := by
  funext x
  simp only [rieszFieldSmooth, spatialDensity_vflip]

/-- Time reversal of a smooth solution. -/
theorem isSmoothRieszSol_rev {s κ a b : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) :
    IsSmoothRieszSol s κ (fun z => f₀ (vflip z)) (-b) (-a) (fun t z => f (-t) (vflip z)) := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  have hmem : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × Phase d => (-p.1, (vflip : Phase d ≃ₗᵢ[ℝ] Phase d) p.2)) :=
      (contDiff_neg.comp contDiff_fst).prodMk
        ((vflip : Phase d ≃ₗᵢ[ℝ] Phase d).contDiff.comp contDiff_snd)
    have := hf'.smooth.comp hg.contDiffOn (fun p (hp : p ∈ Icc (-b) (-a) ×ˢ (univ : Set (Phase d))) => (show (-p.1, vflip p.2) ∈
      Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hmem p.1 hp.1, mem_univ _⟩))
    exact this
  · funext z
    simp only [neg_zero]
    rw [hf'.initial]
  · intro k L
    obtain ⟨C, hC⟩ := hf'.decay k L
    refine ⟨C, fun t ht z j hj => ?_⟩
    have e := LinearIsometryEquiv.norm_iteratedFDeriv_comp_right (𝕜 := ℝ)
      (vflip : Phase d ≃ₗᵢ[ℝ] Phase d) (f (-t)) z j
    have e' : (fun z => f (-t) (vflip z)) = f (-t) ∘ (vflip : Phase d ≃ₗᵢ[ℝ] Phase d) := rfl
    rw [e', e]
    have := hC (-t) (hmem t ht) (vflip z) j hj
    rwa [LinearIsometryEquiv.norm_map] at this
  · intro t ht x
    have := (hf'.density_integrable (-t) (hmem t ht) x).comp_neg
    simpa [vflip_apply] using this
  · intro t ht x
    rw [spatialDensity_vflip]
    exact hf'.force_integrable (-t) (hmem t ht) x
  · intro t ht z
    have h := hf'.equation (-t) (hmem t ht) (vflip z)
    have hneg : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Icc (-b) (-a)) t :=
      (hasDerivAt_neg t).hasDerivWithinAt
    have hc := h.comp t hneg (fun u hu => hmem u hu)
    have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f (-t)) :=
      KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice (hmem t ht) hf'.smooth
    have hD : fderiv ℝ (fun z => f (-t) (vflip z)) z =
        (fderiv ℝ (f (-t)) (vflip z)).comp
          ((vflip : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d) := by
      have := ((hsl.differentiable (by simp) (vflip z)).hasFDerivAt.comp z
        ((vflip : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d).hasFDerivAt)
      exact this.fderiv
    refine hc.congr_deriv ?_
    simp only [add_zero]
    rw [rieszFieldSmooth_vflip, hD, ContinuousLinearMap.comp_apply]
    have hv : ((vflip : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d)
        (z.2, κ • rieszFieldSmooth s (f (-t)) z.1) =
        -((vflip z).2, κ • rieszFieldSmooth s (f (-t)) (vflip z).1) := by
      simp [vflip_apply]
    rw [hv, map_neg]
    ring

end KineticRiesz.LaneA.LocalUniq
