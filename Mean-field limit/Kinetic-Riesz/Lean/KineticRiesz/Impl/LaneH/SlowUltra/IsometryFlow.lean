module

public import KineticRiesz.Impl.LaneA.LemEstRot
public import KineticRiesz.Impl.LaneD.LocalContBasic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open Set MeasureTheory KineticRiesz
open KineticRiesz.Impl.LaneA.LemEst

variable {d : ℕ}

def phaseIso (A : Pos d ≃ₗᵢ[ℝ] Pos d) : Phase d ≃ₗᵢ[ℝ] Phase d where
  toLinearEquiv := A.toLinearEquiv.prodCongr A.toLinearEquiv
  norm_map' := fun z => by
    simp only [Prod.norm_def, LinearEquiv.prodCongr_apply]
    exact congrArg₂ max (A.norm_map z.1) (A.norm_map z.2)

theorem phaseIso_apply (A : Pos d ≃ₗᵢ[ℝ] Pos d) (z : Phase d) : phaseIso A z = (A z.1,A z.2) :=
  rfl

theorem spatialDensity_comp_iso (A : Pos d ≃ₗᵢ[ℝ] Pos d) (g : Phase d → ℝ) :
    spatialDensity (fun z => g (phaseIso A z)) = fun x => spatialDensity g (A x) := by
  funext x
  simp only [spatialDensity, phaseIso_apply]
  exact A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding (fun v => g (A x,v))

theorem gradient_comp_iso (A : Pos d ≃ₗᵢ[ℝ] Pos d) (φ : Pos d → ℝ) (x : Pos d) :
    gradient (fun y => φ (A y)) x = A.symm (gradient φ (A x)) := by
  have h := A.toContinuousLinearEquiv.comp_right_fderiv (f := φ) (x := x)
  simp only [gradient]
  have he : (fun y => φ (A y)) = φ ∘ A.toContinuousLinearEquiv := rfl
  rw [he,h]
  exact toDual_symm_comp_lie A _

theorem potential_iso (A : Pos d ≃ₗᵢ[ℝ] Pos d) (s : ℝ) (x : Pos d) :
    rieszPotential s (A x) = rieszPotential s x := by
  simp only [rieszPotential,A.norm_map]

theorem field_iso (A : Pos d ≃ₗᵢ[ℝ] Pos d) (s : ℝ) (g : Phase d → ℝ) (x : Pos d) :
    rieszFieldSmooth s (fun z => g (phaseIso A z)) x = A.symm (rieszFieldSmooth s g (A x)) := by
  simp only [rieszFieldSmooth,spatialDensity_comp_iso,gradient_comp_iso]
  calc
    _ = -∫ y, A.symm (rieszPotential s (A y) •
          gradient (spatialDensity g) (A x - A y)) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ (fun y => ?_))
        change rieszPotential s y • A.symm (gradient (spatialDensity g) (A (x - y))) =
          A.symm (rieszPotential s (A y) • gradient (spatialDensity g) (A x - A y))
        rw [A.symm.map_smul,potential_iso,A.map_sub]
    _ = -A.symm (∫ y, rieszPotential s (A y) • gradient (spatialDensity g) (A x - A y)) := by
        congr 1
        exact A.symm.toLinearIsometry.integral_comp_comm _
    _ = _ := by
        rw [A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
          (fun y => rieszPotential s y • gradient (spatialDensity g) (A x - y))]
        symm
        exact A.symm.toLinearEquiv.map_neg _

/-- Exact covariance under an orthogonal coordinate swap, with transformed
initial data. This is the second branch of the packet-law time comparison. -/
theorem smoothSol_iso (A : Pos d ≃ₗᵢ[ℝ] Pos d)
    {s κ a b : ℝ} {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ g a b f) :
    IsSmoothRieszSol s κ (fun z => g (phaseIso A z)) a b (fun t z => f t (phaseIso A z)) := by
  have hF : IsSmoothRieszSolExt s κ (fun _ _ => 0) g a b f := hf
  let L := phaseIso A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × Phase d => (p.1,L p.2)) :=
      contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
    exact hF.smooth.comp hc.contDiffOn (fun p hp => ⟨hp.1,mem_univ _⟩)
  · funext z
    exact congrFun hF.initial (L z)
  · intro k M
    obtain ⟨C,hC⟩ := hF.decay k M
    refine ⟨C, fun t ht z j hj => ?_⟩
    change ‖z‖ ^ M * ‖iteratedFDeriv ℝ j (f t ∘ L) z‖ ≤ C
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, ← L.norm_map z]
    exact hC t ht (L z) j hj
  · intro t ht x
    exact (A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding).2
      (hF.density_integrable t ht (A x))
  · intro t ht x
    have h1 := (A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding).2
      (hF.force_integrable t ht (A x))
    have h2 := (A.symm.toContinuousLinearEquiv : Pos d →L[ℝ] Pos d).integrable_comp h1
    refine h2.congr (ae_of_all _ fun y => ?_)
    simp only [spatialDensity_comp_iso,gradient_comp_iso]
    change A.symm (rieszPotential s (A y) • gradient (spatialDensity (f t)) (A x - A y)) = _
    rw [A.symm.map_smul,potential_iso,A.map_sub]
  · intro t ht z
    have h := hF.equation t ht (L z)
    have hsl := KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hF.smooth
    have hD : fderiv ℝ (fun z => f t (L z)) z =
        (fderiv ℝ (f t) (L z)).comp (L : Phase d →L[ℝ] Phase d) := by
      have := ((hsl.differentiable (by simp) (L z)).hasFDerivAt.comp z
        (L : Phase d →L[ℝ] Phase d).hasFDerivAt)
      exact this.fderiv
    have hv : L (z.2,κ • A.symm (rieszFieldSmooth s (f t) (A z.1))) =
        ((L z).2,κ • rieszFieldSmooth s (f t) (L z).1) := by
      simp only [L,phaseIso_apply,LinearIsometryEquiv.map_smul,A.apply_symm_apply]
    refine h.congr_deriv ?_
    simp only [add_zero]
    rw [hD, ContinuousLinearMap.comp_apply, field_iso]
    change -(fderiv ℝ (f t) (L z)) ((L z).2, κ • rieszFieldSmooth s (f t) (L z).1) =
      -(fderiv ℝ (f t) (L z)) (L (z.2,κ • A.symm (rieszFieldSmooth s (f t) (A z.1))))
    rw [hv]

end KineticRiesz.Impl.LaneH.SlowUltra
