module

public import KineticRiesz.Impl.LaneE.X5aMoll
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# lem:est LE-3a, part 1: rotations of smooth solutions (l.3970-3973)

"The density and field are invariant and equivariant, respectively." For the plane rotations `O_α`, the spatial density
of `g ∘ O_α` is `ρ ∘ O_α`, its gradient is `O_α⁻¹ (∇ρ ∘ O_α)`, and `F[g ∘ O_α] = O_α⁻¹ (F[g] ∘ O_α)`. Hence for
rotation-invariant data `f₀`, `t ↦ f t ∘ O_α` is again a smooth solution (`isSmoothRieszSol_rot`); lem:local's
uniqueness then makes `f t` invariant (LemEstAngMom). Template: A's `LocalUniq.isSmoothRieszSol_rev` (velocity flip).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneA.LemEst

open Set MeasureTheory
open KineticRiesz KineticRiesz.Impl.LaneE.X5a

variable {d : ℕ}

/-- `O_α` acting on phase space as a linear isometry equivalence. -/
noncomputable def phRot (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) : Phase d ≃ₗᵢ[ℝ] Phase d where
  toLinearEquiv := (rotLIE q hq α).toLinearEquiv.prodCongr (rotLIE q hq α).toLinearEquiv
  norm_map' := fun z => by
    simp only [Prod.norm_def, LinearEquiv.prodCongr_apply]
    exact congrArg₂ max ((rotLIE q hq α).norm_map z.1) ((rotLIE q hq α).norm_map z.2)

theorem phRot_apply (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z : Phase d) :
    phRot q hq α z = phaseRotation q hq α z := rfl

theorem rotLIE_apply (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    rotLIE q hq α x = planeRotation q hq α x := rfl

theorem rotLIE_symm_apply (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    (rotLIE q hq α).symm x = planeRotation q hq (-α) x := rfl

theorem integral_comp_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) (hq : 2 * q ≤ d)
    (α : Fin q → ℝ) (g : Pos d → E) :
    ∫ y, g (planeRotation q hq α y) = ∫ y, g y :=
  (rotLIE q hq α).measurePreserving.integral_comp
    (rotLIE q hq α).toHomeomorph.measurableEmbedding g

theorem integrable_comp_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) (hq : 2 * q ≤ d)
    (α : Fin q → ℝ) {g : Pos d → E} (hg : Integrable g) :
    Integrable (fun y => g (planeRotation q hq α y)) :=
  ((rotLIE q hq α).measurePreserving.integrable_comp_emb
    (rotLIE q hq α).toHomeomorph.measurableEmbedding).2 hg

theorem spatialDensity_rot (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (g : Phase d → ℝ) (x : Pos d) :
    spatialDensity (fun z => g (phaseRotation q hq α z)) x =
      spatialDensity g (planeRotation q hq α x) := by
  simp only [spatialDensity, phaseRotation]
  exact integral_comp_rot q hq α (fun v => g (planeRotation q hq α x, v))

theorem toDual_symm_comp_lie (L : Pos d ≃ₗᵢ[ℝ] Pos d) (φ : Pos d →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ (Pos d)).symm (φ.comp (L : Pos d →L[ℝ] Pos d)) =
      L.symm ((InnerProductSpace.toDual ℝ (Pos d)).symm φ) := by
  refine ext_inner_right ℝ (fun u => ?_)
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  rw [← L.inner_map_map, LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  rfl

theorem gradient_comp_rot (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (φ : Pos d → ℝ) (w : Pos d) :
    gradient (fun x => φ (planeRotation q hq α x)) w =
      planeRotation q hq (-α) (gradient φ (planeRotation q hq α w)) := by
  have h := (rotLIE q hq α).toContinuousLinearEquiv.comp_right_fderiv (f := φ) (x := w)
  simp only [gradient]
  have e : (fun x => φ (planeRotation q hq α x)) = φ ∘ (rotLIE q hq α).toContinuousLinearEquiv := rfl
  rw [e, h]
  exact toDual_symm_comp_lie (rotLIE q hq α) _

theorem rieszPotential_rot (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (y : Pos d) :
    rieszPotential s (planeRotation q hq α y) = rieszPotential s y := by
  simp only [rieszPotential, LaneF.norm_planeRotation]

/-- Equivariance of the smooth field: `F[g ∘ O_α] = O_α⁻¹ (F[g] ∘ O_α)`. -/
theorem rieszFieldSmooth_rot (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (g : Phase d → ℝ)
    (x : Pos d) :
    rieszFieldSmooth s (fun z => g (phaseRotation q hq α z)) x =
      planeRotation q hq (-α) (rieszFieldSmooth s g (planeRotation q hq α x)) := by
  have hρ : spatialDensity (fun z => g (phaseRotation q hq α z)) =
      fun x => spatialDensity g (planeRotation q hq α x) := funext (spatialDensity_rot q hq α g)
  simp only [rieszFieldSmooth, hρ, gradient_comp_rot]
  have e : ∀ y, planeRotation q hq α (x - y) = planeRotation q hq α x - planeRotation q hq α y := fun y =>
    (rotLIE q hq α).map_sub x y
  calc -∫ y, rieszPotential s y • planeRotation q hq (-α)
          (gradient (spatialDensity g) (planeRotation q hq α (x - y)))
      = -∫ y, rotLIE q hq (-α) (rieszPotential s (planeRotation q hq α y) •
          gradient (spatialDensity g) (planeRotation q hq α x - planeRotation q hq α y)) := by
        congr 1; refine integral_congr_ae (ae_of_all _ (fun y => ?_))
        simp only [LinearIsometryEquiv.map_smul, rotLIE_apply, rieszPotential_rot, e]
    _ = -rotLIE q hq (-α) (∫ y, rieszPotential s (planeRotation q hq α y) •
          gradient (spatialDensity g) (planeRotation q hq α x - planeRotation q hq α y)) := by
        congr 1
        exact (rotLIE q hq (-α)).toLinearIsometry.integral_comp_comm _
    _ = -rotLIE q hq (-α) (∫ y, rieszPotential s y •
          gradient (spatialDensity g) (planeRotation q hq α x - y)) := by
        rw [integral_comp_rot q hq α (fun y => rieszPotential s y • gradient (spatialDensity g)
          (planeRotation q hq α x - y))]
    _ = _ := by rw [← map_neg, rotLIE_apply]

/-- **LE-3a(1).** For invariant data, rotating a smooth solution gives a smooth solution. -/
theorem isSmoothRieszSol_rot {s κ a b : ℝ} {q : ℕ} {hq : 2 * q ≤ d} (α : Fin q → ℝ)
    {f₀ : Phase d → ℝ} (hinv : ∀ z, f₀ (phaseRotation q hq α z) = f₀ z) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) :
    IsSmoothRieszSol s κ f₀ a b (fun t z => f t (phaseRotation q hq α z)) := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  set L := phRot q hq α with hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × Phase d => (p.1, L p.2)) :=
      contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
    exact hf'.smooth.comp hg.contDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  · funext z
    show f 0 (phaseRotation q hq α z) = f₀ z
    rw [hf'.initial, hinv]
  · intro k M
    obtain ⟨C, hC⟩ := hf'.decay k M
    refine ⟨C, fun t ht z j hj => ?_⟩
    have e := LinearIsometryEquiv.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) L (f t) z j
    have e' : (fun z => f t (phaseRotation q hq α z)) = f t ∘ L := rfl
    rw [e', e]
    have := hC t ht (L z) j hj
    rwa [LinearIsometryEquiv.norm_map] at this
  · intro t ht x
    have := integrable_comp_rot q hq α (hf'.density_integrable t ht (planeRotation q hq α x))
    simpa [phaseRotation] using this
  · intro t ht x
    have h1 := integrable_comp_rot q hq α (hf'.force_integrable t ht (planeRotation q hq α x))
    have h2 := ((rotLIE q hq (-α)).toContinuousLinearEquiv : Pos d →L[ℝ] Pos d).integrable_comp h1
    refine h2.congr (ae_of_all _ (fun y => ?_))
    have hρ : spatialDensity (fun z => f t (phaseRotation q hq α z)) =
        fun x => spatialDensity (f t) (planeRotation q hq α x) := funext (spatialDensity_rot q hq α (f t))
    simp only [hρ, gradient_comp_rot, rieszPotential_rot]
    change rotLIE q hq (-α) _ = _
    rw [LinearIsometryEquiv.map_smul, rotLIE_apply,
      show planeRotation q hq α (x - y) = planeRotation q hq α x - planeRotation q hq α y from
      (rotLIE q hq α).map_sub x y]
  · intro t ht z
    have h := hf'.equation t ht (phaseRotation q hq α z)
    have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) :=
      KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
    have hD : fderiv ℝ (fun z => f t (phaseRotation q hq α z)) z =
        (fderiv ℝ (f t) (L z)).comp (L : Phase d →L[ℝ] Phase d) := by
      have := ((hsl.differentiable (by simp) (L z)).hasFDerivAt.comp z
        (L : Phase d →L[ℝ] Phase d).hasFDerivAt)
      exact this.fderiv
    have hRR : ∀ x : Pos d, planeRotation q hq α (planeRotation q hq (-α) x) = x := fun x => by
      simpa using planeRotation_neg_apply q hq (-α) x
    have hv : (L : Phase d →L[ℝ] Phase d)
        (z.2, κ • planeRotation q hq (-α) (rieszFieldSmooth s (f t) (planeRotation q hq α z.1))) =
        ((phaseRotation q hq α z).2, κ • rieszFieldSmooth s (f t) (phaseRotation q hq α z).1) := by
      change phaseRotation q hq α
        (z.2, κ • planeRotation q hq (-α) (rieszFieldSmooth s (f t) (planeRotation q hq α z.1))) = _
      refine Prod.ext rfl ?_
      show planeRotation q hq α (κ • planeRotation q hq (-α) _) = _
      rw [← rotLIE_apply, LinearIsometryEquiv.map_smul, rotLIE_apply, hRR]
      rfl
    refine h.congr_deriv ?_
    simp only [add_zero]
    rw [hD, ContinuousLinearMap.comp_apply, rieszFieldSmooth_rot, hv]
    rfl

end KineticRiesz.Impl.LaneA.LemEst
