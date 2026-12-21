module
public import KineticRiesz.Ext.KRFluct.Paths
public import KineticRiesz.Impl.LaneE.CriterionSymm

/-! Exact label permutation invariance, including the breakdown event. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set SchwartzMap BesselPotentialSpace
open scoped NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct KineticRiesz.Impl.LaneE.Criterion
variable {d : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {q : ℝ}

theorem eta_perm (hq : (d:ℝ) < q) (f : ℝ → Phase d → ℝ) (N : ℕ)
    (t : Icc (0:ℝ) T) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    eta hq f N t (Z ∘ σ) = eta hq f N t Z := by
  unfold eta
  congr 1
  exact Equiv.sum_comp σ (fun i => atom hq (Z i) - mean hq (f t))

theorem configFluct_perm (f : ℝ → Phase d → ℝ) (N : ℕ) (t : ℝ)
    (Z : Config d N) (σ : Equiv.Perm (Fin N)) (φ : 𝓢(PhaseE d, ℂ)) :
    configFluct f N t (Z ∘ σ) φ = configFluct f N t Z φ := by
  unfold configFluct
  congr 1
  exact Equiv.sum_comp σ (fun i => φ (toE d (Z i)) - ∫ y, φ (toE d y) * (f t y : ℂ))

theorem empFluct_perm (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (N : ℕ)
    (Z : Config d N) (σ : Equiv.Perm (Fin N)) (t : Icc (0:ℝ) T) (φ : 𝓢(PhaseE d, ℂ)) :
    empFluct K f T N (Z ∘ σ) t φ = empFluct K f T N Z t φ := by
  classical
  have hF : ∀ Z : Config d N, ∀ σ : Equiv.Perm (Fin N),
      newtonField K (Z ∘ σ) = newtonField K Z ∘ σ :=
    pairField_equivariant ((N:ℝ)-1)⁻¹ K
  simp only [empFluct,survivesUniquelyOn_comp_perm_iff hF,
    particlePath_comp_perm hF T Z σ t]
  split
  · exact configFluct_perm f N t (particlePath (newtonField K) T Z t) σ φ
  · rfl

theorem eta_perm_of_pairing {f : ℝ → Phase d → ℝ}
    {ηN : (N : ℕ) → Icc (0:ℝ) T → Config d N → Hq d q}
    (hη : ∀ N t Z φ, ((ηN N t Z : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = configFluct f N t Z φ)
    (N : ℕ) (t : Icc (0:ℝ) T) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    ηN N t (Z ∘ σ) = ηN N t Z := by
  obtain ⟨ψ,hψ⟩ := exists_dense_schwartz d
  refine hq_eq_of_pairing ψ hψ _ _ (fun n => ?_)
  unfold KineticRiesz.Fluct.pairing
  rw [hη,hη,configFluct_perm]

theorem zeta_perm_of_pairing {f : ℝ → Phase d → ℝ}
    {ζN : (N : ℕ) → Config d N → C(Icc (0:ℝ) T, Hq d q)}
    (hζ : ∀ N Z t φ, ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ)
    (N : ℕ) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    ζN N (Z ∘ σ) = ζN N Z := by
  obtain ⟨ψ,hψ⟩ := exists_dense_schwartz d
  refine ContinuousMap.ext fun t => hq_eq_of_pairing ψ hψ _ _ (fun n => ?_)
  unfold KineticRiesz.Fluct.pairing
  rw [hζ,hζ,empFluct_perm]

#print axioms eta_perm
#print axioms eta_perm_of_pairing
#print axioms zeta_perm_of_pairing
end KineticRiesz.Pro.Fluct
