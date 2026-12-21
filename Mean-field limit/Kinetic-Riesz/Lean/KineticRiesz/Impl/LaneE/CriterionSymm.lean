module

public import KineticRiesz.Shared.Particles
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# prop:criterion, #symmetry-preserved (l.1049, SOURCE_GAP in B's packet)

Permutation equivariance of `pairField`, of collision-free solutions and of `particlePath`;
hence `lawAt` of a symmetric initial law is symmetric. Consumed by conjunct C4 (eq:TV).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

theorem pairField_comp_perm (c : ℝ) (K : Pos d → Pos d) (Z : Config d N)
    (σ : Equiv.Perm (Fin N)) : pairField c K (Z ∘ σ) = pairField c K Z ∘ σ := by
  funext i
  simp only [pairField, Function.comp_apply]
  congr 2
  refine Finset.sum_equiv σ (fun j => ?_) (fun j _ => rfl)
  simp

theorem noCollision_comp_perm {Z : Config d N} (σ : Equiv.Perm (Fin N)) :
    NoCollision (Z ∘ σ) ↔ NoCollision Z := by
  constructor
  · intro h i j hij
    have := h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    simpa using this
  · intro h i j hij
    exact h (σ i) (σ j) (σ.injective.ne hij)

theorem hasDerivWithinAt_comp_perm {z : ℝ → Config d N} {z' : Config d N} {s : Set ℝ} {t : ℝ}
    (σ : Equiv.Perm (Fin N)) (h : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun u => z u ∘ σ) (z' ∘ σ) s t := by
  rw [hasDerivWithinAt_pi] at h ⊢
  intro i
  exact h (σ i)

variable {F : Config d N → Config d N}

theorem isCFSolution_comp_perm (hF : ∀ Z (σ : Equiv.Perm (Fin N)), F (Z ∘ σ) = F Z ∘ σ)
    {T : ℝ} {Z₀ : Config d N} {z : ℝ → Config d N} (σ : Equiv.Perm (Fin N))
    (h : IsCFSolution F T Z₀ z) : IsCFSolution F T (Z₀ ∘ σ) (fun u => z u ∘ σ) := by
  obtain ⟨h0, hnc, hd⟩ := h
  refine ⟨by simp [h0], fun t ht => (noCollision_comp_perm σ).2 (hnc t ht), fun t ht => ?_⟩
  rw [hF]
  exact hasDerivWithinAt_comp_perm σ (hd t ht)

theorem survivesUniquelyOn_comp_perm (hF : ∀ Z (σ : Equiv.Perm (Fin N)), F (Z ∘ σ) = F Z ∘ σ)
    {T : ℝ} {Z₀ : Config d N} (σ : Equiv.Perm (Fin N)) (h : SurvivesUniquelyOn F T Z₀) :
    SurvivesUniquelyOn F T (Z₀ ∘ σ) := by
  obtain ⟨z, hz, hu⟩ := h
  refine ⟨fun u => z u ∘ σ, isCFSolution_comp_perm hF σ hz, fun z' hz' t ht => ?_⟩
  have h2 : IsCFSolution F T Z₀ (fun u => z' u ∘ σ.symm) := by
    have := isCFSolution_comp_perm hF σ.symm hz'
    simpa [Function.comp_assoc] using this
  have := hu _ h2 ht
  show z t ∘ σ = z' t
  rw [this]
  funext i; simp

theorem survivesUniquelyOn_comp_perm_iff
    (hF : ∀ Z (σ : Equiv.Perm (Fin N)), F (Z ∘ σ) = F Z ∘ σ)
    {T : ℝ} {Z₀ : Config d N} (σ : Equiv.Perm (Fin N)) :
    SurvivesUniquelyOn F T (Z₀ ∘ σ) ↔ SurvivesUniquelyOn F T Z₀ := by
  refine ⟨fun h => ?_, survivesUniquelyOn_comp_perm hF σ⟩
  have := survivesUniquelyOn_comp_perm hF σ.symm h
  simpa [Function.comp_assoc] using this

theorem particlePath_comp_perm (hF : ∀ Z (σ : Equiv.Perm (Fin N)), F (Z ∘ σ) = F Z ∘ σ)
    (T : ℝ) (Z₀ : Config d N) (σ : Equiv.Perm (Fin N)) (t : Icc (0 : ℝ) T) :
    particlePath F T (Z₀ ∘ σ) t = particlePath F T Z₀ t ∘ σ := by
  classical
  by_cases h : SurvivesUniquelyOn F T Z₀
  · have h' := survivesUniquelyOn_comp_perm hF σ h
    simp only [particlePath, dif_pos h, dif_pos h']
    have hs := Classical.choose_spec h
    have hs' := Classical.choose_spec h'
    exact (hs'.2 _ (isCFSolution_comp_perm hF σ hs.1) t.2)
  · have h' : ¬ SurvivesUniquelyOn F T (Z₀ ∘ σ) := by
      rwa [survivesUniquelyOn_comp_perm_iff hF σ]
    simp only [particlePath, dif_neg h, dif_neg h']
    rfl

/-- Symmetry is preserved by the dynamics (l.1049). -/
theorem lawAt_isSymmetric (hF : ∀ Z (σ : Equiv.Perm (Fin N)), F (Z ∘ σ) = F Z ∘ σ)
    (T : ℝ) {Q : Measure (Config d N)} (hQ : IsSymmetric Q) (t : Icc (0 : ℝ) T)
    (hm : AEMeasurable (fun Z => particlePath F T Z t) Q) : IsSymmetric (lawAt F T Q t) := by
  intro σ
  have hσ : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  unfold lawAt
  rw [AEMeasurable.map_map_of_aemeasurable hσ.aemeasurable hm]
  have hfun : (fun Z : Config d N => Z ∘ σ) ∘ (fun Z => particlePath F T Z t) =
      (fun Z => particlePath F T Z t) ∘ (fun Z : Config d N => Z ∘ σ) := by
    funext Z; simp [particlePath_comp_perm hF]
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by rwa [hQ σ]) hσ.aemeasurable, hQ σ]

theorem pairField_equivariant (c : ℝ) (K : Pos d → Pos d) :
    ∀ Z (σ : Equiv.Perm (Fin N)), pairField c K (Z ∘ σ) = pairField c K Z ∘ σ :=
  fun Z σ => pairField_comp_perm c K Z σ

end KineticRiesz.Impl.LaneE.Criterion
