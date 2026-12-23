module

public import KineticRiesz.Impl.LaneG.FailEntPerm
public import KineticRiesz.LaneG.FailureLiouvilleI2
public import KineticRiesz.LaneG.FailureLawGen
public import KineticRiesz.Impl.LaneE.CriterionSymm

/-!
# th:failure (iv), node Fiv2 (part d3-4): the exact flow commutes with relabelling

Source: sec:jointentropy l.6447-6452 (the count of partitions at the central time transfers to
the endpoints: "Volume preservation transfers it to either endpoint").

* `isCFSolutionIcc_comp_perm`, `solvable_comp_perm_iff`: relabelling a solution of eq:ode on
  `[-h, h]` gives a solution;
* `exactFlowAt_comp_perm`: `exactFlowAt t (Z ∘ σ) = exactFlowAt t Z ∘ σ` for `t ∈ [-h, h]`
  (uniqueness from G's staged, proved `failure_I2_iface`);
* `injOn_exactFlowAt`: injective on the solvable set;
* `card_filter_comp_mem_image_le`, `comp_blkPerm_mem_image_iff`: the permutation count and the
  invariance under moving whole groups pass to images under injective relabelling-equivariant maps.

Reuse with provenance: E's staged `Criterion.pairField_comp_perm`, `noCollision_comp_perm`,
`hasDerivWithinAt_comp_perm` (Impl/LaneE/CriterionSymm); G's staged `failure_I2_iface`
(LaneG/FailureLiouvilleI2) and `exactFlowAt_spec` (LaneG/FailureLawGen).

Proof-internal helpers for th:failure; no frozen statement. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Finset KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

theorem odeField_comp_perm (s lam : ℝ) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    odeField s lam (Z ∘ σ) = odeField s lam Z ∘ σ :=
  pairField_comp_perm _ _ Z σ

theorem isCFSolutionIcc_comp_perm {F : Config d N → Config d N}
    (hF : ∀ Z (σ : Equiv.Perm (Fin N)), F (Z ∘ σ) = F Z ∘ σ) {a b : ℝ} {Z : Config d N}
    {x : ℝ → Config d N} (σ : Equiv.Perm (Fin N)) (h : IsCFSolutionIcc F a b Z x) :
    IsCFSolutionIcc F a b (Z ∘ σ) (fun u => x u ∘ σ) := by
  obtain ⟨h0, hnc, hd⟩ := h
  refine ⟨by simp [h0], fun t ht => (noCollision_comp_perm σ).2 (hnc t ht), fun t ht => ?_⟩
  rw [hF]
  exact hasDerivWithinAt_comp_perm σ (hd t ht)

theorem solvable_comp_perm_iff (s lam a b : ℝ) (σ : Equiv.Perm (Fin N)) (Z : Config d N) :
    (∃ x, IsCFSolutionIcc (odeField s lam) a b (Z ∘ σ) x) ↔
      ∃ x, IsCFSolutionIcc (odeField s lam) a b Z x := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ =>
    ⟨_, isCFSolutionIcc_comp_perm (odeField_comp_perm s lam) σ hx⟩⟩
  have := isCFSolutionIcc_comp_perm (odeField_comp_perm s lam) σ.symm hx
  exact ⟨fun u => x u ∘ σ.symm, by simpa [Function.comp_assoc] using this⟩

/-- Fiv2d3-4: relabelling commutes with the exact flow on `[-h, h]`. -/
theorem exactFlowAt_comp_perm {s lam h : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h) (σ : Equiv.Perm (Fin N))
    (Z : Config d N) :
    exactFlowAt (odeField s lam) (-h) h t (Z ∘ σ) =
      exactFlowAt (odeField s lam) (-h) h t Z ∘ σ := by
  obtain ⟨Φ, -, -, hagree, -⟩ := failure_I2_iface d N s lam h hs hlam hh
  by_cases hZ : ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x
  · have hZσ : ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h (Z ∘ σ) x :=
      (solvable_comp_perm_iff s lam (-h) h σ Z).2 hZ
    have h1 := hagree _ _ (exactFlowAt_spec hZσ) t ht
    have h2 := hagree _ _ (isCFSolutionIcc_comp_perm (odeField_comp_perm s lam) σ
      (exactFlowAt_spec hZ)) t ht
    exact h1.symm.trans h2
  · have hZσ : ¬ ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h (Z ∘ σ) x :=
      fun h' => hZ ((solvable_comp_perm_iff s lam (-h) h σ Z).1 h')
    simp only [exactFlowAt, hZ, hZσ, ↓reduceDIte]

theorem injOn_exactFlowAt {s lam h : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h) :
    InjOn (exactFlowAt (odeField s lam) (-h) h t)
      {Z : Config d N | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x} := by
  obtain ⟨Φ, -, -, hagree, hinj⟩ := failure_I2_iface d N s lam h hs hlam hh
  intro Z hZ Z' hZ' hEq
  refine (hinj t ht).1 hZ hZ' ?_
  exact (hagree _ _ (exactFlowAt_spec hZ) t ht).trans
    (hEq.trans (hagree _ _ (exactFlowAt_spec hZ') t ht).symm)

open Classical in
/-- The permutation count passes to images under injective relabelling-equivariant maps. -/
theorem card_filter_comp_mem_image_le {X : Type*} (g : (Fin N → X) → Fin N → X)
    {D S : Set (Fin N → X)} (hSD : S ⊆ D) (hD : ∀ (σ : Equiv.Perm (Fin N)) Y, Y ∈ D → Y ∘ σ ∈ D)
    (hinj : InjOn g D) (hg : ∀ (σ : Equiv.Perm (Fin N)) Y, Y ∈ D → g (Y ∘ σ) = g Y ∘ σ) {G : ℕ}
    (hG : ∀ Y, #{σ : Equiv.Perm (Fin N) | Y ∘ σ ∈ S} ≤ G) (Z : Fin N → X) :
    #{σ : Equiv.Perm (Fin N) | Z ∘ σ ∈ g '' S} ≤ G := by
  by_cases h : ∃ σ₀ : Equiv.Perm (Fin N), Z ∘ σ₀ ∈ g '' S
  · obtain ⟨σ₀, Y₀, hY₀, hgY₀⟩ := h
    refine le_trans ?_ (hG Y₀)
    refine Finset.card_le_card_of_injOn (fun σ => σ₀⁻¹ * σ) ?_ ?_
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨Y, hY, hgY⟩ := hσ.2
      have hZ : Z ∘ σ = (Z ∘ σ₀) ∘ (σ₀⁻¹ * σ) := by
        funext a; simp
      rw [← hgY₀, ← hg _ _ (hSD hY₀)] at hZ
      have := hinj (hD _ _ (hSD hY₀)) (hSD hY) (hZ.symm.trans hgY.symm)
      rw [this]; exact hY
    · intro σ _ σ' _ hσσ
      exact mul_left_cancel hσσ
  · push Not at h
    have : ({σ : Equiv.Perm (Fin N) | Z ∘ σ ∈ g '' S} : Finset _) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact h σ
    rw [this]; exact Nat.zero_le _

/-- Invariance under moving whole groups passes to images under relabelling-equivariant maps. -/
theorem comp_blkPerm_mem_image_iff {X : Type*} {m n : ℕ} (g : (Fin (m * n) → X) → Fin (m * n) → X)
    {S : Set (Fin (m * n) → X)}
    (hg : ∀ (σ : Equiv.Perm (Fin (m * n))) Y, Y ∈ S → g (Y ∘ σ) = g Y ∘ σ)
    (hS : ∀ (τ : Equiv.Perm (Fin n)) Y, Y ∘ blkPerm τ ∈ S ↔ Y ∈ S)
    (τ : Equiv.Perm (Fin n)) (Z : Fin (m * n) → X) :
    Z ∘ blkPerm τ ∈ g '' S ↔ Z ∈ g '' S := by
  have himp : ∀ (τ : Equiv.Perm (Fin n)) Z, Z ∈ g '' S → Z ∘ blkPerm τ ∈ g '' S := by
    rintro τ _ ⟨Y, hY, rfl⟩
    exact ⟨Y ∘ blkPerm τ, (hS τ Y).2 hY, hg _ _ hY⟩
  refine ⟨fun hZ => ?_, himp τ Z⟩
  have := himp τ⁻¹ _ hZ
  have he : (Z ∘ blkPerm τ) ∘ blkPerm τ⁻¹ = Z := by
    funext a
    simp only [Function.comp_apply]
    congr 1
    simpa [blkPerm] using finProdFinEquiv.apply_symm_apply a
  rwa [he] at this

end KineticRiesz.Impl.LaneG.FailEnt
