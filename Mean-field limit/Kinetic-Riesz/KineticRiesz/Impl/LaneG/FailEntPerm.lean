module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# th:failure (iv), node Fiv2 (part d3-1): label permutations and partitions into groups (lane F)

Source: sec:jointentropy, l.6443-6452 ("Different partitions have disjoint supports at the central
time ... There are `M_N = N!/(n!(m!)^n)` partitions").

Labels `Fin (m * n)` are grouped by `grpIdx j = (finProdFinEquiv.symm j).2` (the convention of G's
`grpConfig` and of `grpBlocks`).

* `card_filter_comp_mem_le`: if on `S` the group partition is read off from a symmetric relation
  between the labels' values, at most `(n * m ^ m) ^ n` permutations keep a configuration in `S`
  (a crude form of `n! (m!)^n`; the difference is `exp(O(N))`, which the source's `O(N)` absorbs);
* `blkPerm`: the permutation moving whole groups;
* `exists_reps`: if `T` is invariant under moving whole groups, then `n! · #R ≤ (m n)!` for a set
  `R` of representatives of the sets `{Z | Z ∘ σ⁻¹ ∈ T}`.

Proof-internal helpers for th:failure; no frozen statement. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Finset Equiv

/-- Group index of a label. -/
@[expose] def grpIdx {m n : ℕ} (j : Fin (m * n)) : Fin n := (finProdFinEquiv.symm j).2

/-- Permutations preserving the partition into groups. -/
theorem card_filter_grpPreserving_le {m n : ℕ} (hm : 0 < m) :
    #{σ : Perm (Fin (m * n)) | ∀ a b, grpIdx (σ a) = grpIdx (σ b) ↔ grpIdx a = grpIdx b} ≤
      (n * m ^ m) ^ n := by
  classical
  set e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let f : Perm (Fin (m * n)) → Fin n → Fin n × (Fin m → Fin m) := fun σ i =>
    ((e.symm (σ (e (⟨0, hm⟩, i)))).2, fun a => (e.symm (σ (e (a, i)))).1)
  have hcard : Fintype.card (Fin n → Fin n × (Fin m → Fin m)) = (n * m ^ m) ^ n := by
    simp [Fintype.card_prod]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro σ hσ σ' hσ' hff
  rw [Finset.mem_coe, Finset.mem_filter] at hσ hσ'
  replace hσ := hσ.2
  replace hσ' := hσ'.2
  ext1 j
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective j
  have h1 := congrFun hff i
  simp only [f, Prod.mk.injEq] at h1
  obtain ⟨h1a, h1b⟩ := h1
  have hb := congrFun h1b a
  have hg : ∀ τ : Perm (Fin (m * n)), (∀ a b, grpIdx (τ a) = grpIdx (τ b) ↔ grpIdx a = grpIdx b) →
      (e.symm (τ (e (a, i)))).2 = (e.symm (τ (e (⟨0, hm⟩, i)))).2 := fun τ hτ =>
    (hτ (e (a, i)) (e (⟨0, hm⟩, i))).2 (by simp [grpIdx, e])
  apply e.symm.injective
  refine Prod.ext hb ?_
  rw [hg σ hσ, hg σ' hσ', h1a]

open Classical in
/-- If on `S` the partition into groups is given by a symmetric relation `r` between label values,
at most `(n * m ^ m) ^ n` permutations keep any configuration in `S`. -/
theorem card_filter_comp_mem_le {X : Type*} {m n : ℕ} (hm : 0 < m) (r : X → X → Prop)
    {S : Set (Fin (m * n) → X)} (hS : ∀ Z ∈ S, ∀ a b, grpIdx a = grpIdx b ↔ r (Z a) (Z b))
    (Z : Fin (m * n) → X) :
    #{σ : Perm (Fin (m * n)) | Z ∘ σ ∈ S} ≤ (n * m ^ m) ^ n := by
  classical
  by_cases h : ∃ σ₀ : Perm (Fin (m * n)), Z ∘ σ₀ ∈ S
  · obtain ⟨σ₀, hσ₀⟩ := h
    refine le_trans ?_ (card_filter_grpPreserving_le (n := n) hm)
    refine Finset.card_le_card_of_injOn (fun σ => σ₀⁻¹ * σ) ?_ ?_
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, fun a b => ?_⟩
      replace hσ := hσ.2
      have hY := hS _ hσ₀
      have hYσ := hS _ hσ
      rw [hYσ a b, hY]
      simp [Perm.mul_apply, Function.comp]
    · intro σ _ σ' _ hσσ
      exact mul_left_cancel hσσ
  · push Not at h
    have : ({σ : Perm (Fin (m * n)) | Z ∘ σ ∈ S} : Finset _) = ∅ := by
      ext σ; simp [h σ]
    rw [this]; exact Nat.zero_le _

/-- Moving whole groups: `blkPerm τ (a, i) = (a, τ i)`. -/
@[expose] def blkPerm {m n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (m * n)) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) τ)).trans finProdFinEquiv

theorem blkPerm_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (blkPerm (m := m) (n := n)) := by
  intro τ τ' h
  ext i
  have := congrArg (fun σ : Perm (Fin (m * n)) => finProdFinEquiv.symm (σ (finProdFinEquiv
    ((⟨0, hm⟩ : Fin m), i)))) h
  simp only [blkPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq] at this
  exact congrArg Fin.val (congrArg Prod.snd this)

/-- Representatives of the label-forgetting images of a set invariant under moving whole groups:
`n! · #R ≤ (m n)!`. -/
theorem exists_reps {X : Type*} {m n : ℕ} (hm : 0 < m) {T : Set (Fin (m * n) → X)}
    (hT : ∀ (τ : Perm (Fin n)) (Z : Fin (m * n) → X), Z ∘ blkPerm τ ∈ T ↔ Z ∈ T) :
    ∃ R : Finset (Perm (Fin (m * n))), Nat.factorial n * #R ≤ Nat.factorial (m * n) ∧
      ∀ σ : Perm (Fin (m * n)), ∃ ρ ∈ R,
        (fun Z : Fin (m * n) → X => Z ∘ σ.symm) ⁻¹' T =
          (fun Z : Fin (m * n) → X => Z ∘ ρ.symm) ⁻¹' T := by
  classical
  let F : Perm (Fin (m * n)) → Set (Fin (m * n) → X) := fun σ => (fun Z => Z ∘ σ.symm) ⁻¹' T
  let rep : Set (Fin (m * n) → X) → Perm (Fin (m * n)) := fun V =>
    if hV : ∃ ρ, F ρ = V then Classical.choose hV else 1
  have hrep : ∀ σ, F (rep (F σ)) = F σ := fun σ => by
    have hV : ∃ ρ, F ρ = F σ := ⟨σ, rfl⟩
    simp only [rep, hV, ↓reduceDIte]
    exact Classical.choose_spec hV
  have hF : ∀ (τ : Perm (Fin n)) σ, F (blkPerm τ * σ) = F σ := fun τ σ => by
    ext Z
    change Z ∘ ⇑(Equiv.symm (blkPerm (m := m) τ * σ : Perm (Fin (m * n)))) ∈ T ↔ Z ∘ ⇑σ.symm ∈ T
    have : Z ∘ ⇑(Equiv.symm (blkPerm (m := m) τ * σ : Perm (Fin (m * n)))) =
        (Z ∘ ⇑σ.symm) ∘ ⇑(blkPerm (m := m) τ⁻¹) := by
      ext j; simp [blkPerm, Perm.mul_def, Perm.inv_def]
    rw [this, hT]
  refine ⟨(univ.image F).image rep, ?_, fun σ => ⟨rep (F σ), ?_, (hrep σ).symm⟩⟩
  · calc Nat.factorial n * #((univ.image F).image rep) ≤ Nat.factorial n * #(univ.image F) :=
          Nat.mul_le_mul_left _ Finset.card_image_le
      _ ≤ #(univ : Finset (Perm (Fin (m * n)))) := by
          refine Finset.mul_card_image_le_card _ _ fun V hV => ?_
          obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hV
          have hinj : Function.Injective fun τ : Perm (Fin n) => blkPerm (m := m) τ * σ :=
            fun τ τ' h => blkPerm_injective hm (mul_right_cancel h)
          calc Nat.factorial n = #(univ.image fun τ : Perm (Fin n) => blkPerm (m := m) τ * σ) := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
                  Fintype.card_perm, Fintype.card_fin]
            _ ≤ _ := by
                refine Finset.card_le_card fun ρ hρ => ?_
                obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hρ
                simp [hF]
      _ = Nat.factorial (m * n) := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

end KineticRiesz.Impl.LaneG.FailEnt
