module

public import KineticRiesz.Impl.LaneG.FailEntI4KZero
public import KineticRiesz.Impl.LaneG.FailEntBadMarg
public import KineticRiesz.Impl.LaneG.FailEntGrpExch
public import KineticRiesz.Impl.LaneA.ThClassBlocks
public import KineticRiesz.Impl.LaneG.FailFiv5DefsA

/-!
# th:failure (iv), Fiv5a, member-pattern form (FIV5_IFACES v3, LANES 69; lane G)

[5a] of `Workers/F/shared/FIV5_IFACES.lean.txt` (v3): `[I4K0]` from `[I3K0]` and `[ONEPAIR_A]`.

The staged `failure_I4K_zero_of_I3Dk_B1` (R269) proves `[I4K0]` from `[I3K0]` and a per-label bound `hB1` for label patterns with
exactly one repeated group. Here `hB1` is DISCHARGED from `[ONEPAIR_A]`:

* `exists_relabel_onePairA` (combinatorics): a label pattern with one repeated group `{a₁, b₁}` (members `0`, `1`) and all other
  labels in distinct other groups is, up to a permutation `ρ` of the labels and a relabelling `τ` of the groups, the one-pair
  pattern `onePairIdxA` with the member pattern `pat` of its singletons;
* `exists_one_pair_structure` (`grpSize = 2`): "one repeated pair, no two disjoint repeated pairs" gives that structure;
* `klDiv_labelMarg_eq_onePairA`: the marginal on those labels has the same entropy to `f^{⊗k}` as `onePairMargA δ … pat`
  (`failMix_map_grpLift`, group exchangeability; `klDiv_lawOf_comp_equiv`, label reordering). UNCONDITIONAL;
* `failure_hB1_of_onePairA`: `hB1` from `[ONEPAIR_A]` (the premise text is byte-copied from v3, the conclusion byte-copied from
  `failure_I4K_zero_of_I3Dk_B1`'s `hB1`);
* `failure_I4K_zero_of_I3Dk_onePairA`: the [5a] statement, byte-copied from v3 by `Workers/G/tools/mk_i4kzeroA.py`;
  CONDITIONAL on `[I3K0]` and `[ONEPAIR_A]` only (never a provider; counted with Fiv5 once 5g and Fiv6 discharge them).

Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- **Relabelling lemma.** A label pattern with exactly one repeated group `{a₁, b₁}` (members `0`, `1`, all other labels in
distinct other groups) is, up to a permutation `ρ` of the labels and a relabelling `τ` of the groups, the one-pair pattern with the
member pattern `pat` of its singletons. -/
theorem exists_relabel_onePairA {m n k : ℕ} (hm : 2 ≤ m) (hkn : k ≤ n) (hk : k ≤ m * n)
    (σ : Equiv.Perm (Fin (m * n))) (a₁ b₁ : Fin k) (hab : a₁ ≠ b₁)
    (hgrp : grpIdx (m := m) (σ (Fin.castLE hk a₁)) = grpIdx (m := m) (σ (Fin.castLE hk b₁)))
    (hma : (finProdFinEquiv.symm (σ (Fin.castLE hk a₁))).1 = ⟨0, by omega⟩)
    (hmb : (finProdFinEquiv.symm (σ (Fin.castLE hk b₁))).1 = ⟨1, by omega⟩)
    (h2 : ∀ i, i ≠ a₁ → i ≠ b₁ →
      grpIdx (m := m) (σ (Fin.castLE hk i)) ≠ grpIdx (m := m) (σ (Fin.castLE hk a₁)))
    (h3 : ∀ i i', i ≠ a₁ → i ≠ b₁ → i' ≠ a₁ → i' ≠ b₁ → i ≠ i' →
      grpIdx (m := m) (σ (Fin.castLE hk i)) ≠ grpIdx (m := m) (σ (Fin.castLE hk i'))) :
    ∃ (ρ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) (pat : Fin k → Fin m),
      ∀ j, σ (Fin.castLE hk (ρ j)) = grpLift τ (onePairIdxA hm hkn pat j) := by
  have hk2 : 2 ≤ k := by
    have h1 := a₁.isLt
    have h2 := b₁.isLt
    have : a₁.val ≠ b₁.val := fun h => hab (Fin.ext h)
    omega
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hkm : 0 < k - 1 := by omega
  set e0 : Fin 2 → Fin k := fun c => if c.val = 0 then a₁ else b₁ with he0
  have he0i : Function.Injective e0 := by
    intro c c' h
    have hc := c.isLt
    have hc' := c'.isLt
    simp only [he0] at h
    by_cases h1 : c.val = 0 <;> by_cases h1' : c'.val = 0 <;> simp only [h1, h1', ite_true, ite_false] at h
    · exact Fin.ext (by omega)
    · exact absurd h hab
    · exact absurd h.symm hab
    · exact Fin.ext (by omega)
  obtain ⟨ρ, hρ⟩ := exists_perm_castLE_eq hk2 e0 he0i
  have hρ0 : ρ ⟨0, by omega⟩ = a₁ := by
    have := hρ ⟨0, by omega⟩
    have h0 : Fin.castLE hk2 (⟨0, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext rfl
    rw [h0] at this
    simpa only [he0, ite_true] using this
  have hρ1 : ρ ⟨1, by omega⟩ = b₁ := by
    have := hρ ⟨1, by omega⟩
    have h0 : Fin.castLE hk2 (⟨1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext rfl
    rw [h0] at this
    simpa only [he0, show (1 : ℕ) ≠ 0 by omega, ite_false] using this
  set g' : Fin k → Fin n := fun j => grpIdx (m := m) (σ (Fin.castLE hk (ρ j))) with hg'
  set jOf : Fin (k - 1) → Fin k := fun c => if c.val = 0 then ⟨0, by omega⟩ else ⟨c.val + 1, by omega⟩
    with hjOf
  have hjOfi : Function.Injective jOf := by
    intro c c' h
    have hc := c.isLt
    have hc' := c'.isLt
    simp only [hjOf] at h
    by_cases h1 : c.val = 0 <;> by_cases h1' : c'.val = 0 <;> simp only [h1, h1', ite_true, ite_false] at h
    · exact Fin.ext (by omega)
    · have := congrArg Fin.val h; simp at this
    · have := congrArg Fin.val h; simp at this
    · have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
  have hne : ∀ j : Fin k, 2 ≤ j.val → ρ j ≠ a₁ ∧ ρ j ≠ b₁ := by
    intro j hj
    constructor
    · intro h
      have := ρ.injective (h.trans hρ0.symm)
      have := congrArg Fin.val this
      simp at this; omega
    · intro h
      have := ρ.injective (h.trans hρ1.symm)
      have := congrArg Fin.val this
      simp at this; omega
  have hg0 : g' ⟨0, by omega⟩ = grpIdx (m := m) (σ (Fin.castLE hk a₁)) := by simp only [hg', hρ0]
  have hg1 : g' ⟨1, by omega⟩ = grpIdx (m := m) (σ (Fin.castLE hk a₁)) := by simp only [hg', hρ1, hgrp]
  set e2 : Fin (k - 1) → Fin n := fun c => g' (jOf c) with he2
  have he2i : Function.Injective e2 := by
    intro c c' h
    simp only [he2] at h
    by_contra hcc
    have hjj : jOf c ≠ jOf c' := fun h' => hcc (hjOfi h')
    have hc := c.isLt
    have hc' := c'.isLt
    by_cases h1 : c.val = 0 <;> by_cases h1' : c'.val = 0
    · exact hcc (Fin.ext (by omega))
    · have hj' : 2 ≤ (jOf c').val := by simp [hjOf, h1']; omega
      obtain ⟨n1, n2⟩ := hne _ hj'
      have hjc : jOf c = ⟨0, by omega⟩ := by simp [hjOf, h1]
      rw [hjc, hg0] at h
      exact h2 _ n1 n2 h.symm
    · have hj : 2 ≤ (jOf c).val := by simp [hjOf, h1]; omega
      obtain ⟨n1, n2⟩ := hne _ hj
      have hjc : jOf c' = ⟨0, by omega⟩ := by simp [hjOf, h1']
      rw [hjc, hg0] at h
      exact h2 _ n1 n2 h
    · have hj : 2 ≤ (jOf c).val := by simp [hjOf, h1]; omega
      have hj' : 2 ≤ (jOf c').val := by simp [hjOf, h1']; omega
      obtain ⟨n1, n2⟩ := hne _ hj
      obtain ⟨n1', n2'⟩ := hne _ hj'
      refine h3 _ _ n1 n2 n1' n2' (fun h' => hjj (ρ.injective h')) h
  have hkn1 : k - 1 ≤ n := by omega
  have hk0n : 0 < n := by omega
  obtain ⟨τ, hτ⟩ := exists_perm_castLE_eq hkn1 e2 he2i
  refine ⟨ρ, τ, fun j => (finProdFinEquiv.symm (σ (Fin.castLE hk (ρ j)))).1, fun j => ?_⟩
  apply finProdFinEquiv.symm.injective
  rw [symm_grpLift_apply]
  by_cases hj : j.val < 2
  · simp only [onePairIdxA, hj, ↓reduceDIte, Equiv.symm_apply_apply]
    have hτ0 : τ ⟨0, hk0n⟩ = g' ⟨0, hk0⟩ := by
      have := hτ ⟨0, hkm⟩
      have hj0 : jOf ⟨0, hkm⟩ = ⟨0, hk0⟩ := by simp [hjOf]
      simpa [he2, hj0] using this
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
    · have hj0 : j = ⟨0, hk0⟩ := Fin.ext h
      have hρj : ρ j = a₁ := by rw [hj0]; exact hρ0
      refine Prod.ext ?_ ?_
      · simp only [hρj, hma, h]
      · show grpIdx (m := m) (σ (Fin.castLE hk (ρ j))) = τ ⟨0, hk0n⟩
        rw [hτ0, hj0]
    · have hj1 : j = ⟨1, hk1⟩ := Fin.ext h
      have hρj : ρ j = b₁ := by rw [hj1]; exact hρ1
      refine Prod.ext ?_ ?_
      · simp only [hρj, hmb, h]
      · show grpIdx (m := m) (σ (Fin.castLE hk (ρ j))) = τ ⟨0, hk0n⟩
        rw [hτ0, hg0, hρj, hgrp.symm]
  · simp only [onePairIdxA, hj, ↓reduceDIte, Equiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    have hc1 : j.val - 1 < k - 1 := by have := j.isLt; omega
    have h := hτ ⟨j.val - 1, hc1⟩
    have hjc : jOf ⟨j.val - 1, hc1⟩ = j := by
      apply Fin.ext
      have hn0 : j.val - 1 ≠ 0 := by omega
      simp only [hjOf, hn0, ite_false]
      omega
    show grpIdx (m := m) (σ (Fin.castLE hk (ρ j))) = τ (Fin.castLE hkn1 ⟨j.val - 1, hc1⟩)
    rw [h]
    simp only [he2, hjc]
    rfl


/-- **Structure of a one-repeated-group label pattern** (`grpSize = 2`): from "some two labels share a group" and "no two
disjoint repeated pairs" we get one repeated group `{a₁, b₁}` with members `0`, `1`, all other labels in distinct other groups. -/
theorem exists_one_pair_structure {m n k : ℕ} (hm2 : m = 2) (hk : k ≤ m * n)
    (σ : Equiv.Perm (Fin (m * n)))
    (hrep : ∃ a b : Fin k, a ≠ b ∧ grpIdx (m := m) (σ (Fin.castLE hk a)) =
      grpIdx (m := m) (σ (Fin.castLE hk b)))
    (hT2 : ¬ ∃ a b c e : Fin k, a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧
      grpIdx (m := m) (σ (Fin.castLE hk c)) = grpIdx (m := m) (σ (Fin.castLE hk e)) ∧
      grpIdx (m := m) (σ (Fin.castLE hk a)) = grpIdx (m := m) (σ (Fin.castLE hk b))) :
    ∃ a₁ b₁ : Fin k, a₁ ≠ b₁ ∧
      grpIdx (m := m) (σ (Fin.castLE hk a₁)) = grpIdx (m := m) (σ (Fin.castLE hk b₁)) ∧
      (finProdFinEquiv.symm (σ (Fin.castLE hk a₁))).1 = ⟨0, by omega⟩ ∧
      (finProdFinEquiv.symm (σ (Fin.castLE hk b₁))).1 = ⟨1, by omega⟩ ∧
      (∀ i, i ≠ a₁ → i ≠ b₁ →
        grpIdx (m := m) (σ (Fin.castLE hk i)) ≠ grpIdx (m := m) (σ (Fin.castLE hk a₁))) ∧
      (∀ i i', i ≠ a₁ → i ≠ b₁ → i' ≠ a₁ → i' ≠ b₁ → i ≠ i' →
        grpIdx (m := m) (σ (Fin.castLE hk i)) ≠ grpIdx (m := m) (σ (Fin.castLE hk i'))) := by
  set p : Fin k → Fin m × Fin n := fun i => finProdFinEquiv.symm (σ (Fin.castLE hk i)) with hp
  have hpinj : Function.Injective p := fun i i' h =>
    Fin.castLE_injective hk (σ.injective (finProdFinEquiv.symm.injective h))
  have hkey : ∀ i, (p i).1.val = 0 ∨ (p i).1.val = 1 := fun i => by
    have := (p i).1.isLt
    omega
  have inner : ∀ a₁ b₁ : Fin k, a₁ ≠ b₁ → (p a₁).2 = (p b₁).2 → (p a₁).1.val = 0 → (p b₁).1.val = 1 →
      ∃ a₁ b₁ : Fin k, a₁ ≠ b₁ ∧
        grpIdx (m := m) (σ (Fin.castLE hk a₁)) = grpIdx (m := m) (σ (Fin.castLE hk b₁)) ∧
        (finProdFinEquiv.symm (σ (Fin.castLE hk a₁))).1 = ⟨0, by omega⟩ ∧
        (finProdFinEquiv.symm (σ (Fin.castLE hk b₁))).1 = ⟨1, by omega⟩ ∧
        (∀ i, i ≠ a₁ → i ≠ b₁ →
          grpIdx (m := m) (σ (Fin.castLE hk i)) ≠ grpIdx (m := m) (σ (Fin.castLE hk a₁))) ∧
        (∀ i i', i ≠ a₁ → i ≠ b₁ → i' ≠ a₁ → i' ≠ b₁ → i ≠ i' →
          grpIdx (m := m) (σ (Fin.castLE hk i)) ≠ grpIdx (m := m) (σ (Fin.castLE hk i'))) := by
    intro a₁ b₁ hab hg ha hb
    refine ⟨a₁, b₁, hab, hg, Fin.ext ha, Fin.ext hb, fun i hi1 hi2 hgi => ?_, fun i i' hi1 hi2 hi1' hi2' hii hgg => ?_⟩
    · have hgi' : (p i).2 = (p a₁).2 := hgi
      rcases hkey i with h | h
      · exact hi1 (hpinj (Prod.ext (Fin.ext (by omega)) hgi'))
      · exact hi2 (hpinj (Prod.ext (Fin.ext (by omega)) (hgi'.trans hg)))
    · exact hT2 ⟨a₁, b₁, i, i', hab, hii, hi1.symm, hi1'.symm, hi2.symm, hi2'.symm, hgg, hg⟩
  obtain ⟨a, b, hab, hg⟩ := hrep
  have hg' : (p a).2 = (p b).2 := hg
  have hmem : (p a).1 ≠ (p b).1 := fun h => hab (hpinj (Prod.ext h hg'))
  have hmemv : (p a).1.val ≠ (p b).1.val := fun h => hmem (Fin.ext h)
  rcases hkey a with h | h
  · exact inner a b hab hg' h (by rcases hkey b with h' | h' <;> omega)
  · exact inner b a hab.symm hg'.symm (by rcases hkey b with h' | h' <;> omega) (by omega)


/-- The marginal of `failMix` on the labels `σ ∘ castLE`, for a one-repeated-group label pattern, has the same entropy as the
one-pair marginal for the member pattern of its singletons (group relabelling by `failMix_map_grpLift`, label reordering by
`klDiv_lawOf_comp_equiv`). -/
theorem klDiv_labelMarg_eq_onePairA (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ) {lam : ℝ}
    (hlam : 0 < lam) (j n k : ℕ) (hkn : k ≤ n) (hk : k ≤ grpSize d * n)
    [IsProbabilityMeasure (failMix δ 0 j lam n)] (σ : Equiv.Perm (Fin (grpSize d * n)))
    (hrep : ∃ a b : Fin k, a ≠ b ∧ grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) =
      grpIdx (m := grpSize d) (σ (Fin.castLE hk b)))
    (hT2 : ¬ ∃ a b c e : Fin k, a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧
      grpIdx (m := grpSize d) (σ (Fin.castLE hk c)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk e)) ∧
      grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk b))) :
    ∃ pat : Fin k → Fin (grpSize d),
      klDiv ((failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i)))
          (prodLaw (failF δ 0) k) =
        klDiv (onePairMargA δ j lam n k hkn pat) (prodLaw (failF δ 0) k) := by
  have hm2 := grpSize_two hd
  have hm := two_le_grpSize d
  have hsr : (0 < (0 : ℝ) ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd⟩
  obtain ⟨a₁, b₁, hab, hgrp, hma, hmb, h2, h3⟩ := exists_one_pair_structure hm2 hk σ hrep hT2
  obtain ⟨ρ, τ, pat, hpat⟩ := exists_relabel_onePairA hm hkn hk σ a₁ b₁ hab hgrp hma hmb h2 h3
  have hf : IsProbDensity (failF δ 0) := (failF_pair_isProbDensity hd hδ).1
  have := KineticRiesz.LaneE.densMeas_isProbabilityMeasure hf
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw_pair (lam := lam) hd hδ (grpSize d * n)
  have hP : (failMix δ 0 j lam n).map (compPerm (grpLift τ)) = failMix δ 0 j lam n :=
    failMix_map_grpLift hsr hlam δ j n τ
  refine ⟨pat, ?_⟩
  set P := failMix δ 0 j lam n with hPdef
  set g : Fin k → Fin (grpSize d * n) := fun i => σ (Fin.castLE hk i) with hg
  have e1 := KineticRiesz.Impl.LaneA.ThClass.klDiv_lawOf_comp_equiv P (densMeas (failF δ 0)) g ρ
  have e2 : KineticRiesz.Impl.LaneA.ThClass.lawOf P (g ∘ ρ) = onePairMargA δ j lam n k hkn pat := by
    have hgρ : (g ∘ ρ) = ⇑(grpLift τ) ∘ onePairIdxA hm hkn pat := funext hpat
    rw [hgρ]
    unfold KineticRiesz.Impl.LaneA.ThClass.lawOf
    have hcomp : (fun Z : Config d (grpSize d * n) => Z ∘ (⇑(grpLift τ) ∘ onePairIdxA hm hkn pat)) =
        (fun Z' : Config d (grpSize d * n) => Z' ∘ onePairIdxA hm hkn pat) ∘
          (fun Z : Config d (grpSize d * n) => Z ∘ ⇑(grpLift τ)) := rfl
    rw [hcomp, ← Measure.map_map (KineticRiesz.Impl.LaneA.ThClass.measurable_comp_right _)
      (KineticRiesz.Impl.LaneA.ThClass.measurable_comp_right _)]
    have hP' : P.map (fun Z : Config d (grpSize d * n) => Z ∘ ⇑(grpLift τ)) = P := hP
    rw [hP']
    rfl
  unfold prodLaw
  calc _ = klDiv (KineticRiesz.Impl.LaneA.ThClass.lawOf P g) (Measure.pi fun _ : Fin k => densMeas (failF δ 0)) := rfl
    _ = klDiv (KineticRiesz.Impl.LaneA.ThClass.lawOf P (g ∘ ρ)) (Measure.pi fun _ : Fin k => densMeas (failF δ 0)) :=
        e1.symm
    _ = _ := by rw [e2]


/-- `hB1` from `[ONEPAIR_A]`: a label pattern with exactly one repeated group costs at most `ε n`. -/
theorem failure_hB1_of_onePairA (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ)
    (hOP :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        klDiv (onePairMargA δ j lam n k hk pat) (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal (ε * n)) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n, ∀ σ : Equiv.Perm (Fin (grpSize d * n)),
        (∃ a b : Fin k, a ≠ b ∧ grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) =
            grpIdx (m := grpSize d) (σ (Fin.castLE hk b))) →
        (¬ ∃ a b c e : Fin k, a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧
            grpIdx (m := grpSize d) (σ (Fin.castLE hk c)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk e)) ∧
            grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk b))) →
        klDiv ((failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i)))
          (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal (ε * n) := by
  have hsr : (0 < (0 : ℝ) ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd⟩
  intro lam hlam k hk2 ε hε
  filter_upwards [hOP lam hlam k hk2 ε hε] with j hj
  filter_upwards [hj, eventually_ge_atTop k, eventually_isProbabilityMeasure_failMix hsr hδ j lam]
    with n hjn hkn hP hk σ hrep hT2
  obtain ⟨pat, hpat⟩ := klDiv_labelMarg_eq_onePairA δ hd hδ hlam j n k hkn hk σ hrep hT2
  rw [hpat]
  exact hjn hkn pat

/-- **5a** (FIV5_IFACES v3 [5a], statement byte-copied). -/
theorem failure_I4K_zero_of_I3Dk_onePairA (d : ℕ) (δ : FailData d) :
  2 ≤ d → IsFailData d 0 δ →
  (∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∀ hk : k ≤ grpSize d * n,
          ENNReal.ofReal (1 - ε) •
              ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k =>
                      grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
                ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                  (failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
            prodLaw (failF δ 0) k) →
  (∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        klDiv (onePairMargA δ j lam n k hk pat) (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal (ε * n)) →
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        klDiv (margLE k hk (failLaw δ 0 j lam n)) (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal ε :=
  fun hd hδ hI3 hOP => failure_I4K_zero_of_I3Dk_B1 δ hd hδ hI3 (failure_hB1_of_onePairA δ hd hδ hOP)

end KineticRiesz.Impl.LaneG.FailEnt
