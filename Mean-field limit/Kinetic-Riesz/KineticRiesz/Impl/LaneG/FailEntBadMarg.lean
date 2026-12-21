module

public import KineticRiesz.Impl.LaneG.FailEntGrpBlocks
public import KineticRiesz.Impl.LaneG.FailEntLabelMix

/-!
# th:failure (iv), node Fiv4-B5 (bad labels): padding and exchange

Source l.6474-6497 (fixed marginals, repeated-group part). For a law `P` of `m n` particles that is
exchangeable in the `n` groups, the law of any `k` labels `σ (castLE i)` (`k ≤ n`) costs at most the
relative entropy of the law of the first `k` groups: the labels lie in at most `k` groups; pad them to
a set of exactly `k` groups (`Finset.exists_subsuperset_card_eq`), move that set onto the first `k`
groups by a group relabelling (`Equiv.extendSubtype`, exchangeability), and project (data processing,
Mathlib `klDiv_map_le`); the reference `(f)^{⊗k}` is the image of `((f)^{⊗m})^{⊗k}` under the same
projection (A's staged `pi_map_comp_of_injective`, provenance A; my staged `pi_map_curry_eq`).

* `exists_perm_castLE_eq`, `klDiv_labels_le_grpMarg` — UNCONDITIONAL;
* `nat_div_mul_klDiv_labelSum_le` — UNCONDITIONAL: `⌊n/k⌋ · (1/N!) Σ_{σ ∈ B} KL(labels σ) ≤
  (#B/N!) · KL(P | f^{⊗mn})` for every set `B` of label permutations.

Author F. Consumer: Fiv4-B5 assembly (I4-K, `s > 0`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory ProbabilityTheory InformationTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- An injection `Fin k → Fin n` is the restriction of a permutation to the first `k` points. -/
theorem exists_perm_castLE_eq {n k : ℕ} (hk : k ≤ n) (e : Fin k → Fin n) (he : Function.Injective e) :
    ∃ τ : Equiv.Perm (Fin n), ∀ c, τ (Fin.castLE hk c) = e c := by
  classical
  let e₁ : {x // x ∈ Set.range (Fin.castLE hk)} ≃ {x // x ∈ Set.range e} :=
    (Equiv.ofInjective _ (Fin.castLE_injective hk)).symm.trans (Equiv.ofInjective e he)
  refine ⟨e₁.extendSubtype, fun c => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e₁ _ ⟨c, rfl⟩]
  have : (Equiv.ofInjective _ (Fin.castLE_injective hk)).symm ⟨Fin.castLE hk c, ⟨c, rfl⟩⟩ = c :=
    Equiv.ofInjective_symm_apply (Fin.castLE_injective hk) c
  simp only [e₁, Equiv.trans_apply, this, Equiv.ofInjective_apply]

/-- **Fiv4-B5 (padding and exchange).** The law of any `k` labels costs at most the law of the first
`k` groups. -/
theorem klDiv_labels_le_grpMarg {m n k : ℕ} (hk : k ≤ n) (hkN : k ≤ m * n) (f : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas f)] (P : Measure (Config d (m * n))) [IsProbabilityMeasure P]
    (hP : ∀ τ : Equiv.Perm (Fin n), P.map (compPerm (grpLift τ)) = P) (σ : Equiv.Perm (Fin (m * n))) :
    klDiv (P.map fun Z (i : Fin k) => Z (σ (Fin.castLE hkN i))) (prodLaw f k) ≤
      klDiv (P.map fun Z (i : Fin k) => grpBlocks Z (Fin.castLE hk i))
        (Measure.pi fun _ : Fin k => prodLaw f m) := by
  classical
  have : IsProbabilityMeasure (prodLaw f m) := by unfold prodLaw; infer_instance
  set g : Fin k → Fin n := fun i => grpIdx (m := m) (σ (Fin.castLE hkN i)) with hg
  set a : Fin k → Fin m := fun i => (finProdFinEquiv.symm (σ (Fin.castLE hkN i))).1 with ha
  obtain ⟨t, hGt, -, ht⟩ := Finset.exists_subsuperset_card_eq (n := k)
    (Finset.subset_univ (Finset.univ.image g)) (Finset.card_image_le.trans (by simp))
    (by simpa using hk)
  set e := t.orderEmbOfFin ht with he
  have hgt : ∀ i, ∃ c, e c = g i := fun i => by
    have : g i ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact hGt (Finset.mem_image_of_mem g (Finset.mem_univ i))
    exact this
  choose c hc using hgt
  obtain ⟨τ, hτ⟩ := exists_perm_castLE_eq hk e e.injective
  set h : (Fin k → Config d m) → Config d k := fun W i => W (c i) (a i) with hh
  have hhm : Measurable h :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (a i)).comp (measurable_pi_apply (c i))
  set F : Config d (m * n) → Fin k → Config d m := fun Z i => grpBlocks Z (Fin.castLE hk i) with hF
  have hFm : Measurable F :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp measurable_grpBlocks
  have hidx : ∀ i, grpLift (m := m) τ (finProdFinEquiv (a i, Fin.castLE hk (c i))) =
      σ (Fin.castLE hkN i) := fun i => by
    apply finProdFinEquiv.symm.injective
    rw [symm_grpLift_apply, Equiv.symm_apply_apply, hτ, hc]
    rfl
  have hlab : (fun Z : Config d (m * n) => fun i : Fin k => Z (σ (Fin.castLE hkN i))) =
      h ∘ F ∘ compPerm (grpLift τ) := by
    funext Z i
    simp only [Function.comp_apply, hh, hF, grpBlocks, compPerm_apply, hidx]
  have hι : Function.Injective fun i : Fin k => (c i, a i) := fun i i' hii => by
    simp only [Prod.mk.injEq] at hii
    have hg' : g i = g i' := by rw [← hc, ← hc, hii.1]
    have : finProdFinEquiv.symm (σ (Fin.castLE hkN i)) = finProdFinEquiv.symm (σ (Fin.castLE hkN i')) :=
      Prod.ext hii.2 hg'
    exact Fin.castLE_injective hkN (σ.injective (finProdFinEquiv.symm.injective this))
  have htarget : (Measure.pi fun _ : Fin k => prodLaw f m).map h = prodLaw f k := by
    have hcm := (MeasurableEquiv.curry (Fin k) (Fin m) (Phase d)).measurable
    unfold prodLaw
    rw [← pi_map_curry_eq (densMeas f) k m, Measure.map_map hhm hcm]
    have : h ∘ (MeasurableEquiv.curry (Fin k) (Fin m) (Phase d)) =
        fun W : Fin k × Fin m → Phase d => W ∘ fun i : Fin k => (c i, a i) := rfl
    rw [this, KineticRiesz.Impl.LaneA.ThClass.pi_map_comp_of_injective (densMeas f) hι]
  rw [hlab, ← Measure.map_map hhm (hFm.comp (compPerm _).measurable),
    ← Measure.map_map hFm (compPerm _).measurable, hP τ, ← htarget]
  exact klDiv_map_le _ _ hhm

/-- **Fiv4-B5 (label sums).** For any set of label permutations `B`, `⌊n/k⌋` times the
`1/N!`-weighted sum of the label entropies is at most `#B/N!` times the full-law entropy. -/
theorem nat_div_mul_klDiv_labelSum_le {m n k : ℕ} (hk : k ≤ n) (hkN : k ≤ m * n) (f : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas f)] (P : Measure (Config d (m * n))) [IsProbabilityMeasure P]
    (hP : ∀ τ : Equiv.Perm (Fin n), P.map (compPerm (grpLift τ)) = P)
    (B : Finset (Equiv.Perm (Fin (m * n)))) :
    ((n / k : ℕ) : ℝ≥0∞) *
        (((Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).card : ℝ≥0∞)⁻¹ *
          ∑ σ ∈ B, klDiv (P.map fun Z (i : Fin k) => Z (σ (Fin.castLE hkN i))) (prodLaw f k)) ≤
      ((B.card : ℝ≥0∞) / (Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).card) *
        klDiv P (prodLaw f (m * n)) := by
  have hsum : ∑ σ ∈ B, klDiv (P.map fun Z (i : Fin k) => Z (σ (Fin.castLE hkN i))) (prodLaw f k) ≤
      B.card * klDiv (P.map fun Z (i : Fin k) => grpBlocks Z (Fin.castLE hk i))
        (Measure.pi fun _ : Fin k => prodLaw f m) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun σ _ => klDiv_labels_le_grpMarg hk hkN f P hP σ
  have hA := nat_div_mul_klDiv_grpMarg_le hk f P hP
  calc ((n / k : ℕ) : ℝ≥0∞) *
        (((Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).card : ℝ≥0∞)⁻¹ *
          ∑ σ ∈ B, klDiv (P.map fun Z (i : Fin k) => Z (σ (Fin.castLE hkN i))) (prodLaw f k))
      ≤ ((n / k : ℕ) : ℝ≥0∞) *
        (((Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).card : ℝ≥0∞)⁻¹ *
          (B.card * klDiv (P.map fun Z (i : Fin k) => grpBlocks Z (Fin.castLE hk i))
            (Measure.pi fun _ : Fin k => prodLaw f m))) := by gcongr
    _ = ((B.card : ℝ≥0∞) / (Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).card) *
          (((n / k : ℕ) : ℝ≥0∞) * klDiv (P.map fun Z (i : Fin k) => grpBlocks Z (Fin.castLE hk i))
            (Measure.pi fun _ : Fin k => prodLaw f m)) := by
        rw [ENNReal.div_eq_inv_mul]; ring
    _ ≤ _ := by gcongr

end KineticRiesz.Impl.LaneG.FailEnt
