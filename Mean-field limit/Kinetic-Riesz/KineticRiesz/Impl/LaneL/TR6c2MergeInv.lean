module

public import KineticRiesz.Impl.LaneL.TR6c2Matching

/-!
# th:round, node TR6c2 (Lane L): merged-state invariants (Tonelli transpose, row/column/HS bounds of mergeK and mergeO)
Imports the staged KineticRiesz.Impl.LaneL.TR6c2Matching (no copy of its MatchComb, MargConst, MatchStep or MatchMerge sections).
Section MergeInv of probe L05_merge_inv.lean (lines 518-613), moved here unchanged.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneL.Round

open MeasureTheory Function Finset
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

section MergeInv

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [SigmaFinite P]
variable {ι : Type*} [LinearOrder ι]

theorem lintegral_sq_swap {K : α → α → ℝ≥0∞} (hK : Measurable (uncurry K)) :
    ∫⁻ x, ∫⁻ z, K z x ^ 2 ∂P ∂P = ∫⁻ x, ∫⁻ z, K x z ^ 2 ∂P ∂P := by
  have hm : Measurable (uncurry fun x z => K z x ^ 2) := (hK.comp measurable_swap).pow_const 2
  exact lintegral_lintegral_swap hm.aemeasurable

/-- Column bound of `k` from the row bound and symmetry. -/
theorem kcol_sym {k : α → α → ℝ≥0∞} {m : ℝ≥0∞} (hsym : ∀ x y, k x y = k y x)
    (hkr : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (z : α) : ∫⁻ y, k y z ∂P ≤ m :=
  (lintegral_congr fun y => hsym y z).trans_le (hkr z)

/-- Row, column and Hilbert-Schmidt bounds for the merged path kernel `K = O_a ∘ k ∘ O_c`. -/
theorem mergeK_bounds {Oa Oc k : α → α → ℝ≥0∞} {m M s t : ℝ≥0∞} (hOa : Measurable (uncurry Oa))
    (hOc : Measurable (uncurry Oc)) (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x)
    (hkr : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hrowA : ∀ x, ∫⁻ z, Oa x z ∂P ≤ s)
    (hcolA : ∀ z, ∫⁻ x, Oa x z ∂P ≤ s) (hHSa : ∫⁻ x, ∫⁻ z, Oa x z ^ 2 ∂P ∂P ≤ s ^ 2 * M)
    (hrowC : ∀ x, ∫⁻ z, Oc x z ∂P ≤ t) (hcolC : ∀ z, ∫⁻ x, Oc x z ∂P ≤ t) :
    (∀ x, ∫⁻ z, kcomp P (kcomp P Oa k) Oc x z ∂P ≤ s * m * t) ∧
    (∀ z, ∫⁻ x, kcomp P (kcomp P Oa k) Oc x z ∂P ≤ s * m * t) ∧
    (∫⁻ x, ∫⁻ z, kcomp P (kcomp P Oa k) Oc x z ^ 2 ∂P ∂P ≤ t * t * (m * m * (s ^ 2 * M))) := by
  have hOk : Measurable (uncurry (kcomp P Oa k)) := measurable_kcomp P hOa hk
  have hkc : ∀ z, ∫⁻ y, k y z ∂P ≤ m := kcol_sym P hsym hkr
  have hrA : ∀ x, ∫⁻ y, kcomp P Oa k x y ∂P ≤ s * m := fun x => row_kcomp_le P hOa hk hrowA hkr x
  have hcA : ∀ y, ∫⁻ x, kcomp P Oa k x y ∂P ≤ s * m := fun y => col_kcomp_le P hOa hk hcolA hkc y
  have hHSk : ∫⁻ x, ∫⁻ z, kcomp P Oa k x z ^ 2 ∂P ∂P ≤ m * m * (s ^ 2 * M) :=
    (hs_kcomp_le P hOa hk hkr hkc).trans (by gcongr)
  refine ⟨fun x => row_kcomp_le P hOk hOc hrA hrowC x, fun z => col_kcomp_le P hOk hOc hcA hcolC z, ?_⟩
  exact (hs_kcomp_le P hOk hOc hrowC hcolC).trans (by gcongr)

/-- Invariants of the merged state `(mergeσ, mergeO, mergeℓ)` on `(U.erase a).erase c` (Lane L). -/
theorem mergeO_inv {U : Finset ι} {σ : ι → ι} {ℓ : ι → ℕ} {O : ι → α → α → ℝ≥0∞} {k : α → α → ℝ≥0∞}
    {m M : ℝ≥0∞} (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) (hO : ∀ i, Measurable (uncurry (O i)))
    (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) (hkr : ∀ x, ∫⁻ y, k x y ∂P ≤ m)
    (hrowU : ∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i)
    (hcolU : ∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i)
    (hHSU : ∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M)
    {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hca : c ≠ a) (hcσ : c ≠ σ a) :
    (∀ i, Measurable (uncurry (mergeO P k O σ a c i))) ∧
    (∀ i ∈ (U.erase a).erase c, ∀ x, ∫⁻ z, mergeO P k O σ a c i x z ∂P ≤ m ^ mergeℓ ℓ σ a c i) ∧
    (∀ i ∈ (U.erase a).erase c, ∀ z, ∫⁻ x, mergeO P k O σ a c i x z ∂P ≤ m ^ mergeℓ ℓ σ a c i) ∧
    (∀ i ∈ (U.erase a).erase c, ∫⁻ x, ∫⁻ z, mergeO P k O σ a c i x z ^ 2 ∂P ∂P ≤
      m ^ (2 * mergeℓ ℓ σ a c i) * M) := by
  obtain ⟨hpa, hpc, hqa, hqc, hpq⟩ := merge_facts hσ ha hc hca hcσ
  have hsa : σ a ∈ U := (hσ a ha).1
  have hsc : σ c ∈ U := (hσ c hc).1
  have hHSa : ∫⁻ x, ∫⁻ z, O (σ a) x z ^ 2 ∂P ∂P ≤ (m ^ ℓ (σ a)) ^ 2 * M := by
    have h := hHSU (σ a) hsa
    rwa [show m ^ (2 * ℓ (σ a)) = (m ^ ℓ (σ a)) ^ 2 by ring] at h
  obtain ⟨hR, hC, hH⟩ := mergeK_bounds P (hO (σ a)) (hO c) hk hsym hkr (hrowU (σ a) hsa)
    (hcolU (σ a) hsa) hHSa (hrowU c hc) (hcolU c hc)
  have hKm : Measurable (uncurry (kcomp P (kcomp P (O (σ a)) k) (O c))) :=
    measurable_kcomp P (measurable_kcomp P (hO (σ a)) hk) (hO c)
  have hexp : m ^ mergeℓ ℓ σ a c (σ a) = m ^ ℓ (σ a) * m * m ^ ℓ c := by
    rw [mergeℓ_σa ℓ σ a c hpq]; ring
  have hexpc : m ^ mergeℓ ℓ σ a c (σ c) = m ^ ℓ (σ a) * m * m ^ ℓ c := by
    rw [mergeℓ_σc ℓ σ a c]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h1 : i = σ a
    · subst h1; rw [mergeO_σa P k O σ a c hpq]; exact hKm
    by_cases h2 : i = σ c
    · subst h2; rw [mergeO_σc P k O σ a c]; exact hKm.comp measurable_swap
    rw [mergeO_ne P k O σ h1 h2]; exact hO i
  · intro i hi x
    have hiU : i ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
    by_cases h1 : i = σ a
    · subst h1; rw [mergeO_σa P k O σ a c hpq, hexp]; exact hR x
    by_cases h2 : i = σ c
    · subst h2; rw [mergeO_σc P k O σ a c, hexpc]; exact hC x
    rw [mergeO_ne P k O σ h1 h2, mergeℓ_ne ℓ σ h1 h2]; exact hrowU i hiU x
  · intro i hi z
    have hiU : i ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
    by_cases h1 : i = σ a
    · subst h1; rw [mergeO_σa P k O σ a c hpq, hexp]; exact hC z
    by_cases h2 : i = σ c
    · subst h2; rw [mergeO_σc P k O σ a c, hexpc]; exact hR z
    rw [mergeO_ne P k O σ h1 h2, mergeℓ_ne ℓ σ h1 h2]; exact hcolU i hiU z
  · intro i hi
    have hiU : i ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
    by_cases h1 : i = σ a
    · subst h1
      rw [mergeO_σa P k O σ a c hpq, mergeℓ_σa ℓ σ a c hpq]
      refine hH.trans (le_of_eq ?_)
      ring
    by_cases h2 : i = σ c
    · subst h2
      rw [mergeO_σc P k O σ a c, mergeℓ_σc ℓ σ a c]
      refine ((lintegral_sq_swap P hKm).le).trans (hH.trans (le_of_eq ?_))
      ring
    rw [mergeO_ne P k O σ h1 h2, mergeℓ_ne ℓ σ h1 h2]; exact hHSU i hiU

end MergeInv

end KineticRiesz.Impl.LaneL.Round
end
end
