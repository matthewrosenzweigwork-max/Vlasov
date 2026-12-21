module

public import KineticRiesz.Impl.LaneL.TR6c2Matching

/-!
# th:round, node TR6c2 (Lane L): restriction of a matching to the fibre tau a = b, and the finite fibre-sum bound
Imports the staged KineticRiesz.Impl.LaneL.TR6c2Matching (no copy of its MatchComb, MargConst, MatchStep or MatchMerge sections).
Section Restrict of probe L07_restrict.lean (lines 615-699), moved here unchanged.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneL.Round

open MeasureTheory Function Finset
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

section Restrict

variable {ι : Type*} [LinearOrder ι]

/-- Restriction of a matching after fixing the labels `a` and `b` (node TR6c2 restriction map). -/
@[expose] def rst (a b : ι) (τ : ι → ι) : ι → ι := update (update τ a a) b b

theorem rst_apply {a b i : ι} {τ : ι → ι} (h1 : i ≠ a) (h2 : i ≠ b) : rst a b τ i = τ i := by
  simp only [rst, update_of_ne h2, update_of_ne h1]

theorem rst_isMatchOn [Fintype ι] {U : Finset ι} {τ : ι → ι} (hτ : IsMatchOn U τ) {a : ι} (ha : a ∈ U) :
    IsMatchOn ((U.erase a).erase (τ a)) (rst a (τ a) τ) := by
  obtain ⟨h1, h2⟩ := hτ
  have hta := h1 a ha
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [Finset.mem_erase] at hi
    obtain ⟨hib, hia, hiU⟩ := hi
    obtain ⟨hτiU, hτine, hττ⟩ := h1 i hiU
    have hτi_a : τ i ≠ a := fun h => hib (by rw [← hττ, h])
    have hτi_b : τ i ≠ τ a := fun h => hia (by rw [← hττ, h, hta.2.2])
    rw [rst_apply hia hib, rst_apply hτi_a hτi_b]
    exact ⟨Finset.mem_erase.2 ⟨hτi_b, Finset.mem_erase.2 ⟨hτi_a, hτiU⟩⟩, hτine, hττ⟩
  · simp only [Finset.mem_erase, not_and, not_not] at hi
    unfold rst
    by_cases hia : i = a
    · rw [hia, update_of_ne hta.2.1.symm, update_self]
    · by_cases hib : i = τ a
      · rw [hib, update_self]
      · rw [update_of_ne hib, update_of_ne hia]
        by_cases hiU : i ∈ U
        · exact absurd (Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, hiU⟩⟩) (by simpa using hi)
        · exact h2 i hiU

/-- Injectivity of the restriction on a fibre `τ a = b`. -/
theorem rst_eq_imp [Fintype ι] {U : Finset ι} {τ₁ τ₂ : ι → ι} (h₁ : IsMatchOn U τ₁) (h₂ : IsMatchOn U τ₂)
    {a b : ι} (ha : a ∈ U) (e₁ : τ₁ a = b) (e₂ : τ₂ a = b) (h : rst a b τ₁ = rst a b τ₂) : τ₁ = τ₂ := by
  funext i
  by_cases hia : i = a
  · rw [hia, e₁, e₂]
  by_cases hib : i = b
  · have f1 : τ₁ b = a := by rw [← e₁]; exact (h₁.1 a ha).2.2
    have f2 : τ₂ b = a := by rw [← e₂]; exact (h₂.1 a ha).2.2
    rw [hib, f1, f2]
  have hv := congrFun h i
  simp only [rst, update_of_ne hia, update_of_ne hib] at hv
  exact hv

/-- Finset bound by a fibrewise injection: `∑_{S} F ≤ ∑_{T} G` when `F τ = G (g τ)`. -/
theorem sum_fiber_le {S T : Finset (ι → ι)} {g : (ι → ι) → ι → ι} {F G : (ι → ι) → ℝ≥0∞}
    (hinj : ∀ τ ∈ S, ∀ τ' ∈ S, g τ = g τ' → τ = τ') (hmaps : ∀ τ ∈ S, g τ ∈ T)
    (hFG : ∀ τ ∈ S, F τ = G (g τ)) : ∑ τ ∈ S, F τ ≤ ∑ τ ∈ T, G τ := by
  classical
  rw [Finset.sum_congr rfl hFG, ← Finset.sum_image (f := G) (fun x hx y hy hxy => hinj x hx y hy hxy)]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hx
  exact hmaps τ hτ

/-- Exponent identity for the merged state: the path-length sum increases by exactly one (Lane L). -/
theorem merge_sum {U : Finset ι} {σ : ι → ι} {ℓ : ι → ℕ}
    (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) (hℓ : ∀ i ∈ U, ℓ (σ i) = ℓ i)
    {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hca : c ≠ a) (hcσ : c ≠ σ a) :
    ∑ i ∈ ((U.erase a).erase c).filter (fun i => i < mergeσ σ a c i), mergeℓ ℓ σ a c i =
      ∑ i ∈ U.filter (fun i => i < σ i), ℓ i + 1 := by
  obtain ⟨hpa, hpc, hqa, hqc, hpq⟩ := merge_facts hσ ha hc hca hcσ
  have hσ1 := isMatchOn_erase hσ ha
  have hc1 : c ∈ (U.erase a).erase (σ a) := Finset.mem_erase.2 ⟨hcσ, Finset.mem_erase.2 ⟨hca, hc⟩⟩
  have hsa' : σ a ∈ (U.erase a).erase c := Finset.mem_erase.2 ⟨hpc, Finset.mem_erase.2 ⟨hpa, (hσ a ha).1⟩⟩
  have hℓ1 : ∀ i ∈ (U.erase a).erase (σ a), ℓ (σ i) = ℓ i :=
    fun i hi => hℓ i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hset : ((((U.erase a).erase c).erase (σ a)).erase (σ c)) =
      ((((U.erase a).erase (σ a)).erase c).erase (σ c)) := by
    ext i; simp only [Finset.mem_erase]; tauto
  have hne : ∀ i ∈ ((((U.erase a).erase (σ a)).erase c).erase (σ c)), i ≠ σ a ∧ i ≠ σ c :=
    fun i hi => by
      simp only [Finset.mem_erase] at hi
      exact ⟨hi.2.2.1, hi.1⟩
  rw [edgeSum_split_any (mergeσ_match hσ ha hc hca hcσ) (mergeℓ_cons hσ hℓ ha hc hca hcσ) hsa',
    mergeℓ_σa ℓ σ a c hpq, mergeσ_σa hpq, hset]
  rw [edgeSum_congr (U := ((((U.erase a).erase (σ a)).erase c).erase (σ c))) (τ := σ)
    (τ' := mergeσ σ a c) (ℓ := ℓ) (ℓ' := mergeℓ ℓ σ a c)
    (fun i hi => mergeσ_ne (hne i hi).1 (hne i hi).2) (fun i hi => mergeℓ_ne ℓ σ (hne i hi).1 (hne i hi).2)]
  rw [edgeSum_split_any hσ hℓ ha, edgeSum_split_any hσ1 hℓ1 hc1, hℓ a ha]
  ring

end Restrict

end KineticRiesz.Impl.LaneL.Round
end
end
