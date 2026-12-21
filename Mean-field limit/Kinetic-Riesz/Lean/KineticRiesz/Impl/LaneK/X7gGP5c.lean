module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# X7g node GP.5, helper H-c: first-hit time of the stopping rule (source l.8811-8817)

For a continuous real function `φ` on `[s, b']` with `φ s = 0`, the first time `τ` at which `φ` reaches `1`
(or `b'` if it never does) satisfies: `φ < 1` on `[s, τ)`, `φ ≤ 1` on `[s, τ]`, `φ τ = 1` when `τ < b'`, and
`τ = b'` whenever `φ τ < 1`. This is the abstract part of the stopping rule: `φ t` stands for the supremum over
targets of the velocity change from the left endpoint, which is continuous in `t` because the force is bounded.
No flow, field or measure appears here.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneK.X7gGP5c

open Set Filter Topology

/-- First hit of the level `1` by a continuous function vanishing at the left endpoint. -/
theorem first_hit {φ : ℝ → ℝ} {s b' : ℝ} (hsb : s ≤ b') (hcont : ContinuousOn φ (Icc s b'))
    (h0 : φ s = 0) :
    ∃ τ ∈ Icc s b', (∀ t ∈ Ico s τ, φ t < 1) ∧ (∀ t ∈ Icc s τ, φ t ≤ 1) ∧
      (τ < b' → φ τ = 1) ∧ (φ τ < 1 → τ = b') := by
  obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = Icc s b' ∩ φ ⁻¹' Ici 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = T ∪ {b'} := ⟨_, rfl⟩
  have hTc : IsClosed T := by
    rw [hT]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hLc : IsClosed (Icc s b' ∩ φ ⁻¹' Iic 1) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have memT : ∀ t, t ∈ T ↔ (t ∈ Icc s b' ∧ 1 ≤ φ t) := fun t => by
    rw [hT]
    exact Iff.rfl
  have memS : ∀ t, t ∈ S ↔ ((t ∈ Icc s b' ∧ 1 ≤ φ t) ∨ t = b') := fun t => by
    rw [hS, Set.mem_union, Set.mem_singleton_iff, memT]
  have hSc : IsClosed S := by
    rw [hS]
    exact hTc.union isClosed_singleton
  have hlow : ∀ t ∈ S, s ≤ t := by
    intro t ht
    rcases (memS t).mp ht with h | h
    · exact h.1.1
    · rw [h]
      exact hsb
  have hbS : b' ∈ S := (memS b').mpr (Or.inr rfl)
  have hbdd : BddBelow S := ⟨s, hlow⟩
  have hne : S.Nonempty := ⟨b', hbS⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = sInf S := ⟨_, rfl⟩
  have hτS : τ ∈ S := by
    rw [hτdef]
    exact hSc.csInf_mem hne hbdd
  have hτ_le : τ ≤ b' := by
    rw [hτdef]
    exact csInf_le hbdd hbS
  have hsτ : s ≤ τ := by
    rw [hτdef]
    exact le_csInf hne hlow
  have hτI : τ ∈ Icc s b' := ⟨hsτ, hτ_le⟩
  have hgap : ∀ t ∈ Ico s τ, φ t < 1 := by
    intro t ht
    have htS : t ∉ S := fun h => by
      have hle' : τ ≤ t := by
        rw [hτdef]
        exact csInf_le hbdd h
      exact absurd ht.2 (not_lt.mpr hle')
    have htI : t ∈ Icc s b' := ⟨ht.1, le_trans ht.2.le hτ_le⟩
    by_contra hcon
    exact htS ((memS t).mpr (Or.inl ⟨htI, not_lt.mp hcon⟩))
  have hle : ∀ t ∈ Icc s τ, φ t ≤ 1 := by
    intro t ht
    rcases eq_or_lt_of_le hsτ with hst | hst
    · have htS : t = s := le_antisymm (by linarith [ht.2]) ht.1
      rw [htS, h0]
      norm_num
    · have hsub : Ico s τ ⊆ Icc s b' ∩ φ ⁻¹' Iic 1 := fun u hu =>
        ⟨⟨hu.1, le_trans hu.2.le hτ_le⟩, le_of_lt (hgap u hu)⟩
      have hcl := hLc.closure_subset_iff.mpr hsub
      have hmem : t ∈ closure (Ico s τ) := by
        rw [closure_Ico (ne_of_lt hst)]
        exact ht
      exact (hcl hmem).2
  have hτ_val : τ < b' → φ τ = 1 := by
    intro hlt
    have hτT : 1 ≤ φ τ := by
      rcases (memS τ).mp hτS with h | h
      · exact h.2
      · exact absurd h (ne_of_lt hlt)
    exact le_antisymm (hle τ ⟨hsτ, le_rfl⟩) hτT
  have hτ_top : φ τ < 1 → τ = b' := by
    intro hlt
    by_contra hne'
    have hlt' : τ < b' := lt_of_le_of_ne hτ_le hne'
    linarith [hτ_val hlt']
  exact ⟨τ, hτI, hgap, hle, hτ_val, hτ_top⟩

end KineticRiesz.Impl.LaneK.X7gGP5c
