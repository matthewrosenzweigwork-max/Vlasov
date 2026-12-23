module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# lem:local, node L4 step 4a (L4Boot): the continuity argument of the order-3 bootstrap (lane D)

Source: proof of lem:local, l.9700-9706 ("by continuity, the bound persists on the whole interval").
`bootstrap_cont`: let `f` be continuous on `[0, T]` with `f 0 < M`. Suppose that whenever `f ≤ M` on `[0, t]`,
in fact `f t < M`. Then `f ≤ M` on `[0, T]`.
Route: take the first time `t₀` with `M ≤ f t₀` (compactness). The intermediate value theorem gives `f t₀ = M`.
Then `f ≤ M` on `[0, t₀]`, so `f t₀ < M`, a contradiction.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneD.L4Boot

theorem bootstrap_cont {f : ℝ → ℝ} {T M : ℝ} (hc : ContinuousOn f (Icc 0 T)) (h0 : f 0 < M)
    (hstep : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, f s ≤ M) → f t < M) :
    ∀ t ∈ Icc 0 T, f t ≤ M := by
  by_contra hne
  push Not at hne
  obtain ⟨t₁, ht₁, hft₁⟩ := hne
  set C : Set ℝ := Icc 0 T ∩ f ⁻¹' Ici M with hC
  have hCc : IsClosed C := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hCk : IsCompact C := isCompact_Icc.of_isClosed_subset hCc inter_subset_left
  obtain ⟨t₀, ⟨ht₀I, ht₀M⟩, hleast⟩ := hCk.exists_isLeast ⟨t₁, ht₁, le_of_lt hft₁⟩
  have hft₀ : M ≤ f t₀ := ht₀M
  -- f t₀ = M by the intermediate value theorem
  have hsub : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₀I.2
  obtain ⟨c, hc0, hcM⟩ := intermediate_value_Icc ht₀I.1 (hc.mono hsub) ⟨h0.le, hft₀⟩
  have hcC : c ∈ C := ⟨hsub hc0, show M ≤ f c by rw [hcM]⟩
  have hct : c = t₀ := le_antisymm hc0.2 (hleast hcC)
  rw [hct] at hcM
  have hle : ∀ s ∈ Icc 0 t₀, f s ≤ M := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h, hcM]
    · by_contra hfs
      push Not at hfs
      have := hleast ⟨hsub hs, show M ≤ f s from hfs.le⟩
      linarith
  have := hstep t₀ ht₀I hle
  linarith

end KineticRiesz.Impl.LaneD.L4Boot
