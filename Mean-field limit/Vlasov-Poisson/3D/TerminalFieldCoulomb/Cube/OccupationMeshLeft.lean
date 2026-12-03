import Mathlib

/-!
# A left-closed time mesh (the corresponding source passage, advisory M1 of A106)

The source's mesh `𝒯_N` has gap at most `N^{-20}`, contains both endpoints and has at most
`C_T N^{20}` points.  `occ_exists_mesh_left` builds it in the form every `s ∈ [0,t]` has a mesh point
`u ≤ s` with `s - u ≤ δ` (the "largest mesh point below `s`" form, equivalent to gap `≤ δ` once `t ∈ M`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Finset

theorem occ_exists_mesh_left {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ M : Finset ℝ, 0 ∈ M ∧ t ∈ M ∧ (∀ u ∈ M, u ∈ Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, ∃ u ∈ M, u ≤ s ∧ s - u ≤ δ) ∧ (M.card : ℝ) ≤ t / δ + 2 := by
  set m : ℕ := ⌈t / δ⌉₊ with hm
  have hmt : t / δ ≤ m := Nat.le_ceil _
  have hmt' : t ≤ m * δ := by rwa [div_le_iff₀ hδ] at hmt
  set M : Finset ℝ := (Finset.range (m + 1)).image (fun k : ℕ => min ((k : ℝ) * δ) t) with hM
  have hmem : ∀ k ∈ Finset.range (m + 1), min ((k : ℝ) * δ) t ∈ M :=
    fun k hk => Finset.mem_image_of_mem _ hk
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · have := hmem 0 (by simp)
    simpa [ht] using this
  · have := hmem m (by simp)
    rwa [min_eq_right hmt'] at this
  · intro u hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨le_min (by positivity) ht, min_le_right _ _⟩
  · intro s hs
    set k : ℕ := ⌊s / δ⌋₊ with hk
    have h1 : (k : ℝ) ≤ s / δ := Nat.floor_le (by have := hs.1; positivity)
    have h2 : s / δ < k + 1 := Nat.lt_floor_add_one _
    have h1' : (k : ℝ) * δ ≤ s := by rwa [le_div_iff₀ hδ] at h1
    have h2' : s < (k + 1) * δ := by rwa [div_lt_iff₀ hδ] at h2
    have hkm : k ≤ m := by
      have : (k : ℝ) ≤ m := h1.trans ((div_le_div_of_nonneg_right hs.2 hδ.le).trans hmt)
      exact_mod_cast this
    refine ⟨min ((k : ℝ) * δ) t, hmem k (Finset.mem_range.2 (by omega)), ?_, ?_⟩
    · exact (min_le_left _ _).trans h1'
    · rw [min_eq_left (h1'.trans hs.2)]; linarith
  · have hc : M.card ≤ m + 1 := by
      have := Finset.card_image_le (s := Finset.range (m + 1))
        (f := fun k : ℕ => min ((k : ℝ) * δ) t)
      simpa using this
    have : (M.card : ℝ) ≤ m + 1 := by exact_mod_cast hc
    have h3 : (m : ℝ) ≤ t / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith

end TerminalFieldCoulomb.Cube
