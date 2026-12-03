import Mathlib

/-!
# Occupation after propagation: the time mesh (the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage): "Let `𝒯_N` be a deterministic mesh in `[0,T]` of gap at most `N^{-20}` with at most
`C_T N^{20}` points, containing both endpoints.  For each `t` in this mesh call `s ∈ [0,t]` exceptional …
Fubini and Markov show … except for an event of probability at most `C_T N^{110} e^{-cNa³}`".

* `occ_exists_mesh`: a mesh of `[0,t]` of gap `≤ δ` with both endpoints and `≤ t/δ + 3` points.
* `occ_mesh_union`: the union bound over a mesh from the Fubini/Markov bound
  `η P(bad_u) ≤ T ε` (the output of `occ_exceptional_measure_le`), as `P(⋃_u bad_u) ≤ #M · (T ε / η)`.
* `occ_div_eta`: with `η = N^{-30}`, `ε/η = N^{30} ε`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Finset
open scoped ENNReal

theorem occ_exists_mesh {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ M : Finset ℝ, 0 ∈ M ∧ t ∈ M ∧ (∀ u ∈ M, u ∈ Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, ∃ u ∈ M, |s - u| ≤ δ) ∧ (M.card : ℝ) ≤ t / δ + 3 := by
  set m : ℕ := ⌈t / δ⌉₊ + 1 with hm
  have hm0 : (0 : ℝ) < m := by positivity
  have htm : t / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm0]
    have h1 : t / δ ≤ ⌈t / δ⌉₊ := Nat.le_ceil _
    have h2 : (⌈t / δ⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith
    have : t ≤ δ * ⌈t / δ⌉₊ := by rwa [div_le_iff₀ hδ, mul_comm] at h1
    nlinarith
  refine ⟨(Finset.range (m + 1)).image (fun k : ℕ => t * k / m), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨0, by simp, by simp⟩
  · refine Finset.mem_image.2 ⟨m, by simp, ?_⟩
    field_simp
  · intro u hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm0]; nlinarith
  · intro s hs
    rcases eq_or_lt_of_le ht with h0 | hpos
    · refine ⟨0, Finset.mem_image.2 ⟨0, by simp, by simp⟩, ?_⟩
      have : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
      simp [this, hδ.le]
    · set k : ℕ := ⌊s * m / t⌋₊ with hk
      have hs0 : 0 ≤ s * m / t := by have := hs.1; positivity
      have hk1 : (k : ℝ) ≤ s * m / t := Nat.floor_le hs0
      have hk2 : s * m / t < k + 1 := Nat.lt_floor_add_one _
      have hkm : k ≤ m := by
        have : s * m / t ≤ m := by
          rw [div_le_iff₀ hpos]; nlinarith [hs.2]
        exact Nat.floor_le_of_le this
      refine ⟨t * k / m, Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩, ?_⟩
      have a1 : t * k / m ≤ s := by
        rw [div_le_iff₀ hm0]
        have := (le_div_iff₀ hpos).1 hk1
        linarith
      have a2 : s - t * k / m < t / m := by
        have : s * m < t * (k + 1) := (div_lt_iff₀ hpos).1 hk2 |> fun h => by linarith
        have e : s - t * k / m = (s * m - t * k) / m := by field_simp
        rw [e, div_lt_div_iff_of_pos_right hm0]
        linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
  · have h1 : ((Finset.range (m + 1)).image (fun k : ℕ => t * k / m)).card ≤ m + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    have h2 : (((Finset.range (m + 1)).image (fun k : ℕ => t * k / m)).card : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast h1
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ t / δ by positivity)
    have h4 : (m : ℝ) = ⌈t / δ⌉₊ + 1 := by rw [hm]; push_cast; ring
    linarith

/-- **Union bound over the mesh**. -/
theorem occ_mesh_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Finset ℝ)
    (Bad : ℝ → Set Ω) {T : ℝ} {ε η : ℝ≥0∞} (hη0 : η ≠ 0) (hηt : η ≠ ⊤)
    (h : ∀ u ∈ M, η * P (Bad u) ≤ ENNReal.ofReal T * ε) :
    P (⋃ u ∈ M, Bad u) ≤ (M.card : ℝ≥0∞) * (ENNReal.ofReal T * ε / η) := by
  calc P (⋃ u ∈ M, Bad u) ≤ ∑ u ∈ M, P (Bad u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ M, (ENNReal.ofReal T * ε / η) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hη0) (Or.inl hηt), mul_comm]
        exact h u hu
    _ = _ := by simp

/-- `ε / N^{-30} = N^{30} ε`. -/
theorem occ_div_eta {N : ℕ} (hN : 1 ≤ N) (ε : ℝ≥0∞) :
    ε / ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹) = ENNReal.ofReal ((N : ℝ) ^ 30) * ε := by
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 30 := by positivity
  rw [ENNReal.ofReal_inv_of_pos hN0, div_eq_mul_inv, inv_inv, mul_comm]

end TerminalFieldCoulomb.Cube
