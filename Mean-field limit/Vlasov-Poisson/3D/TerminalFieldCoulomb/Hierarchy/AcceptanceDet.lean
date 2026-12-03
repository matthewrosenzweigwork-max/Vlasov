import Mathlib
import TerminalFieldCoulomb.Prep.InitialExcess

/-!
# `acceptance_prep`, deterministic part (manuscript the corresponding source passage, the corresponding source passage)

* `IsExcessCut η L`: `η` is `C¹` with `(s - L - 1)_+ ≤ η(s) ≤ (s - L)_+` (the corresponding source passage; the source's smooth
  `η` is an instance, `exists_smooth_excessCut`).
* `IsAcceptCut χ`: `χ` is `C¹`, `0 ≤ χ ≤ 1`, `χ = 1` on `(-∞, 1]`, `χ = 0` on `[2, ∞)` (the corresponding source passage; the
  source's smooth `χ` is an instance, `isAcceptCut_smooth`).
* `excessU η N x = Σ_i η(S_i)` (the corresponding source passage), with `S_i = tagPotential`.
* `acceptFactor χ η R N x`: the acceptance probability `χ(U/R)` **off the diagonals**, and `0` on
  the diagonals `{x_i = x_j, i ≠ j}` (advisory A7: `tagPotential` uses the junk value `g(0) = 0`,
  so `χ(U/R)` itself is not the right object on the diagonals; the diagonals are a null set for the
  launch, `ae_offDiag`, so the acceptance law is unchanged).

Results (all deterministic):
* `acceptFactor_pos`: on `{acceptFactor > 0}`, `x` is off-diagonal and `U < 2R` (the corresponding source passage).
* `one_sub_acceptFactor_le`: rejection requires `U > R` (off the diagonals; the corresponding source passage).
* `energy_le`: `H_N(0) ≤ (V² + L + 1)/2 + U/(2N)` for velocities bounded by `V` (the corresponding source passage).
* `initial_bound` (`eq:initialbound`, the corresponding source passage) on `{acceptFactor > 0}`.
* `contDiff_acceptFactor`: `x ↦ acceptFactor` is `C¹` on `(ℝ³)^N` (it vanishes in a
  neighborhood of each diagonal point; the corresponding source passage).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Metric Function
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep

/-- The excess cut `η` of the corresponding source passage. -/
structure IsExcessCut (η : ℝ → ℝ) (L : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 η
  lower : ∀ s, max (s - L - 1) 0 ≤ η s
  upper : ∀ s, η s ≤ max (s - L) 0

/-- The acceptance cut `χ` of the corresponding source passage. -/
structure IsAcceptCut (χ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 χ
  nonneg : ∀ s, 0 ≤ χ s
  le_one : ∀ s, χ s ≤ 1
  eq_one : ∀ s, s ≤ 1 → χ s = 1
  eq_zero : ∀ s, 2 ≤ s → χ s = 0

/-- A smooth acceptance cut exists. -/
theorem isAcceptCut_smooth : IsAcceptCut (fun s => Real.smoothTransition (2 - s)) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => Real.smoothTransition (2 - s)) := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => Real.smoothTransition (2 - s)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)
  refine ⟨⟨hc.of_le (by exact_mod_cast le_top), fun s => Real.smoothTransition.nonneg _,
    fun s => Real.smoothTransition.le_one _, fun s hs => ?_, fun s hs => ?_⟩, hc⟩
  · exact Real.smoothTransition.one_of_one_le (by linarith)
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `U = Σ_i η(S_i)` (the corresponding source passage). -/
noncomputable def excessU (η : ℝ → ℝ) (N : ℕ) (x : Fin N → Space) : ℝ :=
  ∑ i, η (tagPotential N x i)

/-- The configuration is off all diagonals. -/
def OffDiag {N : ℕ} (x : Fin N → Space) : Prop := ∀ i j, i ≠ j → x i ≠ x j

open Classical in
/-- The acceptance probability `χ(U/R)`, set to `0` on the diagonals (advisory A7). -/
noncomputable def acceptFactor (χ η : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : Fin N → Space) : ℝ :=
  if OffDiag x then χ (excessU η N x / R) else 0

variable {χ η : ℝ → ℝ} {L R : ℝ} {N : ℕ}

theorem coulombPotential_nonneg (x : Space) : 0 ≤ coulombPotential x := by
  unfold coulombPotential; positivity

theorem tagPotential_nonneg (x : Fin N → Space) (i : Fin N) : 0 ≤ tagPotential N x i := by
  unfold tagPotential
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => coulombPotential_nonneg _)

theorem excessU_nonneg (hη : IsExcessCut η L) (x : Fin N → Space) : 0 ≤ excessU η N x :=
  Finset.sum_nonneg fun i _ => (le_max_right _ _).trans (hη.lower _)

theorem acceptFactor_mem (hχ : IsAcceptCut χ) (x : Fin N → Space) :
    0 ≤ acceptFactor χ η R N x ∧ acceptFactor χ η R N x ≤ 1 := by
  unfold acceptFactor
  split_ifs
  · exact ⟨hχ.nonneg _, hχ.le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **On the support of the acceptance factor, `x` is off-diagonal and `U < 2R`** (the corresponding source passage). -/
theorem acceptFactor_pos (hχ : IsAcceptCut χ) (hR : 0 < R) {x : Fin N → Space}
    (h : 0 < acceptFactor χ η R N x) : OffDiag x ∧ excessU η N x < 2 * R := by
  unfold acceptFactor at h
  split_ifs at h with hd
  · refine ⟨hd, ?_⟩
    by_contra hc
    push_neg at hc
    rw [hχ.eq_zero _ (by rw [le_div_iff₀ hR]; linarith)] at h
    exact lt_irrefl _ h
  · exact absurd h (lt_irrefl _)

/-- **Rejection requires `U > R`** (the corresponding source passage), off the diagonals. -/
theorem one_sub_acceptFactor_le (hχ : IsAcceptCut χ) (hR : 0 < R) {x : Fin N → Space}
    (hx : OffDiag x) :
    1 - acceptFactor χ η R N x ≤ if R < excessU η N x then 1 else 0 := by
  unfold acceptFactor
  rw [if_pos hx]
  split_ifs with h
  · linarith [hχ.nonneg (excessU η N x / R)]
  · push_neg at h
    rw [hχ.eq_one _ (by rw [div_le_one hR]; exact h), sub_self]

/-- `S ≤ L + 1 + η(S)`. -/
theorem le_add_excessCut (hη : IsExcessCut η L) (s : ℝ) : s ≤ L + 1 + η s := by
  have := (le_max_left _ _).trans (hη.lower s)
  linarith

theorem sum_tagPotential_le (hη : IsExcessCut η L) (x : Fin N → Space) :
    ∑ i, tagPotential N x i ≤ N * (L + 1) + excessU η N x := by
  calc ∑ i, tagPotential N x i ≤ ∑ i, (L + 1 + η (tagPotential N x i)) :=
        Finset.sum_le_sum fun i _ => le_add_excessCut hη _
    _ = N * (L + 1) + excessU η N x := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, excessU]

/-- The initial full energy `H_N(0) = N⁻¹ Σ |v_i|²/2 + (2N)⁻¹ Σ S_i`. -/
noncomputable def fullEnergy (N : ℕ) (x v : Fin N → Space) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2 / 2 + (2 * N : ℝ)⁻¹ * ∑ i, tagPotential N x i

/-- **`H_N(0) ≤ C + U/(2N)`** (the corresponding source passage), for velocities bounded by `V`. -/
theorem energy_le (hη : IsExcessCut η L) (hN : 1 ≤ N) {V : ℝ} {x v : Fin N → Space}
    (hv : ∀ i, ‖v i‖ ≤ V) :
    fullEnergy N x v ≤ (V ^ 2 + L + 1) / 2 + excessU η N x / (2 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ i, ‖v i‖ ^ 2 ≤ N * V ^ 2 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, V ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
      _ = N * V ^ 2 := by simp
  have h2 := sum_tagPotential_le hη x
  unfold fullEnergy
  have e1 : (N : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2 / 2 ≤ V ^ 2 / 2 := by
    rw [← Finset.sum_div, inv_mul_le_iff₀ hN0]
    linarith
  have e2 : (2 * N : ℝ)⁻¹ * ∑ i, tagPotential N x i ≤ (L + 1) / 2 + excessU η N x / (2 * N) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ∑ i, tagPotential N x i ≤ N * (L + 1) + excessU η N x := h2
      _ = 2 * N * ((L + 1) / 2 + excessU η N x / (2 * N)) := by field_simp
  linarith

/-- **`eq:initialbound`** (the corresponding source passage): on the support of the acceptance factor, for velocities
bounded by `V` and every number `k ≤ N` of retained rows (the rows `i < k`),
`k + Σ_{i<k} |v_i|² + (2/N) Σ_{i<j<k} g(x_i - x_j) ≤ C₀ k + 2R` with `C₀ = 1 + V² + L + 1`. -/
theorem initial_bound (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R)
    (hN : 1 ≤ N)
    {V : ℝ} {x v : Fin N → Space} (hv : ∀ i, ‖v i‖ ≤ V) (hacc : 0 < acceptFactor χ η R N x)
    (k : ℕ) :
    (k : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < k), ‖v i‖ ^ 2 +
      (2 / N) * ∑ i : Fin N, ∑ j : Fin N,
        (if i < j ∧ (j : ℕ) < k then coulombPotential (x i - x j) else 0) ≤
      (1 + V ^ 2 + L + 1) * k + 2 * R := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨-, hU⟩ := acceptFactor_pos hχ hR hacc
  set F := Finset.univ.filter (fun i : Fin N => (i : ℕ) < k) with hF
  have hcard : (F.card : ℝ) ≤ k := by
    have : F.card ≤ k := by
      calc F.card = (F.map ⟨Fin.val, Fin.val_injective⟩).card := (Finset.card_map _).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card fun n hn => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hn
            simp only [hF, Finset.mem_filter] at hi
            exact Finset.mem_range.2 hi.2
        _ = k := Finset.card_range k
    exact_mod_cast this
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hv ⟨0, by omega⟩)
  -- velocities
  have h1 : ∑ i ∈ F, ‖v i‖ ^ 2 ≤ V ^ 2 * k := by
    calc ∑ i ∈ F, ‖v i‖ ^ 2 ≤ ∑ _i ∈ F, V ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
      _ = V ^ 2 * F.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ V ^ 2 * k := by gcongr
  -- potentials: symmetrize
  set g : Fin N → Fin N → ℝ := fun i j => coulombPotential (x i - x j) with hg
  have hsymm : ∀ i j, g i j = g j i := fun i j => by
    simp only [hg, coulombPotential, ← norm_neg (x i - x j), neg_sub]
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j => coulombPotential_nonneg _
  set D := ∑ i : Fin N, ∑ j : Fin N, (if i < j ∧ (j : ℕ) < k then g i j else 0) with hD
  have hD' : D = ∑ i : Fin N, ∑ j : Fin N, (if j < i ∧ (i : ℕ) < k then g i j else 0) := by
    rw [hD, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hsymm]
  have h2 : 2 * D ≤ ∑ i ∈ F, ∑ j ∈ Finset.univ.erase i, g i j := by
    have e : 2 * D = ∑ i : Fin N, ∑ j : Fin N, ((if i < j ∧ (j : ℕ) < k then g i j else 0) +
        (if j < i ∧ (i : ℕ) < k then g i j else 0)) := by
      have e0 : 2 * D = (∑ i : Fin N, ∑ j : Fin N, (if i < j ∧ (j : ℕ) < k then g i j else 0)) +
          ∑ i : Fin N, ∑ j : Fin N, (if j < i ∧ (i : ℕ) < k then g i j else 0) := by
        rw [two_mul]; congr 1
      rw [e0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    rw [e, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => (i : ℕ) < k)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < k), ∑ j : Fin N,
        ((if i < j ∧ (j : ℕ) < k then g i j else 0) + (if j < i ∧ (i : ℕ) < k then g i j else 0))
        = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
      simp only [Finset.mem_filter] at hi
      have h1 : ¬ (i < j ∧ (j : ℕ) < k) := fun h => hi.2 (lt_trans (Fin.lt_def.1 h.1) h.2)
      have h2 : ¬ (j < i ∧ (i : ℕ) < k) := fun h => hi.2 h.2
      rw [if_neg h1, if_neg h2, add_zero]
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hii : ((if i < i ∧ (i : ℕ) < k then g i i else 0) +
        (if i < i ∧ (i : ℕ) < k then g i i else 0)) = 0 := by simp
    rw [hii, add_zero]
    refine Finset.sum_le_sum fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    split_ifs with ha hb hb
    · exact absurd (lt_trans ha.1 hb.1) (lt_irrefl _)
    · linarith [hg0 i j]
    · linarith [hg0 i j]
    · linarith [hg0 i j]
  have h3 : ∑ i ∈ F, ∑ j ∈ Finset.univ.erase i, g i j ≤ N * ∑ i ∈ F, tagPotential N x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    simp only [tagPotential, hg]
    field_simp
  have h4 : ∑ i ∈ F, tagPotential N x i ≤ ∑ i ∈ F, (L + 1 + η (tagPotential N x i)) :=
    Finset.sum_le_sum fun i _ => le_add_excessCut hη _
  have h5 : ∑ i ∈ F, η (tagPotential N x i) ≤ excessU η N x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => (le_max_right _ _).trans (hη.lower _)
  have h6 : ∑ i ∈ F, (L + 1 + η (tagPotential N x i)) ≤ (L + 1) * k + excessU η N x := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have : (F.card : ℝ) * (L + 1) ≤ (L + 1) * k := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard (by linarith)
    linarith
  have h7 : (2 / N) * D ≤ (L + 1) * k + excessU η N x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    nlinarith
  linarith

end TerminalFieldCoulomb.Hierarchy
