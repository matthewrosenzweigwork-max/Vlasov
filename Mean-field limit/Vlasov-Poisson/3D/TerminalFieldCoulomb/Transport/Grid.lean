import Mathlib
import TerminalFieldCoulomb.Frozen.Phase

namespace TerminalFieldCoulomb.Transport

open MeasureTheory
open scoped ENNReal NNReal

/-- Cubical grid index of a phase point at mesh `s`. -/
noncomputable def gridIdx (s : ℝ) (z : Phase) : (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
  (fun j => ⌊z.ofLp.1 j / s⌋, fun j => ⌊z.ofLp.2 j / s⌋)

theorem phase_norm_sq (z : Phase) :
    ‖z‖ ^ 2 = ∑ j : Fin 3, (z.ofLp.1 j) ^ 2 + ∑ j : Fin 3, (z.ofLp.2 j) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [sq_abs]

theorem phase_dist_sq (x y : Phase) :
    dist x y ^ 2 =
      ∑ j : Fin 3, (x.ofLp.1 j - y.ofLp.1 j) ^ 2 + ∑ j : Fin 3, (x.ofLp.2 j - y.ofLp.2 j) ^ 2 := by
  rw [dist_eq_norm, phase_norm_sq]
  simp

theorem phase_dist_sq_le (x y : Phase) {c : ℝ}
    (h1 : ∀ j, |x.ofLp.1 j - y.ofLp.1 j| ≤ c) (h2 : ∀ j, |x.ofLp.2 j - y.ofLp.2 j| ≤ c) :
    dist x y ^ 2 ≤ 6 * c ^ 2 := by
  rw [phase_dist_sq]
  have hc : ∀ t : ℝ, |t| ≤ c → t ^ 2 ≤ c ^ 2 := fun t ht => by
    have := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
    exact this
  have a1 : ∑ j : Fin 3, (x.ofLp.1 j - y.ofLp.1 j) ^ 2 ≤ ∑ _j : Fin 3, c ^ 2 :=
    Finset.sum_le_sum fun j _ => hc _ (h1 j)
  have a2 : ∑ j : Fin 3, (x.ofLp.2 j - y.ofLp.2 j) ^ 2 ≤ ∑ _j : Fin 3, c ^ 2 :=
    Finset.sum_le_sum fun j _ => hc _ (h2 j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a1 a2
  push_cast at a1 a2
  linarith

theorem edist_sq_le_ofReal (x y : Phase) {m : ℝ} (h : dist x y ^ 2 ≤ m) :
    edist x y ^ 2 ≤ ENNReal.ofReal m := by
  rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
  exact ENNReal.ofReal_le_ofReal h

theorem abs_sub_lt_of_gridIdx_eq {s : ℝ} (hs : 0 < s) {x y : Phase}
    (h : gridIdx s x = gridIdx s y) :
    (∀ j, |x.ofLp.1 j - y.ofLp.1 j| ≤ s) ∧ (∀ j, |x.ofLp.2 j - y.ofLp.2 j| ≤ s) := by
  have key : ∀ a b : ℝ, ⌊a / s⌋ = ⌊b / s⌋ → |a - b| ≤ s := fun a b hab => by
    have := Int.abs_sub_lt_one_of_floor_eq_floor hab
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
    exact this.le
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨fun j => key _ _ (congrFun h1 j), fun j => key _ _ (congrFun h2 j)⟩

/-- Index box of side `2K+1` in each of the six coordinates. -/
def gridBox (K : ℤ) : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-K) K) ×ˢ
    Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-K) K)

theorem card_gridBox (K : ℤ) : (gridBox K).card = ((2 * K + 1).toNat) ^ 6 := by
  unfold gridBox
  rw [Finset.card_product, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : (K + 1 - -K).toNat = (2 * K + 1).toNat := by congr 1; ring
  rw [this]; ring

theorem abs_sub_le_of_mem_gridBox {s : ℝ} (hs : 0 < s) {K : ℤ} {x y : Phase}
    (hx : gridIdx s x ∈ gridBox K) (hy : gridIdx s y ∈ gridBox K) :
    (∀ j, |x.ofLp.1 j - y.ofLp.1 j| ≤ (2 * K + 1) * s) ∧
      (∀ j, |x.ofLp.2 j - y.ofLp.2 j| ≤ (2 * K + 1) * s) := by
  have key : ∀ a b : ℝ, -K ≤ ⌊a / s⌋ → ⌊a / s⌋ ≤ K → -K ≤ ⌊b / s⌋ → ⌊b / s⌋ ≤ K →
      |a - b| ≤ (2 * K + 1) * s := by
    intro a b ha1 ha2 hb1 hb2
    have a1 : (-K : ℝ) ≤ a / s := by
      have h : ((-K : ℤ) : ℝ) ≤ ⌊a / s⌋ := by exact_mod_cast ha1
      push_cast at h; linarith [Int.floor_le (a / s)]
    have a2 : a / s < K + 1 := by
      have := Int.lt_floor_add_one (a / s)
      have h : (⌊a / s⌋ : ℝ) ≤ K := by exact_mod_cast ha2
      linarith
    have b1 : (-K : ℝ) ≤ b / s := by
      have h : ((-K : ℤ) : ℝ) ≤ ⌊b / s⌋ := by exact_mod_cast hb1
      push_cast at h; linarith [Int.floor_le (b / s)]
    have b2 : b / s < K + 1 := by
      have := Int.lt_floor_add_one (b / s)
      have h : (⌊b / s⌋ : ℝ) ≤ K := by exact_mod_cast hb2
      linarith
    have : |a / s - b / s| ≤ 2 * K + 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs] at this
    exact this
  simp only [gridBox, gridIdx, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy
  exact ⟨fun j => key _ _ (hx.1 j).1 (hx.1 j).2 (hy.1 j).1 (hy.1 j).2,
    fun j => key _ _ (hx.2 j).1 (hx.2 j).2 (hy.2 j).1 (hy.2 j).2⟩

theorem abs_coord_le_norm (z : Phase) (j : Fin 3) :
    |z.ofLp.1 j| ≤ ‖z‖ ∧ |z.ofLp.2 j| ≤ ‖z‖ := by
  have h := phase_norm_sq z
  have h1 : (z.ofLp.1 j) ^ 2 ≤ ∑ j : Fin 3, (z.ofLp.1 j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (z.ofLp.1 j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h2 : (z.ofLp.2 j) ^ 2 ≤ ∑ j : Fin 3, (z.ofLp.2 j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (z.ofLp.2 j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have s1 : ∑ j : Fin 3, (z.ofLp.1 j) ^ 2 ≥ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s2 : ∑ j : Fin 3, (z.ofLp.2 j) ^ 2 ≥ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg z]) (norm_nonneg z) |> fun h => abs_le.2 h
  · exact abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg z]) (norm_nonneg z) |> fun h => abs_le.2 h

theorem gridIdx_mem_gridBox {s : ℝ} (hs : 0 < s) {K : ℤ} {R : ℝ} (hR : R ≤ K * s) {z : Phase}
    (hz : ‖z‖ ≤ R) : gridIdx s z ∈ gridBox K := by
  have key : ∀ a : ℝ, |a| ≤ R → -K ≤ ⌊a / s⌋ ∧ ⌊a / s⌋ ≤ K := by
    intro a ha
    have h1 : (-K : ℝ) ≤ a / s := by
      rw [le_div_iff₀ hs]; nlinarith [(abs_le.1 ha).1]
    have h2 : a / s ≤ K := by
      rw [div_le_iff₀ hs]; nlinarith [(abs_le.1 ha).2]
    exact ⟨Int.le_floor.2 (by push_cast; exact h1),
      by have := Int.floor_le (a / s); exact_mod_cast this.trans h2⟩
  simp only [gridBox, gridIdx, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun j => key _ ((abs_coord_le_norm z j).1.trans hz),
    fun j => key _ ((abs_coord_le_norm z j).2.trans hz)⟩

end TerminalFieldCoulomb.Transport
