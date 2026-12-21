module

public import KineticRiesz.LaneG.PerturbP2Core
public import KineticRiesz.Frozen.LaneG.AccelA
public import KineticRiesz.Frozen.LaneG.LipL

/-!
# lem:perturb, piece P2: `extForce_bound` (P2a) and `extForce_lip` (P2b)
at Lane G's interface `IFACE_perturb_v1` (sha256 6ce17546…), statements copied byte-for-byte.
Author Lane H. Source: sec:many, l.6198-6225 (A_N, L_N, eq:count), l.6299-6302 (two center sets).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

/-- `p2CenterSum` crude bound from separation alone -/
theorem p2CenterSum_le_card {d n : ℕ} {s B : ℝ} (hs : 0 ≤ s) (hB : 0 < B) (C : Fin n → Pos d)
    (i : Fin n) (hsep : ∀ l, l ≠ i → 8 * B < ‖C l - C i‖) :
    p2CenterSum s C i ≤ n * (8 * B) ^ (-(s + 1)) := by
  unfold p2CenterSum
  calc ∑ l ∈ Finset.univ.filter (· ≠ i), ‖C l - C i‖ ^ (-(s + 1))
      ≤ ∑ _l ∈ Finset.univ.filter (· ≠ i), (8 * B) ^ (-(s + 1)) :=
        Finset.sum_le_sum fun l hl => Real.rpow_le_rpow_of_nonpos (by positivity)
          (hsep l (Finset.mem_filter.1 hl).2).le (by linarith)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (· ≠ i)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- the allowed-set inputs of `p2_invN_sum_le` -/
theorem p2_allowed_inputs {d : ℕ} {s D ρC ρP C₀ R₀ r ρ₄ c : ℝ} {m n : ℕ} {C P : Fin n → Pos d}
    (hR₀ : 2 * ρC < R₀) (hA : IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P) (i : Fin n) :
    (∀ l, l ≠ i → sepB D (m * n) < ‖C l - C i‖) ∧ (∀ l, ‖C l - C i‖ ≤ R₀) := by
  have hB0 : 0 ≤ sepB D (m * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨fun l hl => by have := hA.2.1 l i hl; linarith, fun l => ?_⟩
  have := norm_sub_le (C l) (C i)
  linarith [(hA.1 l).1, (hA.1 i).1]

theorem p2_eighth_rpow {N : ℝ} (hN : 0 < N) :
    (8 * N ^ (-(3 : ℝ))) ^ (-(0 + 1 : ℝ)) = N ^ (3 : ℝ) / 8 := by
  rw [zero_add, Real.rpow_neg_one, Real.rpow_neg hN.le]
  field_simp

/-- P2a (sec:many#external-bounds, l.6198-6213): external accelerations up to displacement `B`
from the centers are `O(A_N)` on the allowed set. -/
theorem extForce_bound (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (m : ℕ) (hm : 1 ≤ m) (D : ℝ) (hD : (0 < s → 1 / (d : ℝ) < D) ∧ (s = 0 → D = 3))
    (ρC ρP C₀ R₀ r ρ₄ c : ℝ) (hρC : 0 < ρC) (hC₀ : 0 < C₀) (hR₀ : 2 * ρC < R₀) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ m * n →
      ∀ C P : Fin n → Pos d, IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
      ∀ X : Config d (m * n), (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ sepB D (m * n)) →
      ∀ j, ((m * n : ℕ) : ℝ)⁻¹ * ‖extForce s X j‖ ≤ Cst * accelA d s D (m * n) := by
  have hR₀p : 0 < R₀ := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases hs with ⟨hs, hsd⟩ | ⟨hs0, -⟩
  · have hDp : 0 < D := lt_of_le_of_lt (by positivity) (hD.1 hs)
    obtain ⟨K, hK, N₀, hN₀⟩ := p2_invN_sum_le (d := d) hs hDp hC₀ hR₀p
    refine ⟨m * 2 ^ (s + 1) * K, by positivity, N₀, fun n hn C P hA X hX j => ?_⟩
    obtain ⟨hN1, -, hsum⟩ := hN₀ (m * n) hn
    obtain ⟨hsep, hdiam⟩ := p2_allowed_inputs hR₀ hA (grpOf j)
    have hS := hsum C (grpOf j) hsep (fun R hR => hA.2.2.1 hs (grpOf j) R hR) hdiam
    have hF := p2_norm_extForce_le hs.le hA hX j
    have hNp : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast hN1
    have hacc : accelA d s D (m * n) = (1 + Real.log ((m * n : ℕ) : ℝ)) ^ 2 *
        (1 + sepB D (m * n) ^ ((d : ℝ) - s - 1) +
          ((m * n : ℕ) : ℝ)⁻¹ * sepB D (m * n) ^ (-s - 1)) := by
      unfold accelA; simp only [hs.ne', ↓reduceIte]
    rw [hacc]
    calc ((m * n : ℕ) : ℝ)⁻¹ * ‖extForce s X j‖
        ≤ ((m * n : ℕ) : ℝ)⁻¹ * (m * (2 ^ (s + 1) * p2CenterSum s C (grpOf j))) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = m * 2 ^ (s + 1) * (((m * n : ℕ) : ℝ)⁻¹ * p2CenterSum s C (grpOf j)) := by ring
      _ ≤ _ := by
          rw [mul_assoc (m * 2 ^ (s + 1) : ℝ) K]
          exact mul_le_mul_of_nonneg_left hS (by positivity)
  · subst hs0
    have hD3 := hD.2 rfl
    subst hD3
    refine ⟨1, one_pos, 1, fun n hn C P hA X hX j => ?_⟩
    have hN1 : (1 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hn
    have hNp : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by linarith
    have hBp : 0 < sepB 3 (m * n) := Real.rpow_pos_of_pos hNp _
    have hF := p2_norm_extForce_le le_rfl hA hX j
    have hS := p2CenterSum_le_card le_rfl hBp C (grpOf j) (fun l hl => hA.2.1 l (grpOf j) hl)
    have hacc : accelA d 0 3 (m * n) = ((m * n : ℕ) : ℝ) ^ (20 : ℝ) := by unfold accelA; simp
    rw [hacc, one_mul]
    have h8 : (8 * sepB 3 (m * n)) ^ (-(0 + 1 : ℝ)) = ((m * n : ℕ) : ℝ) ^ (3 : ℝ) / 8 := by
      rw [sepB]; exact p2_eighth_rpow hNp
    rw [h8] at hS
    have hmn : (m : ℝ) * n = ((m * n : ℕ) : ℝ) := by push_cast; ring
    have h320 : ((m * n : ℕ) : ℝ) ^ (3 : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ (20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h3 : 0 ≤ ((m * n : ℕ) : ℝ) ^ (3 : ℝ) := by positivity
    calc ((m * n : ℕ) : ℝ)⁻¹ * ‖extForce 0 X j‖
        ≤ ((m * n : ℕ) : ℝ)⁻¹ * (m * (2 ^ (0 + 1 : ℝ) *
            (n * (((m * n : ℕ) : ℝ) ^ (3 : ℝ) / 8)))) := by
          refine mul_le_mul_of_nonneg_left (hF.trans ?_) (by positivity)
          gcongr
      _ = ((m * n : ℕ) : ℝ) ^ (3 : ℝ) / 4 := by
          rw [zero_add, Real.rpow_one]
          field_simp
          rw [← hmn]; ring
      _ ≤ _ := by linarith

/-- P2b (l.6214-6216, l.6299-6302): row-sum Lipschitz bound `O(L_N)`, also between two allowed
configurations (each within displacement `B` of its own centers). -/
theorem extForce_lip (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (m : ℕ) (hm : 1 ≤ m) (D : ℝ) (hD : (0 < s → 1 / (d : ℝ) < D) ∧ (s = 0 → D = 3))
    (ρC ρP C₀ R₀ r ρ₄ c : ℝ) (hρC : 0 < ρC) (hC₀ : 0 < C₀) (hR₀ : 2 * ρC < R₀) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ m * n →
      ∀ C P C' P' : Fin n → Pos d,
      IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
      IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C' P' →
      ∀ X X' : Config d (m * n), (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ sepB D (m * n)) →
      (∀ j, ‖(X' j).1 - C' (grpOf j)‖ ≤ sepB D (m * n)) →
      ∀ j, ((m * n : ℕ) : ℝ)⁻¹ * ‖extForce s X j - extForce s X' j‖ ≤
        Cst * lipL d s D (m * n) * ⨆ k, ‖(X k).1 - (X' k).1‖ := by
  have hR₀p : 0 < R₀ := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases hs with ⟨hs, hsd⟩ | ⟨hs0, -⟩
  · have hDp : 0 < D := lt_of_le_of_lt (by positivity) (hD.1 hs)
    obtain ⟨K, hK, N₀, hN₀⟩ := p2_invN_sum_le (d := d) hs hDp hC₀ hR₀p
    refine ⟨2 * (m * ((s + 3) * 2 ^ (s + 1))) * K, by positivity, N₀,
      fun n hn C P C' P' hA hA' X X' hX hX' j => ?_⟩
    obtain ⟨hN1, -, hsum⟩ := hN₀ (m * n) hn
    obtain ⟨hsep, hdiam⟩ := p2_allowed_inputs hR₀ hA (grpOf j)
    obtain ⟨hsep', hdiam'⟩ := p2_allowed_inputs hR₀ hA' (grpOf j)
    have hS := hsum C (grpOf j) hsep (fun R hR => hA.2.2.1 hs (grpOf j) R hR) hdiam
    have hS' := hsum C' (grpOf j) hsep' (fun R hR => hA'.2.2.1 hs (grpOf j) R hR) hdiam'
    have hF := p2_norm_extForce_sub_le hs.le hA hA' hX hX' j
    have hNp : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast hN1
    set B := sepB D (m * n) with hBdef
    have hBp : 0 < B := Real.rpow_pos_of_pos hNp _
    set δ := ⨆ k, ‖(X k).1 - (X' k).1‖ with hδ
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (p2_sup_bound X X' j)
    set A := (1 + Real.log ((m * n : ℕ) : ℝ)) ^ 2 *
        (1 + B ^ ((d : ℝ) - s - 1) + ((m * n : ℕ) : ℝ)⁻¹ * B ^ (-s - 1)) with hAdef
    have hlip : lipL d s D (m * n) = A / B := by
      unfold lipL accelA; simp only [hs.ne', ↓reduceIte]; rfl
    rw [hlip]
    set M : ℝ := m * ((s + 3) * 2 ^ (s + 1)) with hM
    have hM0 : 0 ≤ M := by positivity
    calc ((m * n : ℕ) : ℝ)⁻¹ * ‖extForce s X j - extForce s X' j‖
        ≤ ((m * n : ℕ) : ℝ)⁻¹ * (m * ((s + 3) * 2 ^ (s + 1) * δ * B⁻¹ *
            (p2CenterSum s C (grpOf j) + p2CenterSum s C' (grpOf j)))) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = M * δ * B⁻¹ * (((m * n : ℕ) : ℝ)⁻¹ * p2CenterSum s C (grpOf j) +
            ((m * n : ℕ) : ℝ)⁻¹ * p2CenterSum s C' (grpOf j)) := by rw [hM]; ring
      _ ≤ M * δ * B⁻¹ * (K * A + K * A) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hS hS') (by positivity)
      _ = 2 * M * K * (A / B) * δ := by ring
  · subst hs0
    have hD3 := hD.2 rfl
    subst hD3
    refine ⟨2, two_pos, 1, fun n hn C P C' P' hA hA' X X' hX hX' j => ?_⟩
    have hN1 : (1 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hn
    have hNp : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by linarith
    set Nr : ℝ := ((m * n : ℕ) : ℝ) with hNr
    have hBp : 0 < sepB 3 (m * n) := Real.rpow_pos_of_pos hNp _
    have hF := p2_norm_extForce_sub_le le_rfl hA hA' hX hX' j
    have hS := p2CenterSum_le_card le_rfl hBp C (grpOf j) (fun l hl => hA.2.1 l (grpOf j) hl)
    have hS' := p2CenterSum_le_card le_rfl hBp C' (grpOf j) (fun l hl => hA'.2.1 l (grpOf j) hl)
    have h8 : (8 * sepB 3 (m * n)) ^ (-(0 + 1 : ℝ)) = Nr ^ (3 : ℝ) / 8 := by
      rw [sepB]; exact p2_eighth_rpow hNp
    rw [h8] at hS hS'
    have hBinv : (sepB 3 (m * n))⁻¹ = Nr ^ (3 : ℝ) := by
      rw [sepB, Real.rpow_neg hNp.le, inv_inv]
    have hlip : lipL d 0 3 (m * n) = Nr ^ (20 : ℝ) := by
      unfold lipL; simp only [↓reduceIte]; rfl
    rw [hlip]
    set δ := ⨆ k, ‖(X k).1 - (X' k).1‖ with hδ
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (p2_sup_bound X X' j)
    have hmn : (m : ℝ) * n = Nr := by rw [hNr]; push_cast; ring
    have h66 : Nr ^ (3 : ℝ) * Nr ^ (3 : ℝ) = Nr ^ (6 : ℝ) := by
      rw [← Real.rpow_add hNp]; norm_num
    have h620 : Nr ^ (6 : ℝ) ≤ Nr ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h6 : 0 ≤ Nr ^ (6 : ℝ) := by positivity
    have h3 : 0 ≤ Nr ^ (3 : ℝ) := by positivity
    calc Nr⁻¹ * ‖extForce 0 X j - extForce 0 X' j‖
        ≤ Nr⁻¹ * (m * ((0 + 3) * 2 ^ (0 + 1 : ℝ) * δ * Nr ^ (3 : ℝ) *
            (n * (Nr ^ (3 : ℝ) / 8) + n * (Nr ^ (3 : ℝ) / 8)))) := by
          refine mul_le_mul_of_nonneg_left (hF.trans ?_) (by positivity)
          rw [hBinv]
          gcongr
      _ = 3 / 2 * δ * Nr ^ (6 : ℝ) := by
          have h2 : (2 : ℝ) ^ (0 + 1 : ℝ) = 2 := by norm_num
          rw [h2, ← h66]
          field_simp
          rw [← hmn]; ring
      _ ≤ 2 * Nr ^ (20 : ℝ) * δ := by nlinarith [mul_nonneg hδ0 h6, mul_nonneg hδ0 (sub_nonneg.2 h620)]

end KineticRiesz.Impl.LaneG.Perturb
