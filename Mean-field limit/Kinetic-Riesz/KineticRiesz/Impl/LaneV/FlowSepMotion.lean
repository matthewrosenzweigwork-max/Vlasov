module

public import KineticRiesz.Impl.LaneG.LemPerturb
public import KineticRiesz.LaneG.PerturbFixed
public import KineticRiesz.LaneG.PerturbAssemble
public import KineticRiesz.LaneG.PerturbForce

/-!
# [FLOW-CD] node V1: eq:motion on the enlarged parameter sets (separation `6B`), `s = 0` (lane V)

Source l.6545-6547: "They hold on slightly enlarged parameter sets with separations > 4B." The staged common assembly
`Perturb.assemble` takes `IsAllowedCenters`, whose separation clause is fixed at `8B` (`B = sepB 3 N`). The
`N^-4`-thickening of `fiv5S` only keeps a separation `> 8B - O(N^-4)`, so [FLOW-CD] needs the motion on centres with
separation `> 6B`. This file re-runs the assembly at one sample size with `6B`, with the external force bound and its
Lipschitz bound proved directly for `s = 0` (`|K_0(y)| = |y|⁻¹`, `|y| ≥ 4B` across groups).
Reuse (provenance): G's staged `Perturb.fixed_motion`, `grpConfig_coreHyp`, `OrbitPkg`, `rieszForce_sub_le_min`;
lane G's `tendsto_lipL_zero`, `tendsto_accelA_zero`. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

theorem norm_rieszForce_zero {y : Pos d} (hy : y ≠ 0) : ‖rieszForce 0 y‖ = ‖y‖⁻¹ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold rieszForce
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), zero_add, Real.rpow_two]
  field_simp

/-- Two particles of different groups, each within `B` of its centre, are `≥ 4B` apart under `6B` separation. -/
theorem four_le_of_sep6 {B : ℝ} {ci cl xj xk : Pos d} (hsep : 6 * B < ‖ci - cl‖)
    (hxj : ‖xj - ci‖ ≤ B) (hxk : ‖xk - cl‖ ≤ B) : 4 * B ≤ ‖xj - xk‖ := by
  have h : ci - cl = (xj - xk) - (xj - ci) + (xk - cl) := by abel
  have h1 := norm_add_le ((xj - xk) - (xj - ci)) (xk - cl)
  have h2 := norm_sub_le (xj - xk) (xj - ci)
  rw [← h] at h1
  linarith

theorem card_filter_grp_le {m n : ℕ} (j : Fin (m * n)) :
    ((Finset.univ.filter (fun j' : Fin (m * n) => grpOf j' ≠ grpOf j)).card : ℝ) ≤ (m * n : ℕ) := by
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- External force bound under `6B` separation. -/
theorem extForce_le_sep6 {m n : ℕ} {B : ℝ} (hB : 0 < B) {C : Fin n → Pos d}
    (hsep : ∀ i l, i ≠ l → 6 * B < ‖C i - C l‖) {X : Config d (m * n)}
    (hX : ∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) (j : Fin (m * n)) :
    ‖extForce 0 X j‖ ≤ (m * n : ℕ) * (4 * B)⁻¹ := by
  unfold extForce
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j' ∈ Finset.univ.filter (fun j' : Fin (m * n) => grpOf j' ≠ grpOf j),
      ‖rieszForce 0 ((X j).1 - (X j').1)‖ ≤ (4 * B)⁻¹ := by
    intro j' hj'
    have hg := (Finset.mem_filter.1 hj').2
    have h4 := four_le_of_sep6 (hsep _ _ (Ne.symm hg)) (hX j) (hX j')
    have hne : (X j).1 - (X j').1 ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [norm_rieszForce_zero hne]
    exact inv_anti₀ (by positivity) h4
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_filter_grp_le j) (by positivity)

theorem sup_bound {N : ℕ} (X X' : Config d N) (k : Fin N) :
    ‖(X k).1 - (X' k).1‖ ≤ ⨆ k, ‖(X k).1 - (X' k).1‖ :=
  le_ciSup (f := fun k => ‖(X k).1 - (X' k).1‖) (Set.finite_range _).bddAbove k

/-- Lipschitz bound of the external force under `6B` separation (both configurations near the same centres). -/
theorem extForce_sub_le_sep6 {m n : ℕ} {B : ℝ} (hB : 0 < B) {C : Fin n → Pos d}
    (hsep : ∀ i l, i ≠ l → 6 * B < ‖C i - C l‖) {X X' : Config d (m * n)}
    (hX : ∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) (hX' : ∀ j, ‖(X' j).1 - C (grpOf j)‖ ≤ B) (j : Fin (m * n)) :
    ‖extForce 0 X j - extForce 0 X' j‖ ≤
      (m * n : ℕ) * (6 * (⨆ k, ‖(X k).1 - (X' k).1‖) * (4 * B) ^ (-(2 : ℝ))) := by
  set δ := ⨆ k, ‖(X k).1 - (X' k).1‖ with hδ
  have hdiff : extForce 0 X j - extForce 0 X' j =
      ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
        (rieszForce 0 ((X j).1 - (X j').1) - rieszForce 0 ((X' j).1 - (X' j').1)) := by
    unfold extForce; rw [← Finset.sum_sub_distrib]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j' ∈ Finset.univ.filter (fun j' : Fin (m * n) => grpOf j' ≠ grpOf j),
      ‖rieszForce 0 ((X j).1 - (X j').1) - rieszForce 0 ((X' j).1 - (X' j').1)‖ ≤
        6 * δ * (4 * B) ^ (-(2 : ℝ)) := by
    intro j' hj'
    have hg := (Finset.mem_filter.1 hj').2
    have h4 := four_le_of_sep6 (hsep _ _ (Ne.symm hg)) (hX j) (hX j')
    have h4' := four_le_of_sep6 (hsep _ _ (Ne.symm hg)) (hX' j) (hX' j')
    have hpt := rieszForce_sub_le_min (s := 0) le_rfl (by positivity : (0 : ℝ) < 4 * B) h4 h4'
    have hab : ‖((X j).1 - (X j').1) - ((X' j).1 - (X' j').1)‖ ≤ 2 * δ := by
      have e : ((X j).1 - (X j').1) - ((X' j).1 - (X' j').1) =
          ((X j).1 - (X' j).1) - ((X j').1 - (X' j').1) := by abel
      rw [e]
      have := norm_sub_le ((X j).1 - (X' j).1) ((X j').1 - (X' j').1)
      linarith [sup_bound X X' j, sup_bound X X' j']
    have hp : (0 : ℝ) ≤ (4 * B) ^ (-(0 + 2 : ℝ)) := by positivity
    calc _ ≤ (0 + 3) * ‖((X j).1 - (X j').1) - ((X' j).1 - (X' j').1)‖ * (4 * B) ^ (-(0 + 2 : ℝ)) := hpt
      _ ≤ (0 + 3) * (2 * δ) * (4 * B) ^ (-(0 + 2 : ℝ)) := by gcongr
      _ = 6 * δ * (4 * B) ^ (-(2 : ℝ)) := by rw [show (0 : ℝ) + 2 = 2 by norm_num]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h0 : 0 ≤ (⨆ k, ‖(X k).1 - (X' k).1‖) := (norm_nonneg _).trans (sup_bound X X' j)
  exact mul_le_mul_of_nonneg_right (card_filter_grp_le j) (by positivity)

/-- `(4B)⁻¹ ≤ N^20` and `6 (4B)^-2 ≤ N^20` at `B = sepB 3 N`, `N ≥ 1`. -/
theorem sepB_bounds {N : ℕ} (hN : 1 ≤ N) :
    (4 * sepB 3 N)⁻¹ ≤ (N : ℝ) ^ (20 : ℝ) ∧ 6 * (4 * sepB 3 N) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (20 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : sepB 3 N = (N : ℝ) ^ (-(3 : ℝ)) := rfl
  have hBp : 0 < sepB 3 N := sepB_pos (by omega)
  have h3 : (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h6 : (N : ℝ) ^ (6 : ℝ) ≤ (N : ℝ) ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hinv : (sepB 3 N)⁻¹ = (N : ℝ) ^ (3 : ℝ) := by
    rw [hB, Real.rpow_neg hN0.le, inv_inv]
  have hsq : (4 * sepB 3 N) ^ (-(2 : ℝ)) = (N : ℝ) ^ (6 : ℝ) / 16 := by
    rw [Real.rpow_neg (by linarith), Real.mul_rpow (by norm_num) hBp.le, hB,
      ← Real.rpow_mul hN0.le]
    rw [show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num, show -(3 : ℝ) * 2 = -6 by norm_num,
      Real.rpow_neg hN0.le]
    field_simp
  have hp3 : 0 ≤ (N : ℝ) ^ (3 : ℝ) := by positivity
  constructor
  · rw [mul_inv, hinv]; nlinarith
  · rw [hsq]; nlinarith

/-- **eq:motion with `6B` separation** (one-`n` re-run of `Perturb.assemble`, pairs, `s = 0`). -/
theorem motion_sep6 (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {ρP : ℝ}
    (Orb : ℕ → (ℝ → Config d 2) → Prop)
    (hOrb : ∃ K, 0 ≤ K ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ 2 * n →
      ∀ w, Orb (2 * n) w → OrbitPkg (m := 2) 0 lam 3 1000 ρP K A₀ (2 * n) w) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n →
      ∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d 2),
        (∀ i, ‖P i‖ ≤ ρP) → (∀ i l, i ≠ l → 6 * sepB 3 (2 * n) < ‖C i - C l‖) →
        (∀ i, Orb (2 * n) (w i)) →
        ∃ x : ℝ → Config d (2 * n),
          IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (grpConfig C P w 0) x ∧
          (∀ x', IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))
              (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), x' t = x t) ∧
          ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j,
            ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) ∧
            ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) := by
  obtain ⟨K, hK, hOrbK⟩ := hOrb
  obtain ⟨N₁, hN₁⟩ := hOrbK lam hlam
  set E := Real.exp (K / 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  obtain ⟨N₄, hN₄⟩ := eventually_le_of_tendsto_zero (tendsto_lipL_zero (d := d))
    (ε := 1 / (4 * lam * E)) (by positivity)
  obtain ⟨N₅, hN₅⟩ := eventually_le_of_tendsto_zero (tendsto_accelA_zero (d := d))
    (ε := 1 / (8 * lam * E)) (by positivity)
  refine ⟨2 * lam * E, by positivity, max 1 (max N₁ (max N₄ N₅)), ?_⟩
  intro n hn C P w hP hsep hw
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hnN₁, hnN₄, hnN₅⟩ := hn
  set N := 2 * n with hNdef
  set T := stepH 1000 N with hTdef
  set B := sepB 3 N with hBdef
  set A := lam * ((N : ℕ) : ℝ) ^ (20 : ℝ) with hAdef
  have hT : 0 < T := stepH_pos (by omega)
  have hB : 0 < B := sepB_pos (by omega)
  have hN20 : (0 : ℝ) ≤ ((N : ℕ) : ℝ) ^ (20 : ℝ) := by positivity
  have hA : 0 ≤ A := by positivity
  obtain ⟨hb1, hb2⟩ := sepB_bounds (N := N) (by omega)
  have hNr : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNr' : ((2 * n : ℕ) : ℝ) ≠ 0 := hNr.ne'
  have hLT : A * T ^ 2 * E ≤ 1 / 4 := by
    have h4 := hN₄ N hnN₄
    simp only [lipL, ↓reduceIte] at h4
    have hc : 0 < 4 * lam * E := by positivity
    rw [le_div_iff₀ hc] at h4
    calc A * T ^ 2 * E = ((N : ℕ) : ℝ) ^ (20 : ℝ) * stepH 1000 N ^ 2 * (4 * lam * E) / 4 := by
          rw [hAdef, hTdef]; ring
      _ ≤ 1 / 4 := by linarith
  have hsmB : 2 * A * E * T ^ 2 ≤ B / 4 := by
    have h5 := hN₅ N hnN₅
    simp only [accelA, ↓reduceIte] at h5
    have hc : 0 < 8 * lam * E := by positivity
    rw [le_div_iff₀ hc, div_mul_eq_mul_div, div_le_iff₀ hB] at h5
    calc 2 * A * E * T ^ 2 = ((N : ℕ) : ℝ) ^ (20 : ℝ) * stepH 1000 N ^ 2 * (8 * lam * E) / 4 := by
          rw [hAdef, hTdef]; ring
      _ ≤ 1 * B / 4 := by gcongr
      _ = B / 4 := by ring
  have hext : ∀ X : Config d (2 * n), (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (2 * n : ℕ)) • extForce 0 X j‖ ≤ A := fun X hX j => by
    have h1 := extForce_le_sep6 hB hsep hX j
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc lam / ((2 * n : ℕ) : ℝ) * ‖extForce 0 X j‖
        ≤ lam / ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) * (4 * B)⁻¹) := by gcongr
      _ = lam * (4 * B)⁻¹ := by field_simp
      _ ≤ A := by rw [hAdef]; gcongr
  have hextL : ∀ X X' : Config d (2 * n), (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) →
      (∀ j, ‖(X' j).1 - C (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (2 * n : ℕ)) • (extForce 0 X j - extForce 0 X' j)‖ ≤
        A * ⨆ k, ‖(X k).1 - (X' k).1‖ := fun X X' hX hX' j => by
    have h1 := extForce_sub_le_sep6 hB hsep hX hX' j
    have hδ0 : 0 ≤ (⨆ k, ‖(X k).1 - (X' k).1‖) := (norm_nonneg _).trans (sup_bound X X' j)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc lam / ((2 * n : ℕ) : ℝ) * ‖extForce 0 X j - extForce 0 X' j‖
        ≤ lam / ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) *
            (6 * (⨆ k, ‖(X k).1 - (X' k).1‖) * (4 * B) ^ (-(2 : ℝ)))) := by gcongr
      _ = lam * (6 * (4 * B) ^ (-(2 : ℝ))) * (⨆ k, ‖(X k).1 - (X' k).1‖) := by field_simp
      _ ≤ A * ⨆ k, ‖(X k).1 - (X' k).1‖ := by rw [hAdef]; gcongr
  have hW := fun i => hN₁ n hnN₁ (w i) (hw i)
  choose ρ τ₀ hτ₀ ρm hρm hgo hρ hint hMt hsm hdisp using hW
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hρmin : 0 < Finset.univ.inf' Finset.univ_nonempty ρm := (Finset.lt_inf'_iff _).2 fun i _ => hρm i
  have hH : CoreHyp 0 lam T A K B (Finset.univ.inf' Finset.univ_nonempty ρm) τ₀ C (grpConfig C P w) ρ :=
    grpConfig_coreHyp hτ₀ hgo (fun i t ht => (Finset.inf'_le _ (Finset.mem_univ i)).trans (hρ i t ht)) hint hMt
      (fun i t ht => by
        have := hsm i t ht
        simp only [accelA, ↓reduceIte] at this
        simpa only [hAdef, mul_assoc] using this)
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hsmB)
      (fun i t ht a => hdisp i (P i) (hP i) t ht a) hext
  have hsepC : ∀ i l, i ≠ l → 4 * B ≤ ‖C i - C l‖ := fun i l h => by linarith [hsep i l h]
  obtain ⟨x, hx, hu, hb⟩ := fixed_motion le_rfl hlam hA hK hB hρmin hT.le hH hsepC hA (by linarith) hextL
  refine ⟨x, hx, hu, fun t ht j => ?_⟩
  obtain ⟨h1, h2⟩ := hb t ht j
  constructor
  · refine h1.trans (le_of_eq ?_); rw [hAdef]; ring
  · refine h2.trans (le_of_eq ?_); rw [hAdef]; ring

end KineticRiesz.Impl.LaneV
