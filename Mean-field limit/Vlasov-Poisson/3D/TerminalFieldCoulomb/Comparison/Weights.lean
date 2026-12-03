import Mathlib
import TerminalFieldCoulomb.Frozen.Phase
import TerminalFieldCoulomb.Frozen.PhasePos
import TerminalFieldCoulomb.Frozen.PhaseVel

/-!
# Energy weights `e_k`, `P_k` (supporting estimate `cmp_operator_bound`, the corresponding source passage)

For a configuration `Z = (z_1, …, z_n) ∈ Phase^n` and a pair potential `G` (the regularized local
potential `G_L`):
`e(Z) = Σ_i (1 + |x_i|² + |v_i|²) + (2/N) Σ_{i<j} G(x_i - x_j)`, `P(Z) = (1 + e(Z)/n)^{8n}`.
The arithmetic-geometric mean inequality of the source,
`P_{k+j}(Z, W) ≥ P_k(Z) ∏_l (2 + |w_l|²)^8` (for `G ≥ 0`), is proved here.
-/

namespace TerminalFieldCoulomb.Comparison

open Finset
open scoped BigOperators

/-- `e_k(Z) = Σ_{i≤k}(1+|x_i|²+|v_i|²) + (2/N) Σ_{i<j≤k} G(x_i - x_j)`. -/
noncomputable def energyE (N : ℕ) (G : Space → ℝ) {n : ℕ} (Z : Fin n → Phase) : ℝ :=
  ∑ i, (1 + ‖(Z i).pos‖ ^ 2 + ‖(Z i).vel‖ ^ 2) +
    (2 / (N : ℝ)) * ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      G ((Z p.1).pos - (Z p.2).pos)

/-- `P_k(Z) = (1 + e_k/k)^{8k}` (a power of the mean retained energy; `P_0 = 1`). -/
noncomputable def weightP (N : ℕ) (G : Space → ℝ) {n : ℕ} (Z : Fin n → Phase) : ℝ :=
  (1 + energyE N G Z / n) ^ (8 * n)

/-- The integrable weight `σ(z) = (1 + |z|²)^{-8}` on phase space. -/
noncomputable def sigmaW (z : Phase) : ℝ := ((1 + ‖z‖ ^ 2) ^ 8)⁻¹

section Basic

variable {N : ℕ} {G : Space → ℝ}

theorem norm_sq_phase (z : Phase) : ‖z‖ ^ 2 = ‖z.pos‖ ^ 2 + ‖z.vel‖ ^ 2 := by
  have := WithLp.prod_norm_sq_eq_of_L2 z
  simpa [Phase.pos, Phase.vel] using this

theorem energyE_empty (Z : Fin 0 → Phase) : energyE N G Z = 0 := by
  simp [energyE]

theorem energyE_nonneg (hG : ∀ x, 0 ≤ G x) {n : ℕ} (Z : Fin n → Phase) : 0 ≤ energyE N G Z := by
  unfold energyE
  refine add_nonneg (sum_nonneg fun i _ => by positivity) ?_
  exact mul_nonneg (by positivity) (sum_nonneg fun p _ => hG _)

theorem weightP_nonneg (hG : ∀ x, 0 ≤ G x) {n : ℕ} (Z : Fin n → Phase) : 0 ≤ weightP N G Z := by
  unfold weightP
  have := energyE_nonneg (N := N) hG Z
  positivity

theorem weightP_pos (hG : ∀ x, 0 ≤ G x) {n : ℕ} (Z : Fin n → Phase) : 0 < weightP N G Z := by
  unfold weightP
  have := energyE_nonneg (N := N) hG Z
  positivity

theorem sigmaW_pos (z : Phase) : 0 < sigmaW z := by unfold sigmaW; positivity

theorem sigmaW_le_one (z : Phase) : sigmaW z ≤ 1 := by
  unfold sigmaW
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  nlinarith [sq_nonneg ‖z‖]

/-- A nonnegative continuous function off the origin is nonnegative everywhere. -/
theorem nonneg_of_nonneg_off_zero {G : Space → ℝ} (hc : Continuous G) (h : ∀ x ≠ 0, 0 ≤ G x) :
    ∀ x, 0 ≤ G x := by
  have hcl : IsClosed {x : Space | 0 ≤ G x} := isClosed_le continuous_const hc
  have hd : Dense ({0}ᶜ : Set Space) := dense_compl_singleton _
  have hsub : ({0}ᶜ : Set Space) ⊆ {x | 0 ≤ G x} := fun x hx => h x hx
  have := closure_minimal hsub hcl
  rw [hd.closure_eq] at this
  exact fun x => this (Set.mem_univ x)

end Basic

section Append

variable {N : ℕ} {G : Space → ℝ} {k j : ℕ}

private theorem pair_sum_append_ge (hG : ∀ x, 0 ≤ G x) (Z : Fin k → Phase) (W : Fin j → Phase) :
    ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2), G ((Z p.1).pos - (Z p.2).pos) ≤
      ∑ p ∈ univ.filter (fun p : Fin (k + j) × Fin (k + j) => p.1 < p.2),
        G (((Fin.append Z W) p.1).pos - ((Fin.append Z W) p.2).pos) := by
  set f : Fin k × Fin k → Fin (k + j) × Fin (k + j) :=
    fun p => (Fin.castAdd j p.1, Fin.castAdd j p.2) with hf
  have hinj : Function.Injective f := by
    intro p q h
    simp only [hf, Prod.mk.injEq] at h
    exact Prod.ext (Fin.castAdd_injective _ _ h.1) (Fin.castAdd_injective _ _ h.2)
  have h1 : ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
      G ((Z p.1).pos - (Z p.2).pos) =
      ∑ q ∈ (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).image f,
        G (((Fin.append Z W) q.1).pos - ((Fin.append Z W) q.2).pos) := by
    rw [Finset.sum_image (fun p _ q _ h => hinj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [hf, Fin.append_left]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hG _)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  show Fin.castAdd j p.1 < Fin.castAdd j p.2
  rw [Fin.lt_def] at hp ⊢
  simpa using hp

theorem energyE_append_ge (hG : ∀ x, 0 ≤ G x) (Z : Fin k → Phase) (W : Fin j → Phase) :
    energyE N G Z + ∑ l, (1 + ‖(W l).pos‖ ^ 2 + ‖(W l).vel‖ ^ 2) ≤
      energyE N G (Fin.append Z W) := by
  unfold energyE
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have h := pair_sum_append_ge hG Z W
  have hN : 0 ≤ 2 / (N : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left h hN
  linarith

/-- The mean-energy AM-GM inequality of the source (the corresponding source passage):
`P_{k+j}(Z, W) ≥ P_k(Z) ∏_l (2 + |w_l|²)^8` (for `k = 0` the first entry of the mean is omitted). -/
theorem weightP_append_ge (hG : ∀ x, 0 ≤ G x) (Z : Fin k → Phase) (W : Fin j → Phase) :
    weightP N G Z * ∏ l, (2 + ‖(W l).pos‖ ^ 2 + ‖(W l).vel‖ ^ 2) ^ 8 ≤
      weightP N G (Fin.append Z W) := by
  set A : ℝ := 1 + energyE N G Z / k with hA
  set B : Fin j → ℝ := fun l => 2 + ‖(W l).pos‖ ^ 2 + ‖(W l).vel‖ ^ 2 with hB
  have hek := energyE_nonneg (N := N) hG Z
  have hA1 : 1 ≤ A := by rw [hA]; have : 0 ≤ energyE N G Z / k := by positivity
                         linarith
  have hBpos : ∀ l, 0 < B l := fun l => by simp only [hB]; positivity
  have hkA : (k : ℝ) * A = k + energyE N G Z := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp [energyE_empty]
    · rw [hA]; field_simp
  show A ^ (8 * k) * ∏ l, B l ^ 8 ≤ (1 + energyE N G (Fin.append Z W) / ((k + j : ℕ) : ℝ)) ^ (8 * (k + j))
  rcases Nat.eq_zero_or_pos (k + j) with h0 | hpos
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
    subst hk; subst hj
    simp
  set n : ℕ := k + j with hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
  set M : ℝ := 1 + energyE N G (Fin.append Z W) / n with hM
  have hE := energyE_append_ge (N := N) hG Z W
  have hsum : ∑ l, B l = ∑ l, (1 + ‖(W l).pos‖ ^ 2 + ‖(W l).vel‖ ^ 2) + j := by
    have e : ∀ l, B l = (1 + ‖(W l).pos‖ ^ 2 + ‖(W l).vel‖ ^ 2) + 1 := fun l => by
      simp only [hB]; ring
    simp [e, Finset.sum_add_distrib]
  -- the weighted mean
  have hmean : ((k : ℝ) * A + ∑ l, B l) / n ≤ M := by
    rw [hM, div_le_iff₀ hnpos]
    have : (n : ℝ) = k + j := by simp [hn]
    have e2 : (1 + energyE N G (Fin.append Z W) / n) * n = n + energyE N G (Fin.append Z W) := by
      field_simp
    rw [e2, hkA, this]
    linarith
  -- weighted AM-GM on `Option (Fin j)`
  let w : Option (Fin j) → ℝ := fun o => o.elim ((k : ℝ) / n) (fun _ => 1 / n)
  let z : Option (Fin j) → ℝ := fun o => o.elim A B
  have hw0 : ∀ o ∈ (univ : Finset (Option (Fin j))), 0 ≤ w o := by
    intro o _; cases o <;> simp [w]; positivity
  have hw1 : ∑ o, w o = 1 := by
    simp only [Fintype.sum_option, w, Option.elim_none, Option.elim_some]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) = k + j := by simp [hn]
    field_simp
    linarith
  have hz0 : ∀ o ∈ (univ : Finset (Option (Fin j))), 0 ≤ z o := by
    intro o _; cases o
    · simp [z]; linarith
    · simp [z]; exact (hBpos _).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ w z hw0 hw1 hz0
  have hrhs : ∑ o, w o * z o = ((k : ℝ) * A + ∑ l, B l) / n := by
    simp only [Fintype.sum_option, w, z, Option.elim_none, Option.elim_some]
    simp only [one_div, ← Finset.mul_sum]
    ring
  have hlhs : ∏ o, z o ^ w o = A ^ ((k : ℝ) / n) * ∏ l, B l ^ (1 / (n : ℝ)) := by
    simp only [Fintype.prod_option, z, w, Option.elim_none, Option.elim_some]
  rw [hlhs, hrhs] at hamgm
  have hamgm' := hamgm.trans hmean
  have hbase : 0 ≤ A ^ ((k : ℝ) / n) * ∏ l, B l ^ (1 / (n : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (hBpos l).le _)
  have hpow := pow_le_pow_left₀ hbase hamgm' (8 * n)
  refine le_trans (le_of_eq ?_) hpow
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  · rw [← Real.rpow_natCast (A ^ ((k : ℝ) / n)) (8 * n), ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast A (8 * k)]
    congr 1
    push_cast
    field_simp
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [← Real.rpow_natCast (B l ^ (1 / (n : ℝ))) (8 * n), ← Real.rpow_mul (hBpos l).le,
      ← Real.rpow_natCast (B l) 8]
    congr 1
    push_cast
    field_simp

end Append

end TerminalFieldCoulomb.Comparison
