import Mathlib
import TerminalFieldCoulomb.Cube.Parameters
import TerminalFieldCoulomb.Recovery.OriginalTransferAux
import TerminalFieldCoulomb.Comparison.KernelLp

/-!
# Parameter plumbing for `cube_unclipped` (manuscript the corresponding source passage)

Source (the corresponding source passage): "The hypothesis of (eq:ordinary) holds because
`(q/ν) κ² (1+2R)^16 ≤ C J exp[-(1/2 - 16/100) L] → 0`.  Thus (eq:pairimpulse) applies with
`κ ≤ C a ≤ C √ν`, the new constant threshold satisfies `b² ≤ ν`, and (eq:auxpath) and the
original-law argument following it prove both conclusions."

The proved `Hierarchy.rec_aux_path` takes the `eq:ordinary` premise as a `Tendsto` along `atTop`
of full sequences `(q, ν, a, R)`, while `cube_parameters` gives it only along the remaining indices
`L ≤ J^{3/4}`.  This file supplies

* `cube_aux_rate_le`: the the corresponding source passage rate bound `C((1+R)^16 κ + b² + (1+R)^4 √ν) ≤ C K / R` for the
  cube parameters (`κ ≤ e² √ν`, `b² ≤ ν`, `Γ ≥ 0`), the cube analogue of
  `Recovery.aux_rate_le_div_RParam`;
* `cubeQ, cubeA, cubeR`: sequences equal to `q, a, R` of `cube_parameters` on the remaining indices
  (and to harmless values `4, 0, 1` elsewhere, where no claim is made), and
  `cube_aux_path_premises`, which verifies for them every sequence premise of `rec_aux_path`
  (`4 ≤ q` eventually, `0 < ν ≤ 1` eventually, the `eq:ordinary` `Tendsto` along `atTop`).
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology
open TerminalFieldCoulomb.Prep

/-- The the corresponding source passage / the corresponding source passage rate: with `Γ_N ≥ 0`, `κ ≤ e² √ν` and `b² ≤ ν`, the `eq:auxpath` bound is at
most `C (2^16 e² + 1 + 2^4) / R`, `R = R_N`. -/
theorem cube_aux_rate_le {N : ℕ} {ν C κ b : ℝ} (hν : 0 < ν) (hΓ : 0 ≤ gammaN N ν)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ Real.exp 2 * Real.sqrt ν) (hb : b ^ 2 ≤ ν) (hC : 0 ≤ C) :
    C * ((1 + RParam N ν) ^ 16 * κ + b ^ 2 + (1 + RParam N ν) ^ 4 * Real.sqrt ν) ≤
      C * (2 ^ 16 * Real.exp 2 + 1 + 2 ^ 4) / RParam N ν := by
  set G := gammaN N ν with hG
  set R := RParam N ν with hR
  have hRe : R = Real.exp (G / 100) := rfl
  have hR1 : 1 ≤ R := by rw [hRe]; exact Real.one_le_exp (by positivity)
  have hRinv : R⁻¹ = Real.exp (-(G / 100)) := by rw [hRe, Real.exp_neg]
  have hνG : ν ≤ Real.exp (-G) := nu_le_exp_neg_gammaN hν
  have hsq : Real.sqrt ν ≤ Real.exp (-G / 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]; convert hνG using 2; push_cast; ring
  have hκ' : κ ≤ Real.exp 2 * Real.exp (-G / 2) :=
    hκ.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)
  have h2R : 1 + R ≤ 2 * R := by linarith
  have hR16 : (1 + R) ^ 16 ≤ 2 ^ 16 * Real.exp (16 * G / 100) := by
    calc (1 + R) ^ 16 ≤ (2 * R) ^ 16 := pow_le_pow_left₀ (by linarith) h2R 16
      _ = 2 ^ 16 * Real.exp (16 * G / 100) := by
          rw [mul_pow, hRe, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hR4 : (1 + R) ^ 4 ≤ 2 ^ 4 * Real.exp (4 * G / 100) := by
    calc (1 + R) ^ 4 ≤ (2 * R) ^ 4 := pow_le_pow_left₀ (by linarith) h2R 4
      _ = 2 ^ 4 * Real.exp (4 * G / 100) := by
          rw [mul_pow, hRe, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hE := Real.exp_pos
  have t1 : (1 + R) ^ 16 * κ ≤ 2 ^ 16 * Real.exp 2 * R⁻¹ := by
    calc _ ≤ (2 ^ 16 * Real.exp (16 * G / 100)) * (Real.exp 2 * Real.exp (-G / 2)) :=
          mul_le_mul hR16 hκ' hκ0 (by positivity)
      _ = 2 ^ 16 * Real.exp 2 * Real.exp (16 * G / 100 + -G / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 ^ 16 * Real.exp 2 * R⁻¹ := by
          rw [hRinv]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have t2 : b ^ 2 ≤ R⁻¹ := by
    rw [hRinv]; exact hb.trans (hνG.trans (Real.exp_le_exp.2 (by linarith)))
  have t3 : (1 + R) ^ 4 * Real.sqrt ν ≤ 2 ^ 4 * R⁻¹ := by
    calc _ ≤ (2 ^ 4 * Real.exp (4 * G / 100)) * Real.exp (-G / 2) :=
          mul_le_mul hR4 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 2 ^ 4 * Real.exp (4 * G / 100 + -G / 2) := by rw [Real.exp_add]; ring
      _ ≤ 2 ^ 4 * R⁻¹ := by
          rw [hRinv]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [mul_div_assoc, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith

section Extension

open scoped Classical

/-- Modifying a sequence off a set `S` by `0` preserves a limit `0` along `atTop ⊓ 𝓟 S`. -/
theorem tendsto_ite_zero_atTop {S : Set ℕ} {g : ℕ → ℝ} (h : Tendsto g (atTop ⊓ 𝓟 S) (𝓝 0)) :
    Tendsto (fun N => if N ∈ S then g N else 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  have h1 := Filter.eventually_inf_principal.1 (h ε hε)
  filter_upwards [h1] with N hN
  by_cases hS : N ∈ S
  · simpa [hS] using hN hS
  · simpa [hS] using hε

/-- A property holding eventually along `atTop ⊓ 𝓟 S` holds eventually along `atTop` on `S`. -/
theorem eventually_atTop_of_mem {S : Set ℕ} {P : ℕ → Prop}
    (h : ∀ᶠ N in atTop ⊓ 𝓟 S, P N) : ∀ᶠ N in atTop, N ∈ S → P N :=
  Filter.eventually_inf_principal.1 h

/-- The remaining indices `L ≤ J^{3/4}` as a set. -/
def cubeRemaining (ν : ℕ → ℝ) : Set ℕ := {N : ℕ | Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)}

/-- `q = ⌊J⌋` on the remaining indices, `4` elsewhere. -/
noncomputable def cubeQ (ν : ℕ → ℝ) (N : ℕ) : ℝ :=
  if N ∈ cubeRemaining ν then (qC N : ℝ) else 4

/-- `a = H e^{L/4}` on the remaining indices, `0` elsewhere. -/
noncomputable def cubeA (ν : ℕ → ℝ) (N : ℕ) : ℝ :=
  if N ∈ cubeRemaining ν then aC N (ν N) else 0

/-- `R = R_N` on the remaining indices, `1` elsewhere. -/
noncomputable def cubeR (ν : ℕ → ℝ) (N : ℕ) : ℝ :=
  if N ∈ cubeRemaining ν then RParam N (ν N) else 1

theorem cubeQ_of_mem {ν : ℕ → ℝ} {N : ℕ} (h : N ∈ cubeRemaining ν) : cubeQ ν N = qC N := by
  simp [cubeQ, h]

theorem cubeA_of_mem {ν : ℕ → ℝ} {N : ℕ} (h : N ∈ cubeRemaining ν) :
    cubeA ν N = aC N (ν N) := by
  simp [cubeA, h]

theorem cubeR_of_mem {ν : ℕ → ℝ} {N : ℕ} (h : N ∈ cubeRemaining ν) :
    cubeR ν N = RParam N (ν N) := by
  simp [cubeR, h]

theorem remainingIndices_eq (ν : ℕ → ℝ) : remainingIndices ν = atTop ⊓ 𝓟 (cubeRemaining ν) := rfl

/-- **Premises of `rec_aux_path` for the cube parameters** (the corresponding source passage): for the sequences
`cubeQ, ν, cubeA, cubeR`, `4 ≤ q` eventually, `0 < ν ≤ 1` eventually, and the `eq:ordinary` premise
`(q/ν) κ² (1+2R)^16 → 0` holds along `atTop`. -/
theorem cube_aux_path_premises {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hν0 : Tendsto ν atTop (𝓝 0)) {C : ℝ} (hC : 0 ≤ C)
    (hcond : ∃ c, C < c ∧ ∀ᶠ N : ℕ in atTop,
      c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) :
    (∀ᶠ N in atTop, 4 ≤ cubeQ ν N) ∧ (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) ∧
    Tendsto (fun N => cubeQ ν N * Comparison.kappa (cubeA ν N) (cubeQ ν N) ^ 2 *
      (1 + 2 * cubeR ν N) ^ 16 / ν N) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcL⟩ := hcond
  have hcond' : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ) :=
    ⟨c, lt_of_le_of_lt hC hc, hcL⟩
  have hrem := cube_parameters_remaining hpos hC ⟨c, hc, hcL⟩
  have hev := eventually_atTop_of_mem (S := cubeRemaining ν) hrem.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hev] with N hN
    by_cases hS : N ∈ cubeRemaining ν
    · rw [cubeQ_of_mem hS]; exact (hN hS).2.2.1
    · simp [cubeQ, hS]
  · filter_upwards [hν0.eventually (Iic_mem_nhds one_pos), eventually_ge_atTop 1] with N h1 h2
    exact ⟨hpos N h2, h1⟩
  · have h := tendsto_ite_zero_atTop (S := cubeRemaining ν) hrem.2.2.1
    refine h.congr fun N => ?_
    by_cases hS : N ∈ cubeRemaining ν
    · simp only [hS, ite_true]
      rw [cubeQ_of_mem hS, cubeA_of_mem hS, cubeR_of_mem hS]
      rfl
    · have h4 : Comparison.kappa (cubeA ν N) (cubeQ ν N) = 0 := by
        simp only [cubeA, cubeQ, hS, ite_false, Comparison.kappa]
        exact Real.zero_rpow (by norm_num)
      simp only [hS, ite_false, h4]
      simp

end Extension

end TerminalFieldCoulomb.Cube
