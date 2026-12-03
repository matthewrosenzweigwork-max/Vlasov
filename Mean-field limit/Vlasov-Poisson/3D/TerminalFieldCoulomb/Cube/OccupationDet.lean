import Mathlib
import TerminalFieldCoulomb.Cube.OccupationBad

/-!
# Occupation after propagation: the net step at a fixed time (W6, the corresponding source passage--the corresponding source passage)

* `occ_avg_lip`: an average `(1/N) Σ_i U x (Z_i)` of `L`-Lipschitz (in `x`) functions is `L`-Lipschitz.
* `occ_det_sup`: if `¬ occBad F C₁ Ut Us Z s`, `L ≥ 0`, `L δ ≤ C₁`, `F` is a `δ`-net of `B_R` and `Ut`, `Us` are
  `L`-Lipschitz in `x` uniformly, then both averages are `≤ 2C₁` for every `‖x‖ ≤ R`.
* `occBad_prob_le`: `P(occBad_s) ≤ #F (ε_t + ε_s)` from the pointwise tails at `(s,t)` and `(s,s)`.
-/

namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory
open scoped ENNReal
open TerminalFieldCoulomb.Hierarchy

theorem occ_avg_lip {N : ℕ} (U : Space → Phase1 → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y z, |U x z - U y z| ≤ L * ‖x - y‖) (Z : Fin N → Phase1) (x y : Space) :
    |(1 / (N : ℝ)) * ∑ i, U x (Z i) - (1 / (N : ℝ)) * ∑ i, U y (Z i)| ≤ L * ‖x - y‖ := by
  by_cases hN : N = 0
  · subst hN; simp; positivity
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
  calc 1 / (N : ℝ) * |∑ i, (U x (Z i) - U y (Z i))|
      ≤ 1 / (N : ℝ) * ∑ i : Fin N, L * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hlip x y _)) (by positivity)
    _ = L * ‖x - y‖ := by simp; field_simp

theorem occ_det_sup {N : ℕ} (F : Finset Space) (C1 : ℝ) (Ut Us : Space → ℝ → Phase1 → ℝ)
    (Z : ℝ → Fin N → Phase1) (s : ℝ) {L δ R : ℝ} (hL : 0 ≤ L) (hLδ : L * δ ≤ C1)
    (hF : ∀ x : Space, ‖x‖ ≤ R → ∃ y ∈ F, ‖x - y‖ ≤ δ)
    (hlt : ∀ x y z, |Ut x s z - Ut y s z| ≤ L * ‖x - y‖)
    (hls : ∀ x y z, |Us x s z - Us y s z| ≤ L * ‖x - y‖)
    (hnb : ¬ occBad F C1 Ut Us Z s) :
    ∀ x : Space, ‖x‖ ≤ R →
      (1 / (N : ℝ)) * ∑ i, Ut x s (Z s i) ≤ 2 * C1 ∧
      (1 / (N : ℝ)) * ∑ i, Us x s (Z s i) ≤ 2 * C1 := by
  intro x hx
  obtain ⟨y, hyF, hxy⟩ := hF x hx
  have hb : ¬ (C1 < (1 / (N : ℝ)) * ∑ i, Ut y s (Z s i) ∨
      C1 < (1 / (N : ℝ)) * ∑ i, Us y s (Z s i)) := fun h => hnb ⟨y, hyF, h⟩
  rw [not_or, not_lt, not_lt] at hb
  have h2 : L * ‖x - y‖ ≤ L * δ := mul_le_mul_of_nonneg_left hxy hL
  have a1 := (abs_le.1 (occ_avg_lip (fun x z => Ut x s z) hL hlt (Z s) x y)).2
  have a2 := (abs_le.1 (occ_avg_lip (fun x z => Us x s z) hL hls (Z s) x y)).2
  constructor <;> linarith [hb.1, hb.2]

theorem occBad_prob_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ} (F : Finset Space)
    (C1 : ℝ) (Ut Us : Space → ℝ → Phase1 → ℝ) (Z : Ω → ℝ → Fin N → Phase1) (s : ℝ)
    {εt εs : ℝ≥0∞}
    (ht : ∀ y ∈ F, P {ω | C1 < (1 / (N : ℝ)) * ∑ i, Ut y s (Z ω s i)} ≤ εt)
    (hs : ∀ y ∈ F, P {ω | C1 < (1 / (N : ℝ)) * ∑ i, Us y s (Z ω s i)} ≤ εs) :
    P {ω | occBad F C1 Ut Us (Z ω) s} ≤ (F.card : ℝ≥0∞) * (εt + εs) := by
  have hsub : {ω | occBad F C1 Ut Us (Z ω) s} ⊆ ⋃ y ∈ F,
      ({ω | C1 < (1 / (N : ℝ)) * ∑ i, Ut y s (Z ω s i)} ∪
        {ω | C1 < (1 / (N : ℝ)) * ∑ i, Us y s (Z ω s i)}) := by
    intro ω hω
    obtain ⟨y, hy, h⟩ := hω
    simp only [mem_iUnion]
    exact ⟨y, hy, h⟩
  calc _ ≤ P (⋃ y ∈ F, ({ω | C1 < (1 / (N : ℝ)) * ∑ i, Ut y s (Z ω s i)} ∪
        {ω | C1 < (1 / (N : ℝ)) * ∑ i, Us y s (Z ω s i)})) := measure_mono hsub
    _ ≤ ∑ y ∈ F, P ({ω | C1 < (1 / (N : ℝ)) * ∑ i, Ut y s (Z ω s i)} ∪
        {ω | C1 < (1 / (N : ℝ)) * ∑ i, Us y s (Z ω s i)}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ F, (εt + εs) := Finset.sum_le_sum fun y hy =>
        (measure_union_le _ _).trans (add_le_add (ht y hy) (hs y hy))
    _ = _ := by simp [mul_add]

end TerminalFieldCoulomb.Cube
