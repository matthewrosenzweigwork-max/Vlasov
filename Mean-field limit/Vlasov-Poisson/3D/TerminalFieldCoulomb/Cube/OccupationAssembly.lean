import Mathlib
import TerminalFieldCoulomb.Cube.OccupationBad
import TerminalFieldCoulomb.Cube.OccupationDet
import TerminalFieldCoulomb.Cube.OccupationMesh

/-!
# `cube_occupation`: the mesh assembly (the corresponding source passage--the corresponding source passage)

* `occ_mesh_assembly`: from the per-`(s,t)` bound `P{occBad_s} ≤ ε₀` for `s ≤ u`, `u` in a mesh `M`
  (a pair of the net bound at `(s,u)` and at `(s,s)`), the union over the mesh of the events
  "`η < |{s ≤ u : occBad_s}|`" has probability at most `#M · (T ε₀ / η)`.
* `occ_union_numeric`: the arithmetic for `η = N^{-30}`, `#M ≤ C_M N^{20}`, `#F ≤ 27 N^{36}` and a pair
  tail `ε₀ = #F (2 e + 2 e)`: the total is at most `108 C_M T N^{110} e`... (exactly `N^{86}`, relaxed to
  `N^{110}` for `N ≥ 1`).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Finset
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence

/-- Union over the mesh of the Fubini/Markov exceptional events. -/
theorem occ_mesh_assembly {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {ℱ : MeasureTheory.Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {b : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ}
    {Y : ℝ → Ω → PS N} (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {T : ℝ} (M : Finset ℝ) (hM : ∀ u ∈ M, u ∈ Icc (0 : ℝ) T)
    (F : Finset Space) (C1 : ℝ) (Ut : ℝ → Space → ℝ → Phase1 → ℝ) (Us : Space → ℝ → Phase1 → ℝ)
    (hUt : ∀ u y, Measurable fun p : ℝ × Phase1 => Ut u y p.1 p.2)
    (hUs : ∀ y, Measurable fun p : ℝ × Phase1 => Us y p.1 p.2) {ε₀ η : ℝ≥0∞}
    (hη0 : η ≠ 0) (hηt : η ≠ ⊤)
    (hP : ∀ u ∈ M, ∀ s ∈ Icc (0 : ℝ) u,
      P {ω | occBad F C1 (Ut u) Us (fun s => fun i => ((Y s ω).1 i, (Y s ω).2 i)) s} ≤ ε₀) :
    P (⋃ u ∈ M, {ω | η < volume {s ∈ Icc (0 : ℝ) u |
        occBad F C1 (Ut u) Us (fun s => fun i => ((Y s ω).1 i, (Y s ω).2 i)) s}}) ≤
      (M.card : ℝ≥0∞) * (ENNReal.ofReal T * ε₀ / η) := by
  refine occ_mesh_union P M _ hη0 hηt fun u hu => ?_
  have h := occ_exceptional_Y hY hτ (hM u hu).1 F C1 (Ut u) Us (hUt u) hUs (hP u hu) η
  refine h.trans ?_
  gcongr
  exact (hM u hu).2

/-- The arithmetic of the final union bound. -/
theorem occ_union_numeric {N : ℕ} (hN : 1 ≤ N) {T CM X : ℝ} (hT : 0 ≤ T) (hCM : 0 ≤ CM)
    (hX : 0 ≤ X) (Mc Fc : ℕ) (hMc : (Mc : ℝ) ≤ CM * (N : ℝ) ^ 20)
    (hFc : (Fc : ℝ) ≤ 27 * (N : ℝ) ^ 36) :
    (Mc : ℝ≥0∞) * (ENNReal.ofReal T *
        ((Fc : ℝ≥0∞) * (ENNReal.ofReal (2 * X) + ENNReal.ofReal (2 * X))) /
        ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹)) ≤
      ENNReal.ofReal (108 * CM * T * (N : ℝ) ^ 110 * X) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hX2 : 0 ≤ 2 * X := by positivity
  have hNp : 0 ≤ (N : ℝ) ^ 30 := by positivity
  have e : (Mc : ℝ≥0∞) * (ENNReal.ofReal T *
        ((Fc : ℝ≥0∞) * (ENNReal.ofReal (2 * X) + ENNReal.ofReal (2 * X))) /
        ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹)) =
      ENNReal.ofReal ((Mc : ℝ) * ((N : ℝ) ^ 30 * (T * ((Fc : ℝ) * (2 * X + 2 * X))))) := by
    rw [occ_div_eta hN, ← ENNReal.ofReal_natCast Mc, ← ENNReal.ofReal_natCast Fc,
      ← ENNReal.ofReal_add hX2 hX2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul hNp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have h20 : (0 : ℝ) ≤ (N : ℝ) ^ 20 := by positivity
  have h36 : (0 : ℝ) ≤ (N : ℝ) ^ 36 := by positivity
  have hpow : (N : ℝ) ^ 20 * ((N : ℝ) ^ 30 * (N : ℝ) ^ 36) = (N : ℝ) ^ 86 := by ring
  have h86 : (N : ℝ) ^ 86 ≤ (N : ℝ) ^ 110 := pow_le_pow_right₀ hN1 (by norm_num)
  have hFc0 : (0 : ℝ) ≤ Fc := Nat.cast_nonneg _
  have hMc0 : (0 : ℝ) ≤ Mc := Nat.cast_nonneg _
  have step1 : (Mc : ℝ) * ((N : ℝ) ^ 30 * (T * ((Fc : ℝ) * (2 * X + 2 * X)))) ≤
      (CM * (N : ℝ) ^ 20) * ((N : ℝ) ^ 30 * (T * ((27 * (N : ℝ) ^ 36) * (2 * X + 2 * X)))) := by
    have hq : (Fc : ℝ) * (2 * X + 2 * X) ≤ (27 * (N : ℝ) ^ 36) * (2 * X + 2 * X) :=
      mul_le_mul_of_nonneg_right hFc (by positivity)
    have hq2 : T * ((Fc : ℝ) * (2 * X + 2 * X)) ≤ T * ((27 * (N : ℝ) ^ 36) * (2 * X + 2 * X)) :=
      mul_le_mul_of_nonneg_left hq hT
    have hq3 := mul_le_mul_of_nonneg_left hq2 hNp
    exact mul_le_mul hMc hq3 (by positivity) (by positivity)
  refine step1.trans ?_
  have : (CM * (N : ℝ) ^ 20) * ((N : ℝ) ^ 30 * (T * ((27 * (N : ℝ) ^ 36) * (2 * X + 2 * X)))) =
      108 * CM * T * (N : ℝ) ^ 86 * X := by ring
  rw [this]
  have : 0 ≤ 108 * CM * T * X := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h86 this]

end TerminalFieldCoulomb.Cube
