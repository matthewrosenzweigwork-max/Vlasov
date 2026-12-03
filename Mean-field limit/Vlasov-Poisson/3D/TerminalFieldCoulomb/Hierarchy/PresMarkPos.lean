import Mathlib
import TerminalFieldCoulomb.Hierarchy.PresMarkTest
import TerminalFieldCoulomb.Prescribed.PresProp
import TerminalFieldCoulomb.Hierarchy.MarkedPieces
import TerminalFieldCoulomb.Hierarchy.MarkedLevels

/-!
# Positivity and measurability of the prescribed mark (`cmp_marked_eq` consumers; A39(a))

For the normalized prescribed test transported to `Phase1`,
`w(s, z) = testW … t s (toPhaseL z)` (the corresponding source passage), `testW_mark_pos_measurable` gives, for every
`s ∈ [0, t]`, measurability of `w(s, ·)` (from the `C^{1,2}` regularity of
`testW_mark_backward`) and the two-sided bound `C⁻¹ ≤ w(s, ·) ≤ C`, in particular `w > 0`
(the corresponding source passage, from `pres_w_estimates`: `testZ > 0` and `P_{s,t} e^{dh} > 0`).  These are the positivity
and measurability inputs of the `Cᵢ` and `S₃` clauses (`norm_fluxC_le_ae`,
`abs_omSource_clip_le_ae`).  The hypotheses are those of `pres_w_estimates` (with horizon
`T = t`) together with the `C²` field data of `testW_mark_backward`.

General levels `k ≤ N` (A39(b)).  The wrappers (`cmp_marked_eq_exists_prepared`,
`zetaAux_markedMarginal`, …) are stated for `N = k + m` syntactically.  For a system of `N`
particles and a level `k ≤ N` one writes `N = k + m` with `m = N − k` (`exists_add_eq_of_le`)
and substitutes; `forall_le_of_forall_add` packages this for any statement indexed by the
particle number, and `markedMarginalCast_rfl` / `markedMarginalCast_eq` identify the general-level
marginal `markedMarginalCast` with `markedMarginal` after the substitution (`m := N − k` with the
cast `k + (N − k) = N`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Potential

universe u

/-- **The prescribed mark is positive and measurable on `Phase1`** (A39(a)). -/
theorem testW_mark_pos_measurable {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {B B₂ M : ℝ} (hB : 0 ≤ B) {a : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (x : Space) (ℓ : Fin 3) {d : ℝ} (hd : |d| * (a ^ 2)⁻¹ ≤ 1) {t : ℝ}
    (ht : 0 < t) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hE : IsC1SpaceField E DE)
    (hD2 : ∀ r x, HasFDerivAt (DE r) (D2E r x) x) (hD2c : Continuous (uncurry D2E))
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hD2E : ∀ r x, ‖D2E r x‖ ≤ B₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc 0 t,
      Measurable (fun z : Phase1 => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z)) ∧
      ∀ z : Phase1, 0 < testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z) ∧
        C⁻¹ ≤ testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z) ∧
        testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z) ≤ C := by
  obtain ⟨C, hC1, hC⟩ := pres_w_estimates.{u} ht.le hf₀ hψ M B hB
  obtain ⟨h12, -, -⟩ := testW_mark_backward hψ hB ha x ℓ d ht P Bm hBm hν.1 hE hD2 hD2c hM hDE
    hD2E f₀
  refine ⟨C, hC1, fun s hs => ⟨(isC12On_continuous_slice h12 hs).measurable, fun z => ?_⟩⟩
  have h := (hC P Bm hBm ν hν E DE hE hM hDE a ha ha1 t ⟨ht.le, le_rfl⟩ x ℓ d hd s hs).1
    (toPhaseL z)
  exact ⟨(inv_pos.2 (by linarith)).trans_le h.1, h.1, h.2⟩

/-! ### General levels `k ≤ N` (A39(b)) -/

theorem exists_add_eq_of_le {k N : ℕ} (h : k ≤ N) : ∃ m, k + m = N :=
  ⟨N - k, Nat.add_sub_cancel' h⟩

/-- Instantiation pattern: a statement proved for every particle number `k + m` holds for every
`N ≥ k`. -/
theorem forall_le_of_forall_add {P : ℕ → Prop} {k : ℕ} (h : ∀ m, P (k + m)) {N : ℕ}
    (hk : k ≤ N) : P N := by
  obtain ⟨m, rfl⟩ := exists_add_eq_of_le hk
  exact h m

theorem markedMarginalCast_rfl (k m : ℕ) (G : Existence.PS (k + m) → ℝ) (w : Phase1 → ℝ) :
    markedMarginalCast k m rfl G w = markedMarginal k m G w := rfl

/-- `markedMarginalCast` for `m = N − k`: after the substitution `N = k + m` it is
`markedMarginal`; the proof of `k + m = N` is irrelevant. -/
theorem markedMarginalCast_eq {k m N : ℕ} (h h' : k + m = N) (G : Existence.PS N → ℝ)
    (w : Phase1 → ℝ) : markedMarginalCast k m h G w = markedMarginalCast k m h' G w := rfl

theorem markedMarginalCast_sub (k N : ℕ) (hk : k ≤ N) (G : Existence.PS N → ℝ)
    (w : Phase1 → ℝ) :
    markedMarginalCast k (N - k) (Nat.add_sub_cancel' hk) G w =
      markedMarginal k (N - k) (fun z => G (castPS (Nat.add_sub_cancel' hk) z)) w := rfl

end TerminalFieldCoulomb.Hierarchy
