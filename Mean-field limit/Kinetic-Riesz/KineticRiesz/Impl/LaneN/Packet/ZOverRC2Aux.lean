module

public import KineticRiesz.Impl.LaneN.Packet.Section0
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # lem:packet S-C4 auxiliary lemmas (`ZOverRC2Aux`)
Author: Lane N (Haiku 5.5), 2026-12-16. Plan: Workers/N/notes/SC4_PLAN.txt, sub-lemmas L1-L4.
These lemmas do not use S-C3 and do not use the smallness premise `hsmall4`.
`hsmall4 : 12 * |lam| * M / (s - delta) <= 1` (coordinator ruling, STATEMENT_DECISIONS) is an internal helper premise
of the headline `z_over_r_C2` (file `ZOverRC2.lean`). The consumer takes it inside its existential `lam0`
(the lem:packet provider picks M first and then lam small, P12_P16_SPLIT l.220/257), so no headline hypothesis is added.
Contents: L1 `inv_one_add_bound` (unit and inverse bound for `1 + T`), L2 `norm_iteratedFDeriv_smul_fderiv`
(derivatives of `c • fderiv g`), L3 `contDiff_slice` (slice of a jointly C^3 family), L4 `ckB2_smul_fderiv`
(`CkB 2 K (c • fderiv g)` from pointwise bounds). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

/-- L1: a perturbation `1 + T` with `‖T‖ ≤ 1/2` is a unit whose inverse has norm at most `2`. -/
theorem inv_one_add_bound {d : ℕ} (T : Pos d →L[ℝ] Pos d) (hT : ‖T‖ ≤ 1 / 2) :
    IsUnit (1 + T) ∧ ‖Ring.inverse (1 + T)‖ ≤ 2 := by
  have hu : IsUnit (1 + T) := by
    have ht : ‖-T‖ < 1 := by rw [norm_neg]; linarith
    have h : IsUnit (1 - -T) := (Units.oneSub (-T) ht).isUnit
    rwa [sub_neg_eq_add] at h
  refine ⟨hu, ?_⟩
  have hmul : Ring.inverse (1 + T) * (1 + T) = 1 := Ring.inverse_mul_cancel _ hu
  have hsum : Ring.inverse (1 + T) + Ring.inverse (1 + T) * T = 1 := by
    rw [mul_add, mul_one] at hmul
    exact hmul
  have hw : Ring.inverse (1 + T) = 1 - Ring.inverse (1 + T) * T := eq_sub_of_add_eq hsum
  have h1 : ‖(1 : Pos d →L[ℝ] Pos d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hn : ‖Ring.inverse (1 + T)‖ ≤ 1 + ‖Ring.inverse (1 + T)‖ * (1 / 2) := by
    calc ‖Ring.inverse (1 + T)‖
        = ‖(1 : Pos d →L[ℝ] Pos d) - Ring.inverse (1 + T) * T‖ := congrArg (fun z => ‖z‖) hw
      _ ≤ ‖(1 : Pos d →L[ℝ] Pos d)‖ + ‖Ring.inverse (1 + T) * T‖ := norm_sub_le _ _
      _ ≤ 1 + ‖Ring.inverse (1 + T)‖ * ‖T‖ := add_le_add h1 (norm_mul_le _ _)
      _ ≤ 1 + ‖Ring.inverse (1 + T)‖ * (1 / 2) := by
          linarith [mul_le_mul_of_nonneg_left hT (norm_nonneg (Ring.inverse (1 + T)))]
  linarith

/-- L2: the `j`-th derivative of `η ↦ c • fderiv g η` is `c` times the `(j+1)`-st derivative of `g`. -/
theorem norm_iteratedFDeriv_smul_fderiv {d : ℕ} {g : Pos d → Pos d} (c : ℝ) {j : ℕ}
    (hg : ContDiff ℝ (j + 1) g) (ξ : Pos d) :
    ‖iteratedFDeriv ℝ j (fun η => c • fderiv ℝ g η) ξ‖ = |c| * ‖iteratedFDeriv ℝ (j + 1) g ξ‖ := by
  have hf : ContDiffAt ℝ j (fderiv ℝ g) ξ := (hg.fderiv_right le_rfl).contDiffAt
  have hc : (fun η => c • fderiv ℝ g η) = c • fderiv ℝ g := rfl
  rw [hc, iteratedFDeriv_const_smul_apply hf, norm_smul, norm_iteratedFDeriv_fderiv, Real.norm_eq_abs]

/-- L3: a jointly `C^3` family on `Set.Icc 0 τ × Set.univ` has `C^3` slices `ξ ↦ Z u ξ` for `u ∈ Set.Icc 0 τ`. -/
theorem contDiff_slice {d : ℕ} {τ : ℝ} {Z : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Set.Icc 0 τ ×ˢ Set.univ))
    {u : ℝ} (hu : u ∈ Set.Icc 0 τ) : ContDiff ℝ 3 (Z u) := by
  have hf : ContDiff ℝ 3 (fun ξ : Pos d => ((u, ξ) : ℝ × Pos d)) :=
    contDiff_const.prodMk contDiff_id
  have hm : Set.MapsTo (fun ξ : Pos d => ((u, ξ) : ℝ × Pos d)) Set.univ (Set.Icc 0 τ ×ˢ Set.univ) :=
    fun ξ _ => ⟨hu, Set.mem_univ _⟩
  exact contDiffOn_univ.mp (hZ.comp hf.contDiffOn hm)

/-- L4: `CkB 2 K` for `ξ ↦ c • fderiv g ξ`, from pointwise bounds on `g`'s derivatives of order 1, 2, 3 (scaled by `|c|`). -/
theorem ckB2_smul_fderiv {d : ℕ} {g : Pos d → Pos d} (hg : ContDiff ℝ 3 g) (c K : ℝ)
    (h0 : ∀ ξ : Pos d, ‖c • fderiv ℝ g ξ‖ ≤ K)
    (h1 : ∀ ξ : Pos d, |c| * ‖iteratedFDeriv ℝ 2 g ξ‖ ≤ K)
    (h2 : ∀ ξ : Pos d, |c| * ‖iteratedFDeriv ℝ 3 g ξ‖ ≤ K) :
    CkB 2 K (fun ξ => c • fderiv ℝ g ξ) := by
  refine ⟨(hg.fderiv_right (m := 2) (by norm_num)).const_smul c, ?_⟩
  intro j hj ξ
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact h0 ξ
  · have hg2 : ContDiff ℝ (1 + 1) g := hg.of_le (by norm_num)
    rw [norm_iteratedFDeriv_smul_fderiv c hg2 ξ]
    exact h1 ξ
  · have hg3 : ContDiff ℝ (2 + 1) g := hg
    rw [norm_iteratedFDeriv_smul_fderiv c hg3 ξ]
    exact h2 ξ

end KineticRiesz.Impl.LaneN.Packet

end
