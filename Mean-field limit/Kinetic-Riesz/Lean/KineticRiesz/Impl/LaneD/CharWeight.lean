module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# lem:local, node L2c (= N4b): weight comparison along characteristics (lane D)

Source: proof of lem:local, l.9632-9633 ("The phase weights at the ends of a characteristic segment are
comparable by bounded acceleration").

For a continuous curve `Z = (X, V)` in phase space on `[u, t]` satisfying the integrated kinetic equations
`Z s - Z r = ∫_r^s (V σ, w σ) dσ` with `‖w σ‖ ≤ a`, and every `r, s ∈ [u, t]` with `δ = |s - r|`:
`1 + ‖Z s‖ ≤ (1 + δ) (1 + a δ) (1 + ‖Z r‖)`.

The hypothesis is stated in the form `Z r = z - ∫_r^t (V, w)` given by L1a's two-time flow
`Z r = Y r (Yi t z)` (see `KinFlowQ`). Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set intervalIntegral

namespace KineticRiesz.Impl.LaneD.CharWeight

variable {d : ℕ}

/-- Weight comparison at the ends of a characteristic segment with acceleration bounded by `a`. -/
theorem one_add_norm_le {Z : ℝ → Phase d} {w : ℝ → Pos d} {u t a : ℝ} {z : Phase d}
    (hZc : Continuous Z) (hwc : Continuous w) (hwa : ∀ σ ∈ Icc u t, ‖w σ‖ ≤ a)
    (hZ : ∀ r ∈ Icc u t, Z r = z - ∫ σ in r..t, ((Z σ).2, w σ)) {r s : ℝ} (hr : r ∈ Icc u t)
    (hs : s ∈ Icc u t) :
    1 + ‖Z s‖ ≤ (1 + |s - r|) * (1 + a * |s - r|) * (1 + ‖Z r‖) := by
  have hG : Continuous (fun σ => ((Z σ).2, w σ)) := (continuous_snd.comp hZc).prodMk hwc
  have hGi : ∀ p q : ℝ, IntervalIntegrable (fun σ => ((Z σ).2, w σ)) volume p q :=
    fun p q => hG.intervalIntegrable p q
  -- increments
  have hinc : ∀ p ∈ Icc u t, ∀ q ∈ Icc u t, Z q - Z p = ∫ σ in p..q, ((Z σ).2, w σ) := by
    intro p hp q hq
    rw [hZ p hp, hZ q hq, ← intervalIntegral.integral_add_adjacent_intervals (hGi p q) (hGi q t)]
    abel
  have hsub : ∀ p ∈ Icc u t, ∀ q ∈ Icc u t, ∀ σ ∈ uIoc p q, σ ∈ Icc u t := by
    intro p hp q hq σ hσ
    have h := uIoc_subset_uIcc hσ
    exact uIcc_subset_Icc hp hq h
  have hσle : ∀ p q σ : ℝ, σ ∈ uIoc p q → |σ - p| ≤ |q - p| := fun p q σ hσ =>
    abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hσ)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hwa u ⟨le_rfl, hr.1.trans hr.2⟩)
  -- velocity increments
  have hV : ∀ p ∈ Icc u t, ∀ q ∈ Icc u t, ‖(Z q).2 - (Z p).2‖ ≤ a * |q - p| := by
    intro p hp q hq
    have e : (Z q).2 - (Z p).2 = ∫ σ in p..q, w σ := by
      have := congrArg Prod.snd (hinc p hp q hq)
      rw [Prod.snd_sub] at this
      rw [this]
      exact ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm (hGi p q)).symm
    rw [e]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ =>
      hwa σ (hsub p hp q hq σ hσ)
  -- position increments
  have hX : ‖(Z s).1 - (Z r).1‖ ≤ |s - r| * (‖(Z r).2‖ + a * |s - r|) := by
    have e : (Z s).1 - (Z r).1 = ∫ σ in r..s, (Z σ).2 := by
      have := congrArg Prod.fst (hinc r hr s hs)
      rw [Prod.fst_sub] at this
      rw [this]
      exact ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm (hGi r s)).symm
    rw [e, mul_comm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
    have h1 := hV r hr σ (hsub r hr s hs σ hσ)
    have h2 := hσle r s σ hσ
    calc ‖(Z σ).2‖ = ‖(Z r).2 + ((Z σ).2 - (Z r).2)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(Z r).2‖ + ‖(Z σ).2 - (Z r).2‖ := norm_add_le _ _
      _ ≤ ‖(Z r).2‖ + a * |s - r| := by gcongr; exact h1.trans (by gcongr)
  set δ := |s - r|
  set N := ‖Z r‖
  have hδ : 0 ≤ δ := abs_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hxr : ‖(Z r).1‖ ≤ N := norm_fst_le _
  have hvr : ‖(Z r).2‖ ≤ N := norm_snd_le _
  have hx : ‖(Z s).1‖ ≤ N + δ * (N + a * δ) := by
    calc ‖(Z s).1‖ = ‖(Z r).1 + ((Z s).1 - (Z r).1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(Z r).1‖ + ‖(Z s).1 - (Z r).1‖ := norm_add_le _ _
      _ ≤ N + δ * (N + a * δ) := by
          gcongr
          exact hX.trans (by gcongr)
  have hv : ‖(Z s).2‖ ≤ N + a * δ := by
    calc ‖(Z s).2‖ = ‖(Z r).2 + ((Z s).2 - (Z r).2)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(Z r).2‖ + ‖(Z s).2 - (Z r).2‖ := norm_add_le _ _
      _ ≤ N + a * δ := add_le_add hvr (hV r hr s hs)
  have hZs : ‖Z s‖ ≤ max (N + δ * (N + a * δ)) (N + a * δ) :=
    (norm_prod_le_iff.2 ⟨hx.trans (le_max_left _ _), hv.trans (le_max_right _ _)⟩)
  have had : 0 ≤ a * δ := mul_nonneg ha0 hδ
  have h1 : N + δ * (N + a * δ) ≤ (1 + δ) * (1 + a * δ) * (1 + N) - 1 := by
    nlinarith [mul_nonneg had hN, mul_nonneg hδ hN, mul_nonneg (mul_nonneg had hδ) hN]
  have h2 : N + a * δ ≤ (1 + δ) * (1 + a * δ) * (1 + N) - 1 := by
    nlinarith [mul_nonneg had hN, mul_nonneg hδ hN, mul_nonneg (mul_nonneg had hδ) hN,
      mul_nonneg hδ had]
  linarith [hZs.trans (max_le h1 h2)]

end KineticRiesz.Impl.LaneD.CharWeight
