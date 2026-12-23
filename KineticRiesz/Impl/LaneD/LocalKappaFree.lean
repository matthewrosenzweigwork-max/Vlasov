module

public import KineticRiesz.Frozen.Shared.freeFlow
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# lem:local, node L6 (κ → 0), part F: closeness of kinetic characteristics to free motion (lane F)

Source: proof of lem:local, l.9807-9811 (for small coupling, `sup |V_t - v| ≤ C_T |λ|` and
`sup |X_t - x - t v| ≤ C_T T |λ|`). Route PRD-21 (RD-L6).

`kin_free_close`: an integral curve of a kinetic field `(σ v, G u x)` with `|σ| ≤ 1` and `‖G‖ ≤ B`
stays within `B (T + T²)` of the free motion `(x + σ t v, v)` for `|t| ≤ T`. This needs only the
order-0 field bound. `σ = 1` gives the forward characteristics, compared with `freeFlow t`, in 3b.
`σ = -1` gives the backward map, compared with `freeFlow (-t)`, in 3c.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalKappa

open Set MeasureTheory

variable {d : ℕ}

theorem abs_le_of_mem_uIoc {u t : ℝ} (hu : u ∈ uIoc 0 t) : |u| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [uIoc_of_le h] at hu
    rw [abs_of_nonneg hu.1.le, abs_of_nonneg h]; exact hu.2
  · rw [uIoc_of_ge h] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]

/-- An integral curve of the kinetic field `(σ v, G u x)` stays within `B (T + T²)` of the free motion. -/
theorem kin_free_close {G : ℝ → Pos d → Pos d} {B T σ : ℝ} (hσ : |σ| ≤ 1)
    (hGc : Continuous (fun p : ℝ × Pos d => G p.1 p.2)) (hB : ∀ u x, ‖G u x‖ ≤ B)
    {γ : ℝ → Phase d} (hγc : Continuous γ) {z : Phase d}
    (hγ : ∀ t, γ t = z + ∫ u in (0 : ℝ)..t, (σ • (γ u).2, G u (γ u).1))
    {t : ℝ} (ht : |t| ≤ T) :
    ‖γ t - (z.1 + (σ * t) • z.2, z.2)‖ ≤ B * (T + T ^ 2) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hT0 : 0 ≤ T := (abs_nonneg t).trans ht
  have hGγ : Continuous (fun u => G u (γ u).1) :=
    hGc.comp (continuous_id.prodMk (continuous_fst.comp hγc))
  have hcurv : Continuous (fun u => (σ • (γ u).2, G u (γ u).1)) :=
    ((continuous_snd.comp hγc).const_smul σ).prodMk hGγ
  have hint : ∀ s', IntervalIntegrable (fun u => (σ • (γ u).2, G u (γ u).1)) volume 0 s' :=
    fun s' => hcurv.intervalIntegrable 0 s'
  have hv : ∀ u, (γ u).2 = z.2 + ∫ r in (0 : ℝ)..u, G r (γ r).1 := fun u => by
    have h := congrArg (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (hγ u)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint u)] at h
    simpa using h
  have hx : ∀ u, (γ u).1 = z.1 + ∫ r in (0 : ℝ)..u, σ • (γ r).2 := fun u => by
    have h := congrArg (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (hγ u)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint u)] at h
    simpa using h
  have hvb : ∀ u, ‖(γ u).2 - z.2‖ ≤ B * |u| := fun u => by
    rw [hv u, add_sub_cancel_left]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := B)
      (f := fun r => G r (γ r).1) (fun r _ => hB _ _)
    rwa [sub_zero] at h1
  have hxe : (γ t).1 - (z.1 + (σ * t) • z.2) = ∫ r in (0 : ℝ)..t, σ • ((γ r).2 - z.2) := by
    have hi1 : IntervalIntegrable (fun r => σ • (γ r).2) volume 0 t :=
      ((continuous_snd.comp hγc).const_smul σ).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun _ : ℝ => σ • z.2) volume 0 t := intervalIntegrable_const
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, hx t, sub_zero,
      smul_smul, mul_comm t σ]
    abel
  have hxb : ‖(γ t).1 - (z.1 + (σ * t) • z.2)‖ ≤ B * T ^ 2 := by
    rw [hxe]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := B * T)
      (f := fun r => σ • ((γ r).2 - z.2)) (fun r hr => by
        rw [norm_smul, Real.norm_eq_abs]
        have h2 : |r| ≤ T := (abs_le_of_mem_uIoc hr).trans ht
        calc |σ| * ‖(γ r).2 - z.2‖ ≤ 1 * (B * |r|) :=
              mul_le_mul hσ (hvb r) (norm_nonneg _) zero_le_one
          _ ≤ B * T := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 hB0)
    rw [sub_zero] at h1
    calc _ ≤ B * T * |t| := h1
      _ ≤ B * T * T := mul_le_mul_of_nonneg_left ht (mul_nonneg hB0 hT0)
      _ = B * T ^ 2 := by ring
  have hvb' : ‖(γ t).2 - z.2‖ ≤ B * T := (hvb t).trans (mul_le_mul_of_nonneg_left ht hB0)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · show ‖(γ t).1 - (z.1 + (σ * t) • z.2)‖ ≤ _
    nlinarith [mul_nonneg hB0 hT0]
  · show ‖(γ t).2 - z.2‖ ≤ _
    nlinarith [mul_nonneg hB0 (sq_nonneg T)]

end KineticRiesz.Impl.LaneD.LocalKappa
