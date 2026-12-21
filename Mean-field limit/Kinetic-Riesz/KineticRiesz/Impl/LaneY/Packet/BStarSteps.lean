module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneY.Packet.BStarKernel
public import KineticRiesz.Impl.LaneY.Packet.BStarNorms

/-! # lem:packet S-C3 (`b_star_absorption`), part 4: the three Green-kernel steps (source l.7409-7419)
Author: Lane Y (Claude Sonnet 5.5), 2026-12-16. Integration owner: H. Reviewer: Q.
Each step takes the corresponding S-C2 identity (`k = 1, 2, 3`) as a hypothesis at a fixed `ξ` and the pointwise field bound
`‖D^j E_v(Z_v ξ)‖ ≤ M (1-v)^(-δ)`, and returns the estimate `‖D^k Z_u‖ ≤ |λ| (τ-u) ∫_0^τ a(v) (1-v)^(-δ) w(v) dv` for every continuous `w`
dominating `M R_k`, where `R_1 = ‖DZ‖`, `R_2 = ‖D²Z‖ + ‖DZ‖²`, `R_3 = ‖D³Z‖ + 3‖D²Z‖‖DZ‖ + ‖DZ‖³` (the terms of the identities).
The steps are consumed by `absorption_scheme` through `b_star_inequalities`.  The S-C2 identities themselves are NOT assumed in any
theorem of the final chain: `b_star_inequalities` instantiates them from the staged `boundary_deriv_identities_conformal`. -/

set_option autoImplicit false

public section

open Set MeasureTheory intervalIntegral

namespace KineticRiesz.Impl.LaneY.Packet

open KineticRiesz.Impl.LaneN.Packet (greenKernel)

theorem comb2 {φ M a b p q : ℝ} (ha : a ≤ M * φ) (hb : b ≤ M * φ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    a * p + b * q ≤ φ * (M * (p + q)) := by
  nlinarith [mul_le_mul_of_nonneg_right ha hp, mul_le_mul_of_nonneg_right hb hq]

theorem comb3 {φ M a b c p q r : ℝ} (ha : a ≤ M * φ) (hb : b ≤ M * φ) (hc : c ≤ M * φ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    a * p + 3 * (b * q) + c * r ≤ φ * (M * (p + 3 * q + r)) := by
  nlinarith [mul_le_mul_of_nonneg_right ha hp, mul_le_mul_of_nonneg_right hb hq,
    mul_le_mul_of_nonneg_right hc hr]

/-- The field-size bound forces `M ≥ 0`. -/
theorem M_nonneg_of_bound {d : ℕ} {τ δ M : ℝ} (hτ : 0 < τ) {E : ℝ → Pos d → Pos d}
    (hEb : ∀ v ∈ Icc (0 : ℝ) τ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x : Pos d,
      ‖iteratedFDeriv ℝ j (E v) x‖ ≤ M * (1 - v) ^ (-δ)) : 0 ≤ M := by
  have h := hEb 0 ⟨le_rfl, hτ.le⟩ 1 le_rfl (by norm_num) 0
  simp only [sub_zero, Real.one_rpow, mul_one] at h
  exact (norm_nonneg _).trans h

/-- `D^k Z_τ = 0` for `k = 1, 2, 3` since `Z_τ ≡ y` (source l.7407-7408). -/
theorem deriv_zero_at_tau {d : ℕ} {τ : ℝ} {y : Pos d} {Z : ℝ → Pos d → Pos d}
    (hτy : ∀ ξ : Pos d, Z τ ξ = y) (ξ : Pos d) :
    fderiv ℝ (Z τ) ξ = 0 ∧ iteratedFDeriv ℝ 2 (Z τ) ξ = 0 ∧ iteratedFDeriv ℝ 3 (Z τ) ξ = 0 := by
  have hZτ : Z τ = fun _ => y := funext hτy
  refine ⟨?_, ?_, ?_⟩
  · rw [hZτ]; exact fderiv_const_apply y
  · simp [hZτ, iteratedFDeriv_const_of_ne]
  · simp [hZτ, iteratedFDeriv_const_of_ne]

/-- Step `k = 1` (source l.7409-7416). -/
theorem step1 {d : ℕ} {τ s δ lam M : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {Z E : ℝ → Pos d → Pos d} (ξ : Pos d)
    (hF1 : ∀ v ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ))
    (hI : ∀ u ∈ Icc (0 : ℝ) τ, fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d) =
      -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (1 - v) ^ (s - 2)) •
        (fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ)) :
    ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) → (∀ v ∈ Icc (0 : ℝ) τ, M * ‖fderiv ℝ (Z v) ξ‖ ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ,
        ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ |lam| * ((τ - u) *
          ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)) := by
  intro w hw hMw u hu
  have hΦ : ∀ v ∈ Icc (0 : ℝ) τ, ‖(fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ)‖ ≤
      1 * ((1 - v) ^ (-δ) * w v) := by
    intro v hv
    calc ‖(fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ)‖
        ≤ ‖fderiv ℝ (E v) (Z v ξ)‖ * ‖fderiv ℝ (Z v) ξ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M * (1 - v) ^ (-δ)) * ‖fderiv ℝ (Z v) ξ‖ := mul_le_mul_of_nonneg_right (hF1 v hv) (norm_nonneg _)
      _ = (1 - v) ^ (-δ) * (M * ‖fderiv ℝ (Z v) ξ‖) := by ring
      _ ≤ (1 - v) ^ (-δ) * w v := mul_le_mul_of_nonneg_left (hMw v hv) (Real.rpow_nonneg (by linarith [hv.2]) _)
      _ = 1 * ((1 - v) ^ (-δ) * w v) := by ring
  have hk := kernel_norm_le (s := s) (δ := δ) hτ hτ1
    (Φ := fun v => (fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ)) (P := 1) hw hΦ hu
  rw [hI u hu, norm_smul, norm_neg, Real.norm_eq_abs]
  calc _ ≤ |lam| * (1 * ((τ - u) * ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = _ := by ring

/-- Step `k = 2` (source l.7417-7419). -/
theorem step2 {d : ℕ} {τ s δ lam M : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hM0 : 0 ≤ M)
    {Z E : ℝ → Pos d → Pos d} (ξ : Pos d)
    (hF1 : ∀ v ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ))
    (hF2 : ∀ v ∈ Icc (0 : ℝ) τ, ‖iteratedFDeriv ℝ 2 (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ))
    (hI : ∀ u ∈ Icc (0 : ℝ) τ, ∀ h1 h2 : Pos d, iteratedFDeriv ℝ 2 (Z u) ξ ![h1, h2] =
      -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (1 - v) ^ (s - 2)) •
        (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2]) +
          iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2])) :
    ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) →
      (∀ v ∈ Icc (0 : ℝ) τ, M * (‖iteratedFDeriv ℝ 2 (Z v) ξ‖ + ‖fderiv ℝ (Z v) ξ‖ ^ 2) ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ, ‖iteratedFDeriv ℝ 2 (Z u) ξ‖ ≤ |lam| * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)) := by
  intro w hw hMw u hu
  have hφ : ∀ v ∈ Icc (0 : ℝ) τ, 0 ≤ (1 - v) ^ (-δ) := fun v hv =>
    Real.rpow_nonneg (by linarith [hv.2]) _
  have hw0 : ∀ v ∈ Icc (0 : ℝ) τ, 0 ≤ w v := fun v hv =>
    (mul_nonneg hM0 (add_nonneg (norm_nonneg _) (sq_nonneg _))).trans (hMw v hv)
  have hI0 : 0 ≤ ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v) :=
    intervalIntegral.integral_nonneg hτ.le fun v hv =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hv.2]) _) (mul_nonneg (hφ v hv) (hw0 v hv))
  have hK0 : 0 ≤ |lam| * ((τ - u) *
      ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith [hu.2]) hI0)
  refine norm_ml2_le_of_apply _ hK0 fun h1 h2 => ?_
  have hΦ : ∀ v ∈ Icc (0 : ℝ) τ,
      ‖fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2]) +
        iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2]‖ ≤
      (‖h1‖ * ‖h2‖) * ((1 - v) ^ (-δ) * w v) := by
    intro v hv
    refine (phi2_norm_le _ _ _ _ h1 h2).trans ?_
    have hc := comb2 (φ := (1 - v) ^ (-δ)) (M := M) (hF1 v hv) (hF2 v hv)
      (norm_nonneg (iteratedFDeriv ℝ 2 (Z v) ξ)) (sq_nonneg ‖fderiv ℝ (Z v) ξ‖)
    calc _ ≤ ((1 - v) ^ (-δ) * (M * (‖iteratedFDeriv ℝ 2 (Z v) ξ‖ + ‖fderiv ℝ (Z v) ξ‖ ^ 2))) *
          (‖h1‖ * ‖h2‖) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ ((1 - v) ^ (-δ) * w v) * (‖h1‖ * ‖h2‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMw v hv) (hφ v hv)) (by positivity)
      _ = _ := by ring
  have hk := kernel_norm_le (s := s) (δ := δ) hτ hτ1
    (Φ := fun v => fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2]) +
      iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2])
    (P := ‖h1‖ * ‖h2‖) hw hΦ hu
  rw [hI u hu h1 h2, norm_smul, norm_neg, Real.norm_eq_abs]
  calc _ ≤ |lam| * ((‖h1‖ * ‖h2‖) * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = _ := by ring

/-- Step `k = 3` (source l.7417-7419). -/
theorem step3 {d : ℕ} {τ s δ lam M : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hM0 : 0 ≤ M)
    {Z E : ℝ → Pos d → Pos d} (ξ : Pos d)
    (hF1 : ∀ v ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ))
    (hF2 : ∀ v ∈ Icc (0 : ℝ) τ, ‖iteratedFDeriv ℝ 2 (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ))
    (hF3 : ∀ v ∈ Icc (0 : ℝ) τ, ‖iteratedFDeriv ℝ 3 (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ))
    (hI : ∀ u ∈ Icc (0 : ℝ) τ, ∀ h1 h2 h3 : Pos d, iteratedFDeriv ℝ 3 (Z u) ξ ![h1, h2, h3] =
      -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (1 - v) ^ (s - 2)) •
        (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 3 (Z v) ξ ![h1, h2, h3]) +
          iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2], fderiv ℝ (Z v) ξ h3] +
          iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h3], fderiv ℝ (Z v) ξ h2] +
          iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h2, h3], fderiv ℝ (Z v) ξ h1] +
          iteratedFDeriv ℝ 3 (E v) (Z v ξ)
            ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2, fderiv ℝ (Z v) ξ h3])) :
    ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) →
      (∀ v ∈ Icc (0 : ℝ) τ, M * (‖iteratedFDeriv ℝ 3 (Z v) ξ‖ +
        3 * (‖iteratedFDeriv ℝ 2 (Z v) ξ‖ * ‖fderiv ℝ (Z v) ξ‖) + ‖fderiv ℝ (Z v) ξ‖ ^ 3) ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ, ‖iteratedFDeriv ℝ 3 (Z u) ξ‖ ≤ |lam| * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)) := by
  intro w hw hMw u hu
  have hφ : ∀ v ∈ Icc (0 : ℝ) τ, 0 ≤ (1 - v) ^ (-δ) := fun v hv =>
    Real.rpow_nonneg (by linarith [hv.2]) _
  have hw0 : ∀ v ∈ Icc (0 : ℝ) τ, 0 ≤ w v := fun v hv =>
    (mul_nonneg hM0 (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (pow_nonneg (norm_nonneg _) 3))).trans (hMw v hv)
  have hI0 : 0 ≤ ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v) :=
    intervalIntegral.integral_nonneg hτ.le fun v hv =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hv.2]) _) (mul_nonneg (hφ v hv) (hw0 v hv))
  have hK0 : 0 ≤ |lam| * ((τ - u) *
      ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith [hu.2]) hI0)
  refine norm_ml3_le_of_apply _ hK0 fun h1 h2 h3 => ?_
  have hΦ : ∀ v ∈ Icc (0 : ℝ) τ,
      ‖fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 3 (Z v) ξ ![h1, h2, h3]) +
        iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2], fderiv ℝ (Z v) ξ h3] +
        iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h3], fderiv ℝ (Z v) ξ h2] +
        iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h2, h3], fderiv ℝ (Z v) ξ h1] +
        iteratedFDeriv ℝ 3 (E v) (Z v ξ)
          ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2, fderiv ℝ (Z v) ξ h3]‖ ≤
      (‖h1‖ * (‖h2‖ * ‖h3‖)) * ((1 - v) ^ (-δ) * w v) := by
    intro v hv
    refine (phi3_norm_le _ _ _ _ _ _ h1 h2 h3).trans ?_
    have hc := comb3 (φ := (1 - v) ^ (-δ)) (M := M) (hF1 v hv) (hF2 v hv) (hF3 v hv)
      (norm_nonneg (iteratedFDeriv ℝ 3 (Z v) ξ))
      (mul_nonneg (norm_nonneg (iteratedFDeriv ℝ 2 (Z v) ξ)) (norm_nonneg (fderiv ℝ (Z v) ξ)))
      (pow_nonneg (norm_nonneg (fderiv ℝ (Z v) ξ)) 3)
    calc _ ≤ ((1 - v) ^ (-δ) * (M * (‖iteratedFDeriv ℝ 3 (Z v) ξ‖ +
          3 * (‖iteratedFDeriv ℝ 2 (Z v) ξ‖ * ‖fderiv ℝ (Z v) ξ‖) + ‖fderiv ℝ (Z v) ξ‖ ^ 3))) *
          (‖h1‖ * (‖h2‖ * ‖h3‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ ((1 - v) ^ (-δ) * w v) * (‖h1‖ * (‖h2‖ * ‖h3‖)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMw v hv) (hφ v hv)) (by positivity)
      _ = _ := by ring
  have hk := kernel_norm_le (s := s) (δ := δ) hτ hτ1
    (Φ := fun v => fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 3 (Z v) ξ ![h1, h2, h3]) +
        iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2], fderiv ℝ (Z v) ξ h3] +
        iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h3], fderiv ℝ (Z v) ξ h2] +
        iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h2, h3], fderiv ℝ (Z v) ξ h1] +
        iteratedFDeriv ℝ 3 (E v) (Z v ξ)
          ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2, fderiv ℝ (Z v) ξ h3])
    (P := ‖h1‖ * (‖h2‖ * ‖h3‖)) hw hΦ hu
  rw [hI u hu h1 h2 h3, norm_smul, norm_neg, Real.norm_eq_abs]
  calc _ ≤ |lam| * ((‖h1‖ * (‖h2‖ * ‖h3‖)) * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = _ := by ring

end KineticRiesz.Impl.LaneY.Packet

end
