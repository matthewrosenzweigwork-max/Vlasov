import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqAbsorbGlue
import TerminalFieldCoulomb.Cube.CubeAbsorbedData

/-!
# Abstract assembly of the absorbed cube `L^q` data (5c item i7, abstract part; the corresponding source passage)

`cube_absorbed_algebra`: pure real algebra turning the `lq_rhs_le` right side, with
`ℓᵢ ≤ CJ κ M₁ + 2 b M`, `q b² ≤ ν` and `σ` the scalar-source norm, into the cost list of
`CubeAbsorbedData`.

`cube_absorbed_of_split`: the cube analogue of `lqAbsorbedData_of_split_weight`, with the third
source `S₃` carrying its own two-term bound `‖S₃‖_q ≤ k s₃ M_k + N s₄ M_{k+1}` (retained
compensator plus one-outside diffusion).  Conclusion: the `lq_rhs_le` right side, multiplied by `q`,
is at most `q M_k^{q-1}` times the six-term cost list of `CubeAbsorbedData` with the single
constant `C = C_d + 4 + C_J²` (`C_d` bounding `(c_β + c_p/2)/k`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open MeasureTheory TerminalFieldCoulomb.Hierarchy
open scoped ENNReal RealInnerProductSpace

set_option maxHeartbeats 1600000 in
/-- The pure algebra behind `cube_absorbed_of_split`. -/
theorem cube_absorbed_algebra {k : ℕ} {q ν κ M M1 CJ b cβ cp Cd R σ : ℝ} {ℓ : Fin k → ℝ}
    (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hM : 0 < M) (hqb : q * b ^ 2 ≤ ν) (hcd : cβ + cp / 2 ≤ Cd * k) (hCd : 0 ≤ Cd)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ : ∀ i, ℓ i ≤ CJ * κ * M1 + 2 * b * M)
    (hR : R ≤ (cβ + cp / 2) * M ^ q +
      ((q - 1) / (2 * ν) + 1 / 2) * M ^ (q - 2) * ∑ i, ℓ i ^ 2 + M ^ (q - 1) * σ) :
    R ≤ M ^ (q - 1) * ((Cd + 4 + CJ ^ 2) * k * M +
      (Cd + 4 + CJ ^ 2) * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M + σ) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hMq : M ^ q = M ^ (q - 1) * M := by
    rw [Real.rpow_sub_one hM.ne']; field_simp
  have hMq2 : M ^ (q - 2) = M ^ (q - 1) / M := by
    rw [show q - 2 = q - 1 - 1 by ring, Real.rpow_sub_one hM.ne' (q - 1)]
  have hP : 0 < M ^ (q - 1) := Real.rpow_pos_of_pos hM _
  have hc1 : (q - 1) / (2 * ν) + 1 / 2 ≤ q / (2 * ν) := by
    have : 1 / 2 ≤ 1 / (2 * ν) + 0 := by
      rw [add_zero, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    calc (q - 1) / (2 * ν) + 1 / 2 ≤ (q - 1) / (2 * ν) + 1 / (2 * ν) := by linarith
      _ = q / (2 * ν) := by field_simp; ring
  have hc10 : 0 ≤ (q - 1) / (2 * ν) + 1 / 2 := by
    have : 0 ≤ (q - 1) / (2 * ν) := div_nonneg (by linarith) (by positivity)
    linarith
  have hsum : ∑ i, ℓ i ^ 2 ≤ k * (2 * (CJ ^ 2 * κ ^ 2 * M1 ^ 2) + 8 * b ^ 2 * M ^ 2) := by
    calc ∑ i, ℓ i ^ 2 ≤ ∑ _i : Fin k, (CJ * κ * M1 + 2 * b * M) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hℓ0 i) (hℓ i) 2
      _ = k * (CJ * κ * M1 + 2 * b * M) ^ 2 := by simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hk0
          nlinarith [sq_nonneg (CJ * κ * M1 - 2 * b * M)]
  have hA : (cβ + cp / 2) * M ^ q ≤ Cd * k * (M ^ (q - 1) * M) := by
    rw [hMq]; exact mul_le_mul_of_nonneg_right hcd (by positivity)
  have hB : ((q - 1) / (2 * ν) + 1 / 2) * M ^ (q - 2) * ∑ i, ℓ i ^ 2 ≤
      (q / (2 * ν)) * (M ^ (q - 1) / M) * (k * (2 * (CJ ^ 2 * κ ^ 2 * M1 ^ 2) + 8 * b ^ 2 * M ^ 2)) := by
    rw [hMq2]
    refine mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by positivity)) hsum
      (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  have hE : (q / (2 * ν)) * (M ^ (q - 1) / M) * (k * (2 * (CJ ^ 2 * κ ^ 2 * M1 ^ 2) + 8 * b ^ 2 * M ^ 2)) =
      M ^ (q - 1) * (CJ ^ 2 * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M + 4 * k * (q * b ^ 2 / ν) * M) := by
    field_simp; ring
  have hF : 4 * k * (q * b ^ 2 / ν) * M ≤ 4 * k * M := by
    have : q * b ^ 2 / ν ≤ 1 := (div_le_one hν).2 hqb
    have h2 : 4 * k * (q * b ^ 2 / ν) ≤ 4 * k * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hG : CJ ^ 2 * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M ≤
      (Cd + 4 + CJ ^ 2) * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M := by
    refine div_le_div_of_nonneg_right ?_ hM.le
    have : 0 ≤ k * (q / ν) * κ ^ 2 * M1 ^ 2 := by positivity
    nlinarith
  have hH : Cd * k * M ≤ (Cd + 4 + CJ ^ 2) * k * M := by
    have : 0 ≤ k * M := by positivity
    nlinarith [sq_nonneg CJ]
  have hB' := hB.trans_eq hE
  have h1 : R ≤ M ^ (q - 1) * (Cd * k * M + (CJ ^ 2 * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M +
      4 * k * (q * b ^ 2 / ν) * M) + σ) := by
    have e : Cd * k * (M ^ (q - 1) * M) = M ^ (q - 1) * (Cd * k * M) := by ring
    rw [e] at hA
    have e2 : M ^ (q - 1) * (Cd * k * M + (CJ ^ 2 * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M +
        4 * k * (q * b ^ 2 / ν) * M) + σ) = M ^ (q - 1) * (Cd * k * M) +
        M ^ (q - 1) * (CJ ^ 2 * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M +
        4 * k * (q * b ^ 2 / ν) * M) + M ^ (q - 1) * σ := by ring
    rw [e2]
    linarith [hA, hB', hR]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hP.le)
  have h2 : (Cd + 4 + CJ ^ 2) * k * M ≥ Cd * k * M + 4 * k * M := by
    have : 0 ≤ CJ ^ 2 * (k * M) := by positivity
    have e : (Cd + 4 + CJ ^ 2) * k * M = Cd * k * M + 4 * k * M + CJ ^ 2 * (k * M) := by ring
    linarith
  linarith [hF, hG]

section Split

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

set_option maxHeartbeats 1600000 in
/-- **The cube analogue of `lqAbsorbedData_of_split_weight`** (the corresponding source passage): the third source carries
its own two-term bound. -/
theorem cube_absorbed_of_split {F : α → ℝ} {gF p PJ PC : Fin k → α → V} {β S1 S2 S3 : α → ℝ}
    {N : ℕ} {q ν κ Cd CJ cβ cp b M1 M2 s1 s2 s3 s4 C ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFm : AEStronglyMeasurable F μ) (hq : 2 < q) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hFq : Integrable (fun x => F x ^ q) μ) (hβ : ∀ x, β x ≤ cβ)
    (hcp : ∀ x, ∑ i, ‖p i x‖ ^ 2 ≤ cp)
    (hJ : ∀ i, MemLp (PJ i) (ENNReal.ofReal q) μ) (hCm : ∀ i, AEStronglyMeasurable (PC i) μ)
    (hC : ∀ i, ∀ᵐ x ∂μ, ‖PC i x‖ ≤ 2 * b * F x) (hb : 0 ≤ b)
    (hS1 : MemLp S1 (ENNReal.ofReal q) μ) (hS2 : MemLp S2 (ENNReal.ofReal q) μ)
    (hS3 : MemLp S3 (ENNReal.ofReal q) μ)
    (hI1 : Integrable (fun x => F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) μ)
    (hI2 : Integrable (fun x => F x ^ q * β x) μ)
    (hI3 : ∀ i, Integrable (fun x => (q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) μ)
    (hI4 : Integrable (fun x => F x ^ (q - 1) * (S1 x + S2 x + S3 x)) μ)
    (hcd : cβ + cp / 2 ≤ Cd * k) (hCd : 0 ≤ Cd)
    (hqb : q * b ^ 2 ≤ ν) (hM : 0 < (∫ x, F x ^ q ∂μ) ^ (1 / q)) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hN : 0 ≤ (N : ℝ))
    (hJb : ∀ i, (∫ x, ‖PJ i x‖ ^ q ∂μ) ^ (1 / q) ≤ CJ * κ * M1)
    (hS1b : (∫ x, ‖S1 x‖ ^ q ∂μ) ^ (1 / q) ≤ k * s1 * M1)
    (hS2b : (∫ x, ‖S2 x‖ ^ q ∂μ) ^ (1 / q) ≤ N * s2 * M2)
    (hS3b : (∫ x, ‖S3 x‖ ^ q ∂μ) ^ (1 / q) ≤
      k * s3 * (∫ x, F x ^ q ∂μ) ^ (1 / q) + N * s4 * M1)
    (hCC : Cd + 4 + CJ ^ 2 ≤ C) (hs1 : s1 ≤ C * ε₁) (hs3 : s3 ≤ C * ε₂) (hs2 : s2 ≤ δ₁)
    (hs4 : s4 ≤ δ₂) :
    CubeAbsorbedData k N q ν κ C ε₁ ε₂ δ₁ δ₂
      (q * (-(ν * (q - 1)) * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ +
        ∫ x, F x ^ q * β x ∂μ +
        ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
          F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) ∂μ +
        ∫ x, F x ^ (q - 1) * (S1 x + S2 x + S3 x) ∂μ))
      ((∫ x, F x ^ q ∂μ) ^ (1 / q)) M1 M2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hFn : Integrable (fun x => ‖F x‖ ^ q) μ :=
    hFq.congr (ae_of_all _ fun x => by simp [Real.norm_eq_abs, abs_of_nonneg (hF0 x)])
  have hFL := memLp_of_integrable_rpow hq0 hFm hFn
  have hFeq : (∫ x, ‖F x‖ ^ q ∂μ) = ∫ x, F x ^ q ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by simp [Real.norm_eq_abs, abs_of_nonneg (hF0 x)])
  have hCL : ∀ i, MemLp (PC i) (ENNReal.ofReal q) μ := fun i =>
    (hFL.const_mul (2 * b)).of_le (hCm i) (by
      filter_upwards [hC i] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b),
        abs_of_nonneg (hF0 x)]
      exact hx)
  have hLL : ∀ i, MemLp (fun x => PJ i x + PC i x) (ENNReal.ofReal q) μ := fun i =>
    (hJ i).add (hCL i)
  have hSL : MemLp (fun x => S1 x + S2 x + S3 x) (ENNReal.ofReal q) μ := (hS1.add hS2).add hS3
  have hR := lq_rhs_le (gF := gF) (p := p) (L := fun i x => PJ i x + PC i x)
    (S := fun x => S1 x + S2 x + S3 x) hF0 hFm hq hν hFq hβ hcp
    (fun i => (hLL i).aestronglyMeasurable.norm) (fun i => integrable_norm_rpow_of_memLp hq0 (hLL i))
    hSL.aestronglyMeasurable.norm (by simpa [Real.norm_eq_abs] using integrable_norm_rpow_of_memLp hq0 hSL)
    hI1 hI2 hI3 hI4
  set M := (∫ x, F x ^ q ∂μ) ^ (1 / q) with hMdef
  have hCb : ∀ i, (∫ x, ‖PC i x‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * b * M := fun i => by
    have := lqNorm_le_of_ae_le_mul (c := 2 * b) hq0 (by positivity) (hCm i) hFm hFn
      (by filter_upwards [hC i] with x hx; rwa [Real.norm_of_nonneg (hF0 x)])
    rwa [hFeq] at this
  have hℓ : ∀ i, (∫ x, ‖PJ i x + PC i x‖ ^ q ∂μ) ^ (1 / q) ≤
      CJ * κ * M1 + 2 * b * M := fun i =>
    (lqNorm_add_le hq1 (hJ i).aestronglyMeasurable (hCm i) (integrable_norm_rpow_of_memLp hq0 (hJ i))
      (integrable_norm_rpow_of_memLp hq0 (hCL i))).trans (by linarith [hCb i, hJb i])
  have hσ : (∫ x, |S1 x + S2 x + S3 x| ^ q ∂μ) ^ (1 / q) ≤
      k * s1 * M1 + N * s2 * M2 + (k * s3 * M + N * s4 * M1) := by
    have e : (∫ x, |S1 x + S2 x + S3 x| ^ q ∂μ) = ∫ x, ‖(S1 x + S2 x) + S3 x‖ ^ q ∂μ := by
      simp [Real.norm_eq_abs]
    rw [e]
    have h12 := lqNorm_add_le hq1 hS1.aestronglyMeasurable hS2.aestronglyMeasurable
      (integrable_norm_rpow_of_memLp hq0 hS1) (integrable_norm_rpow_of_memLp hq0 hS2)
    have h123 := lqNorm_add_le hq1 (hS1.add hS2).aestronglyMeasurable hS3.aestronglyMeasurable
      (integrable_norm_rpow_of_memLp hq0 (hS1.add hS2)) (integrable_norm_rpow_of_memLp hq0 hS3)
    exact h123.trans (by simp only [Pi.add_apply] at h12 ⊢; linarith)
  have hPM : 0 ≤ M ^ (q - 1) := Real.rpow_nonneg hM.le _
  have h3 := mul_le_mul_of_nonneg_left hσ hPM
  have hal := cube_absorbed_algebra (k := k) (q := q) (ν := ν) (κ := κ) (M := M) (M1 := M1)
    (CJ := CJ) (b := b) (cβ := cβ) (cp := cp) (Cd := Cd)
    (R := -(ν * (q - 1)) * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ +
        ∫ x, F x ^ q * β x ∂μ +
        ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
          F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) ∂μ +
        ∫ x, F x ^ (q - 1) * (S1 x + S2 x + S3 x) ∂μ)
    (σ := k * s1 * M1 + N * s2 * M2 + (k * s3 * M + N * s4 * M1))
    (ℓ := fun i => (∫ x, ‖PJ i x + PC i x‖ ^ q ∂μ) ^ (1 / q)) (by linarith) hν hν1 hM hqb hcd hCd
    (fun i => lqNorm_nonneg _ _) hℓ (by linarith [hR, h3])
  have hP : 0 < M ^ (q - 1) := Real.rpow_pos_of_pos hM _
  unfold CubeAbsorbedData
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hT : 0 ≤ k * (q / ν) * κ ^ 2 * M1 ^ 2 / M := by positivity
  have hkM : 0 ≤ (k : ℝ) * M := by positivity
  have key : (Cd + 4 + CJ ^ 2) * k * M + (Cd + 4 + CJ ^ 2) * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M +
      (k * s1 * M1 + N * s2 * M2 + (k * s3 * M + N * s4 * M1)) ≤
      C * k * M + C * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M + C * k * ε₁ * M1 + C * k * ε₂ * M +
        N * δ₁ * M2 + N * δ₂ * M1 := by
    have e1 : (Cd + 4 + CJ ^ 2) * k * M = (Cd + 4 + CJ ^ 2) * (k * M) := by ring
    have e2 : C * k * M = C * (k * M) := by ring
    have e3 : (Cd + 4 + CJ ^ 2) * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M =
        (Cd + 4 + CJ ^ 2) * (k * (q / ν) * κ ^ 2 * M1 ^ 2 / M) := by ring
    have e4 : C * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M = C * (k * (q / ν) * κ ^ 2 * M1 ^ 2 / M) := by
      ring
    have a1 : (Cd + 4 + CJ ^ 2) * (k * M) ≤ C * (k * M) := mul_le_mul_of_nonneg_right hCC hkM
    have a2 : (Cd + 4 + CJ ^ 2) * (k * (q / ν) * κ ^ 2 * M1 ^ 2 / M) ≤
        C * (k * (q / ν) * κ ^ 2 * M1 ^ 2 / M) := mul_le_mul_of_nonneg_right hCC hT
    have b1 : k * s1 * M1 ≤ k * (C * ε₁) * M1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hk0) hM1
    have b2 : N * s2 * M2 ≤ N * δ₁ * M2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hN) hM2
    have b3 : k * s3 * M ≤ k * (C * ε₂) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3 hk0) hM.le
    have b4 : N * s4 * M1 ≤ N * δ₂ * M1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs4 hN) hM1
    rw [e1, e2, e3, e4]
    nlinarith [a1, a2, b1, b2, b3, b4]
  calc _ ≤ q * (M ^ (q - 1) * _) := mul_le_mul_of_nonneg_left hal hq0.le
    _ ≤ q * (M ^ (q - 1) * _) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hP.le) hq0.le
    _ = _ := by ring

end Split

end TerminalFieldCoulomb.Cube
