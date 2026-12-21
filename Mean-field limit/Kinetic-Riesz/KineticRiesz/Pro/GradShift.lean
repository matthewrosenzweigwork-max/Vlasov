module
public import KineticRiesz.Pro.GradB8

/-! The displacement uses the affine multiplier. Its factor H precisely cancels
the normalization in the derivative estimate. See manuscript lines 2669–2678. -/
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ}
variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)


theorem q_shift_scale {e H M : ℝ} (hM0 : 0 < M) (hMH : M ≤ H) (he : 0 < e) :
    H * H ^ (-e) ≤ H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e)) := by
  have hH := hM0.trans_le hMH
  calc H * H ^ (-e) = H ^ (3/2 : ℝ) * H ^ (-(1 - xStar e)) := by
          rw [← Real.rpow_add hH, show (3/2 : ℝ) + -(1 - xStar e) = 1 + -e by unfold xStar; ring,
            Real.rpow_add hH, Real.rpow_one]
       _ ≤ _ := mul_le_mul_of_nonneg_left
         (Real.rpow_le_rpow_of_nonpos hM0 hMH (by unfold xStar; linarith)) (by positivity)

theorem q_fourth_scale {N : ℕ} {μ : Measure (Config d N)} {V : Phase d → Config d N → Pos d}
    {W : Phase d → ℝ} {H C : ℝ} (hH : 0 ≤ H)
    (h : ∫⁻ Y, (∫⁻ z, ‖V z Y‖ₑ ^ 2 * ENNReal.ofReal (W z)) ^ 2 ∂μ ≤
      ENNReal.ofReal (C ^ 4)) :
    ∫⁻ Y, (∫⁻ z, ‖H • V z Y‖ₑ ^ 2 * ENNReal.ofReal (W z)) ^ 2 ∂μ ≤
      ENNReal.ofReal ((H * C) ^ 4) := by
  simp_rw [enorm_smul,Real.enorm_of_nonneg hH, mul_pow, ← ENNReal.ofReal_pow hH,
    mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow,
    ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_mul (pow_nonneg hH 4)]
  exact mul_le_mul_right h _

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
theorem q_shift_fourth (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (S : Finset (Fin N)) (i j : Fin N),
      let U := fun (z : Phase d) (Y : Config d N) =>
        Ushift K χ r₀ M δ H (alpha d e) f Zf S (Function.update Y i z) i j t
      let B := (N : ℝ)^(-(1/2 : ℝ)) * H^(3/2 : ℝ) * M^(-(1 - xStar e))
      (∫⁻ Y, (∫⁻ z, ‖U z Y‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
        ENNReal.ofReal ((C * B) ^ 4)) ∧
      (∫⁻ Y, (∫⁻ z, ‖fderiv ℝ (fun v : Pos d => U (z.1, v) Y) z.2‖ₑ ^ 2 *
          ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
        ENNReal.ofReal ((C * B) ^ 4)) := by
  obtain ⟨C,hC,N₀,hbd⟩ := q_field_fourth hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d
    (K₀ := K₀) hκ hαs he he2 hT δ hδ0 hδ1
  refine ⟨C,hC,N₀,fun N hN H M hR t ht S i j => ?_⟩
  intro U B
  have hH := shiftRegime_H_pos hR
  have hM' := shiftRegime_M_pos hR
  let _ : Invertible H := invertibleOfNonzero hH.ne'
  let A := fun (z : Phase d) (Y : Config d N) =>
    Afield K χ r₀ M δ H (alpha d e) f Zf S (Function.update Y i z) i j t false
  have eq (z : Phase d) (Y : Config d N) : U z Y = H • A z Y := by
    simp only [U, A, Afield, Bool.false_eq_true, ite_false, smul_inv_smul₀ hH.ne']
  obtain ⟨hA,hD⟩ := hbd N hN H M hR t ht S false i j
  constructor
  · simp_rw [eq]
    refine (q_fourth_scale (V := A) hH.le hA).trans (ENNReal.ofReal_le_ofReal ?_)
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = C * ((N : ℝ)^(-(1/2 : ℝ)) * (H * H^(-e))) := by ring
      _ ≤ C * ((N : ℝ)^(-(1/2 : ℝ)) * (H^(3/2 : ℝ) * M^(-(1 - xStar e)))) := by
        gcongr C * (_ * ?_)
        exact q_shift_scale hM' hR.2.2.2.2.2.2.1 he
      _ = C * B := by unfold B; ring
  · have hdv (z : Phase d) (Y : Config d N) : fderiv ℝ (fun v => U (z.1, v) Y) z.2 =
        H • fderiv ℝ (fun v => A (z.1, v) Y) z.2 := by
      simp_rw [eq]
      exact fderiv_const_smul_of_invertible (f := fun v => A (z.1,v) Y) H
    simp_rw [hdv]
    exact hD

#print axioms q_shift_fourth
end KineticRiesz.Impl.LaneC.PropGradientAux
