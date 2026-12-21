module
public import KineticRiesz.Impl.LaneM.Grad.QAsmDefect
public import KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff
public import KineticRiesz.Pro.GradPairCS

/-! # Weighted bounds for the two velocity errors in a pair term (lines 2637–2736)
We use the exact defect after changing variables in the velocity slice at
the second endpoint. The argument applies directly to the scalar pairing. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair

open MeasureTheory Set Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov KineticRiesz.Impl.LaneM.Grad.QAsmDefect
open KineticRiesz.Impl.LaneM.Grad.QAsmCS KineticRiesz.Impl.LaneM.Grad.QAsmShiftSq
open KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff KineticRiesz.Impl.LaneM.Grad.QAsmPairId
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Pro.GradMean
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {E₁ E₂ F : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem test_lip (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    {k : Pos d → F} (hk : Continuous k) {M : ℝ} (hM : ∀ y, ‖k y‖ ≤ M)
    {X : Phase d → Pos d} (hX : Continuous X)
    {β : Phase d → E₂} (hβ : Continuous β) (hbi : Integrable β)
    {L Cx : ℝ} (hL : 0 ≤ L) (hcx : 0 ≤ Cx)
    (h : ∀ y y', ‖(∫ c, Θ (k (y-X c)) (β c)) - ∫ c, Θ (k (y'-X c)) (β c)‖ ≤ L * ‖y-y'‖)
    (hx : ∀ z z', ‖X z - X z'‖ ≤ Cx * ‖z-z'‖) (e : Pos d → Pos d → Pos d)
    (z : Phase d) (a : E₁) :
    ‖(∫ c, Θ (k (X (slicePhi e z) - X c)) (β c) a) -
      ∫ c, Θ (k (X z - X c)) (β c) a‖ₑ ≤ ‖a‖ₑ * (ENNReal.ofReal (L * Cx) * ‖e z.1 z.2‖ₑ) := by
  have hj : ∀ y, Integrable (fun c => Θ (k (y - X c)) (β c)) := fun y => by
    refine (hbi.norm.const_mul (bilinNorm Θ * M)).mono' ?_ ?_
    · exact ((Θ.continuous.comp (hk.comp (continuous_const.sub hX))).clm_apply
        hβ).aestronglyMeasurable
    · refine Eventually.of_forall fun c => ((Θ _).le_opNorm _).trans ?_
      exact mul_le_mul_of_nonneg_right ((bilinNorm_apply Θ _).trans
        (mul_le_mul_of_nonneg_left (hM _) (bilinNorm_nonneg Θ))) (norm_nonneg _)
  rw [← ContinuousLinearMap.integral_apply (hj _) a, ← ContinuousLinearMap.integral_apply (hj _) a,
    ← sub_apply, ← ofReal_norm, ← ofReal_norm a, ← ofReal_norm (e _ _),
    ← ENNReal.ofReal_mul (mul_nonneg hL hcx), ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [mul_comm ‖a‖]
  refine mul_le_mul_of_nonneg_right ((h _ _).trans ?_) (norm_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hx _ _).trans ?_) hL
  rw [norm_sub_rev,norm_sub_slicePhi']

theorem enorm_triangle {x y : ℝ} (u : ℝ) :
    ‖x-y‖ₑ ≤ ‖x-u‖ₑ + ‖u-y‖ₑ := by
  simpa only [sub_add_sub_cancel] using enorm_add_le (x-u) (u-y)

local instance rawDualNormedAdd : NormedAddCommGroup (E₁ →L[ℝ] ℝ) := inferInstance
local instance rawDualNormedSpace : NormedSpace ℝ (E₁ →L[ℝ] ℝ) := inferInstance

theorem pair_raw (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ) (d : ℕ) :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ (ω : Phase d → ℝ≥0∞), Measurable ω →
      (∀ z, ω z ≠ 0) → (∀ z, ω z ≠ ⊤) →
      ∀ X : Phase d → Pos d, Continuous X →
      ∀ k : Pos d → F, Continuous k → ∀ M : ℝ, (∀ y, ‖k y‖ ≤ M) →
      ∀ α : Phase d → E₁, StronglyMeasurable α → Integrable α →
      ∀ β : Phase d → E₂, Continuous β → Integrable β →
      ∀ L : ℝ, 0 ≤ L →
      (∀ y y', ‖(∫ c, Θ (k (y-X c)) (β c)) - ∫ c, Θ (k (y'-X c)) (β c)‖ ≤ L * ‖y-y'‖) →
      ∀ (e l : Pos d → Pos d → Pos d), Continuous (Function.uncurry e) → Continuous (Function.uncurry l) →
      (∀ x, LipschitzWith ε₀ (l x)) →
      ∀ Cx : ℝ, 0 ≤ Cx → (∀ z z', ‖X z - X z'‖ ≤ Cx * ‖z-z'‖) →
      ∀ Cim A : ℝ≥0∞, (∫⁻ y, ‖k y‖ₑ) ≤ A →
      (∀ g : Pos d → ℝ≥0∞, Measurable g → ∫⁻ z, ω z * g (X (slicePhi e z)) ≤ Cim * ∫⁻ y, g y) →
      (∀ g : Pos d → ℝ≥0∞, Measurable g → ∫⁻ z, ω z * g (X (slicePhi l z)) ≤ Cim * ∫⁻ y, g y) →
      ‖∫ z, ∫ c, Θ (k (X (slicePhi e z) - X (slicePhi l c))) (β c) (α z)‖ₑ ^ 2 ≤
        4 * (∫⁻ z, ‖α z‖ₑ ^ 2 / ω z) *
          (Cim * (ENNReal.ofReal (bilinNorm Θ) ^ 2 * (Cim * A ^ 2) *
            (∫⁻ c, ‖β c - sliceJac l c • β (slicePhi l c)‖ₑ ^ 2 / ω c)) +
          ENNReal.ofReal (L * Cx)^2 * (∫⁻ z : Phase d, ‖e z.1 z.2‖ₑ ^ 2 * ω z)) +
        2 * ‖∫ z, ∫ c, Θ (k (X z - X c)) (β c) (α z)‖ₑ ^ 2 := by
  let _ := borel E₁
  let _ := borel E₂
  let _ := borel F
  have : BorelSpace E₁ := ⟨rfl⟩
  have : BorelSpace E₂ := ⟨rfl⟩
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨ε,hε,hid⟩ := shift_identity (d := d) (E₁ := E₁) (E₂ := E₂) (F := F)
  refine ⟨ε,hε,?_⟩
  intro ω hw hw0 hwt X hX k hk M hM α ha hai β hb hbi L hL h e l he hl hle Cx hcx hx Cim A hA hi hj
  let D := fun c => β c - sliceJac l c • β (slicePhi l c)
  have hd : Measurable D :=
    hb.measurable.sub ((measurable_sliceJac hl).smul (hb.measurable.comp (measurable_slicePhi hl)))
  have hu : Continuous (fun z => X (slicePhi e z)) :=
    hX.comp (continuous_fst.prodMk (continuous_snd.add he))
  have hv : Continuous (fun c => X (slicePhi l c)) :=
    hX.comp (continuous_fst.prodMk (continuous_snd.add hl))
  obtain ⟨τ,hτ,hτb,hτsq⟩ := shift_defect_tau volume Θ k hk.measurable _ hv.measurable D hd
    ω hw hw0 hwt Cim A hA hj
  have hY := pair_integrable Θ hk hM hu hv ha hai hb hbi
  have hY₀ := pair_integrable Θ hk hM hX hX ha hai hb hbi
  refine (split_cs hw hw0 hwt (f := fun z => ‖α z‖ₑ) ha.measurable.enorm (hτ.comp hu.measurable)
    (j := fun z : Phase d => ‖e z.1 z.2‖ₑ) he.measurable.enorm
    (ENNReal.ofReal (L * Cx)) ENNReal.ofReal_ne_top hY hY₀ ?_).trans ?_
  · intro z
    let y := X (slicePhi e z)
    let u := ∫ c, Θ (k (y - X c)) (β c) (α z)
    have hz : ‖(∫ c, Θ (k (y - X (slicePhi l c))) (β c) (α z)) - u‖ₑ ≤ ‖α z‖ₑ * τ y := by
      unfold u
      rw [hid l ε hl hle le_rfl Θ k M hk.measurable hM X hX.measurable β hb.measurable hbi]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [mul_comm]
      refine le_trans ?_ (mul_le_mul' (hτb y) le_rfl)
      rw [← lintegral_mul_const' _ _ enorm_ne_top]
      exact lintegral_mono fun c => (Θ _ _).le_opENorm _
    rw [mul_add]
    exact (enorm_triangle u).trans (add_le_add hz (test_lip Θ hk hM hX hb hbi hL hcx h hx e z (α z)))
  · refine add_le_add (mul_le_mul' le_rfl (add_le_add ?_ le_rfl)) le_rfl
    have hg := (hi _ (hτ.pow_const 2)).trans (mul_le_mul' le_rfl hτsq)
    rw [show ENNReal.ofReal (bilinNorm Θ) = ‖Θ‖ₑ from ofReal_norm Θ]
    exact hg

#print axioms pair_raw
end KineticRiesz.Pro.GradPair
end
