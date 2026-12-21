module
public import KineticRiesz.Pro.GradPairRaw
public import KineticRiesz.Pro.GradPairArith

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

theorem alpha_weight {ω : Phase d → ℝ} (ho : Integrable ω) (hp : ∀ z, 0 < ω z)
    {Ca : ℝ} (ha : 0 ≤ Ca) {B : Phase d → Pos d →L[ℝ] E₁} (hb : StronglyMeasurable B)
    (hB : ∀ z, ‖B z‖ ≤ Ca * ω z) {A : Phase d → Pos d} (hA : Continuous A)
    {M : ℝ} (hM : ∀ z, ‖A z‖ ≤ M) :
    StronglyMeasurable (fun z => B z (A z)) ∧ Integrable (fun z => B z (A z)) ∧
    dualEnergy ω (fun z => B z (A z)) ≤ ENNReal.ofReal (Ca^2) * energy ω A := by
  have hh : StronglyMeasurable (fun z => B z (A z)) :=
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hb.prodMk hA.stronglyMeasurable)
  have hh' (z : Phase d) : ‖B z (A z)‖ ≤ Ca * ω z * ‖A z‖ :=
    ((B z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
  refine ⟨hh,?_,dualEnergy_le hp ha (Eventually.of_forall hh')⟩
  refine ((ho.const_mul Ca).mul_const M).mono' hh.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  exact (hh' z).trans (mul_le_mul_of_nonneg_left (hM z) (mul_nonneg ha (hp z).le))

theorem pair_bound (d : ℕ) (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    {Cim : ℝ≥0∞} (hfin : Cim ≠ ⊤)
    {Ca Cp Cw Cx Ck C : ℝ} (ha : 0 ≤ Ca) (hp : 0 ≤ Cp) (hw : 0 ≤ Cw)
    (hx : 0 ≤ Cx) (hk : 0 ≤ Ck) (hc : 0 ≤ C) :
    ∃ (ε₀ : ℝ≥0) (D : ℝ), 0 < ε₀ ∧ 0 ≤ D ∧ ∀ (ω : Phase d → ℝ), Measurable ω →
      Integrable ω → (∀ z, 0 < ω z) →
      ∀ (X : Phase d → Pos d), Continuous X → (∀ z z', ‖X z - X z'‖ ≤ Cx * ‖z-z'‖) →
      ∀ (r ρ R : ℝ), 0 < r → ∀ k : Pos d → F, Continuous k → (∃ M : ℝ, ∀ y, ‖k y‖ ≤ M) →
      (∫⁻ y, ‖k y‖ₑ) ≤ ENNReal.ofReal (Ck * r ^ (ρ-1)) →
      ∀ (B : Phase d → Pos d →L[ℝ] E₁), StronglyMeasurable B → (∀ z, ‖B z‖ ≤ Ca * ω z) →
      ∀ (β : Phase d → E₂), Continuous β → Integrable β →
      (∀ z, ‖β z‖ ≤ Cp * ω z) →
      (∀ z z', ‖z-z'‖ ≤ R → ‖β z - β z'‖ ≤ Cp * ω z * ‖z-z'‖) →
      Bounds C r ρ (fun y => ∫ z, Θ (k (y-X z)) (β z)) →
      ∃ a : Phase d → Pos d, Measurable a ∧ (∀ z, ‖a z‖ ≤ D * r ^ ρ * ω z) ∧
      ∀ (A : Phase d → Pos d), Continuous A → (∃ M : ℝ, ∀ z, ‖A z‖ ≤ M) →
      ∀ (e l : Pos d → Pos d → Pos d), Continuous (Function.uncurry e) → Continuous (Function.uncurry l) →
      (∀ x, LipschitzWith ε₀ (l x)) → (∀ x v, ‖l x v‖ ≤ R) →
      (∀ z, ω (slicePhi l z) ≤ Cw * ω z) →
      (∀ g : Pos d → ℝ≥0∞, Measurable g →
        ∫⁻ z, ENNReal.ofReal (ω z) * g (X (slicePhi e z)) ≤ Cim * ∫⁻ y, g y) →
      (∀ g : Pos d → ℝ≥0∞, Measurable g →
        ∫⁻ z, ENNReal.ofReal (ω z) * g (X (slicePhi l z)) ≤ Cim * ∫⁻ y, g y) →
      ‖∫ z, ∫ c, Θ (k (X (slicePhi e z) - X (slicePhi l c))) (β c) (B z (A z))‖ₑ ^ 2 ≤
        ENNReal.ofReal ((D * r ^ (ρ-1)) ^ 2) *
          (∫⁻ z, ‖A z‖ₑ ^ 2 * ENNReal.ofReal (ω z)) *
          ((∫⁻ z : Phase d, ‖e z.1 z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)) +
            ((∫⁻ z : Phase d, ‖l z.1 z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)) +
             (∫⁻ z : Phase d, ‖fderiv ℝ (l z.1) z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)))) +
        ENNReal.ofReal (D^2) * ‖∫ z, inner ℝ (a z) (A z)‖ₑ ^ 2 := by
  obtain ⟨ε,hε,hraw⟩ := pair_raw Θ d
  obtain ⟨D,hD,hDc,har⟩ := pair_arith d hfin ha hp hw hx hk hc (bilinNorm_nonneg Θ)
  let ε₀ := min ε (1/2 : ℝ≥0)
  have he₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have he₁ : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ε₀,D,he₀,hD,?_⟩
  intro ω hm hi ho X hX hXl r ρ R hr k hK hM hK₁ B hB hB₀ β hβ hβi hb hlip hu
  obtain ⟨M,hM⟩ := hM
  obtain ⟨a,ham,hab,hae⟩ := coefficient hX hK hM hβ hβi Θ B hB hB₀ hr hc hu
  refine ⟨a,ham,?_,?_⟩
  · intro z
    exact (hab z).trans ((le_of_eq (show C * r ^ ρ * (Ca * ω z) = C * Ca * r ^ ρ * ω z by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDc (Real.rpow_nonneg hr.le _)) (ho _).le))
  intro A hA hAm e l he hl hlen hlr hw' hI hJ
  obtain ⟨M₁,hM₁⟩ := hAm
  obtain ⟨hα,hαi,hαb⟩ := alpha_weight hi ho ha hB hB₀ hA hM₁
  have hd := defect_le ho hm hβ hp hw hb hlip hl he₁ hlen hlr hw'
  have hl' : ∀ x, LipschitzWith ε (l x) :=
    fun x v w => (hlen x v w).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (min_le_left _ _)) le_rfl)
  have h := hraw (fun z => ENNReal.ofReal (ω z)) hm.ennreal_ofReal
    (fun z => (ENNReal.ofReal_pos.mpr (ho z)).ne') (fun _ => ENNReal.ofReal_ne_top)
    X hX k hK M hM _ hα hαi β hβ hβi (C * r ^ (ρ-1)) (by positivity) hu.2
    e l he hl hl' Cx hx hXl Cim _ hK₁ hI hJ
  have hcenter : (∫ z, ∫ c, Θ (k (X z - X c)) (β c) (B z (A z))) =
      ∫ z, inner ℝ (a z) (A z) :=
    integral_congr_ae (Eventually.of_forall fun z => hae z (A z))
  rw [hcenter] at h
  exact h.trans (har _ (Real.rpow_pos_of_pos hr (ρ-1)) _ _ _ _ _ _ hαb hd _)

#print axioms pair_bound
end KineticRiesz.Pro.GradPair
end
