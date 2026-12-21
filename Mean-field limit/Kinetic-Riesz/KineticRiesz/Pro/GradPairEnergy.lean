module
public import KineticRiesz.Impl.LaneM.Grad.QAsmDefect
public import KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff
public import KineticRiesz.Pro.GradMeanCoefficient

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

def energy {E : Type} [NormedAddCommGroup E] (ω : Phase d → ℝ) (U : Phase d → E) : ℝ≥0∞ :=
  ∫⁻ z, ‖U z‖ₑ ^ 2 * ENNReal.ofReal (ω z)

def dualEnergy {E : Type} [NormedAddCommGroup E] (ω : Phase d → ℝ) (U : Phase d → E) : ℝ≥0∞ :=
  ∫⁻ z, ‖U z‖ₑ ^ 2 / ENNReal.ofReal (ω z)

theorem dualEnergy_le {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {f : Phase d → E} {A : Phase d → G} {ω : Phase d → ℝ}
    (hw : ∀ z, 0 < ω z) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᵐ z, ‖f z‖ ≤ C * ω z * ‖A z‖) :
    dualEnergy ω f ≤ ENNReal.ofReal (C^2) * energy ω A := by
  unfold dualEnergy energy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hb] with z hz
  have h := ENNReal.ofReal_le_ofReal hz
  rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hc (hw _).le), ENNReal.ofReal_mul hc,
    ofReal_norm] at h
  have hz0 : ENNReal.ofReal (ω z) ≠ 0 := (ENNReal.ofReal_pos.mpr (hw z)).ne'
  refine (ENNReal.div_le_iff hz0 ENNReal.ofReal_ne_top).mpr ?_
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_pow hc]
  ring

def defect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : Phase d → E)
    (l : Pos d → Pos d → Pos d) (z : Phase d) :=
  β z - sliceJac l z • β (slicePhi l z)

def vDer (l : Pos d → Pos d → Pos d) (z : Phase d) := fderiv ℝ (l z.1) z.2

def errorConst (d : ℕ) (Cp Cw : ℝ) := Cp^2 * (2 * (1 + jacConst (Pos d) * Cw)^2)


theorem energy_sum {ω : Phase d → ℝ} (hm : Measurable ω)
    {l : Pos d → Pos d → Pos d} (hl : Continuous (Function.uncurry l)) :
    energy ω (fun z => ‖l z.1 z.2‖ + ‖vDer l z‖) ≤
      2 * (energy ω (Function.uncurry l) + energy ω (vDer l)) := by
  have h : Measurable (fun z => ‖Function.uncurry l z‖ₑ ^ 2 * ENNReal.ofReal (ω z)) :=
    (hl.measurable.enorm.pow_const _).mul hm.ennreal_ofReal
  unfold energy
  rw [← lintegral_add_left h]
  rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono
  intro z
  dsimp only [Function.uncurry]
  have hn : ‖‖l z.1 z.2‖ + ‖vDer l z‖‖ₑ ≤ ‖l z.1 z.2‖ₑ + ‖vDer l z‖ₑ := by
    simpa using enorm_add_le (‖l z.1 z.2‖) (‖vDer l z‖)
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_left ((pow_le_pow_left' hn 2).trans (KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff.add_sq_le _ _)) _

theorem defect_le {ω : Phase d → ℝ} (hw : ∀ z, 0 < ω z) (hm : Measurable ω)
    {β : Phase d → E₂} (hβ : Continuous β)
    {Cp Cw R : ℝ} (hp : 0 ≤ Cp) (hc : 0 ≤ Cw)
    (hb : ∀ z, ‖β z‖ ≤ Cp * ω z)
    (hlip : ∀ z z', ‖z-z'‖ ≤ R → ‖β z - β z'‖ ≤ Cp * ω z * ‖z-z'‖)
    {l : Pos d → Pos d → Pos d} (hl : Continuous (Function.uncurry l))
    {ε : ℝ≥0} (hε : ε < 1) (hle : ∀ x, LipschitzWith ε (l x)) (hr : ∀ x v, ‖l x v‖ ≤ R)
    (hw' : ∀ z, ω (slicePhi l z) ≤ Cw * ω z) :
    dualEnergy ω (defect β l) ≤ ENNReal.ofReal (errorConst d Cp Cw) *
      (energy ω (Function.uncurry l) + energy ω (vDer l)) := by
  let _ := borel E₂
  have : BorelSpace E₂ := ⟨rfl⟩
  have hδ : Measurable (defect β l) :=
    hβ.measurable.sub ((measurable_sliceJac hl).smul
      (hβ.measurable.comp (measurable_slicePhi hl)))
  have hd : Measurable (vDer l) := measurable_fderiv_with_param ℝ hl
  let B := jacConst (Pos d) * Cw
  have hB : 0 ≤ B := mul_nonneg (jacConst_nonneg (E := Pos d)) hc
  let U := fun z : Phase d => ‖l z.1 z.2‖ + ‖vDer l z‖
  have hU : Measurable U := hl.measurable.norm.add hd.norm
  have h : ∀ᵐ z, ‖defect β l z‖ ≤ Cp * (1+B) * ω z * ‖U z‖ := by
    rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hδ.norm
      ((measurable_const.mul hm).mul hU.norm))).mpr
    apply ae_of_all
    intro x
    filter_upwards [defect_bound_ae β ω Cp Cw R hp hb hlip l ε hε hle hr hw' x] with v hv
    refine hv.trans ?_
    change Cp * ω (x,v) * (‖l x v‖ + B * ‖vDer l (x,v)‖) ≤ Cp * (1+B) * ω (x,v) * ‖U (x,v)‖
    have hU0 : 0 ≤ U (x,v) := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hU0]
    unfold U
    have hw0 := hw (x,v)
    linarith [show 0 ≤ Cp*B*ω (x,v)*‖l x v‖ by positivity,
      show 0 ≤ Cp*ω (x,v)*‖vDer l (x,v)‖ by positivity]
  refine (dualEnergy_le hw (C := Cp*(1+B)) (by positivity) h).trans ?_
  refine (mul_le_mul_right (energy_sum hm hl) (ENNReal.ofReal ((Cp*(1+B))^2))).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [show errorConst d Cp Cw = (Cp*(1+B))^2*2 by unfold errorConst B; ring,
    ENNReal.ofReal_mul (sq_nonneg _)]
  norm_num

#print axioms dualEnergy_le
#print axioms defect_le
end KineticRiesz.Pro.GradPair
