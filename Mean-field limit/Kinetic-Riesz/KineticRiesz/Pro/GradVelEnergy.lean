module

public import KineticRiesz.Pro.GradPairSplit
public import KineticRiesz.Impl.LaneAG.G8UshiftSliceLip
public import KineticRiesz.Impl.LaneC.PropGradientTreeCalm
public import KineticRiesz.Impl.LaneM.Grad.QAsmImage

/-! The multiplier of the two velocity shifts is −ζ. It is a contraction
including at zero, where the transformed velocity derivative vanishes. -/
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.GradPair
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
open scoped ENNReal NNReal InnerProductSpace
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem vel_smul_contract {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (v : F) : ‖-ζ • v‖ ≤ ‖v‖ := by
  rw [norm_smul, norm_neg, Real.norm_of_nonneg hζ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hζ.2

theorem vel_smul_energy {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (U : Phase d → Pos d)
    (ω : Phase d → ℝ) :
    let V := fun x v => -ζ • U (x,v)
    (∫⁻ z : Phase d, ‖V z.1 z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)) ≤
      (∫⁻ z, ‖U z‖ₑ ^ 2 * ENNReal.ofReal (ω z)) ∧
    (∫⁻ z : Phase d, ‖fderiv ℝ (V z.1) z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)) ≤
      (∫⁻ z : Phase d, ‖fderiv ℝ (fun v => U (z.1,v)) z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)) := by
  intro V
  have hD (x v : Pos d) : fderiv ℝ (V x) v =
      -ζ • fderiv ℝ (fun v => U (x,v)) v := by
    by_cases h : ζ = 0
    · ext z; simp [V,h]
    let _ : Invertible (-ζ) := invertibleOfNonzero (neg_ne_zero.mpr h)
    exact fderiv_const_smul_of_invertible (f := fun v => U (x,v)) (-ζ)
  constructor
  · exact lintegral_mono fun z => mul_le_mul' (pow_le_pow_left₀ (by positivity)
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (vel_smul_contract hζ (U z))) _) le_rfl
  · refine lintegral_mono fun z => ?_
    rw [hD]
    exact mul_le_mul' (pow_le_pow_left₀ (by positivity) (by
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal
        (vel_smul_contract hζ (fderiv ℝ (fun v => U (z.1,v)) z.2))) _) le_rfl

#print axioms vel_smul_energy
end KineticRiesz.Pro.GradPair
