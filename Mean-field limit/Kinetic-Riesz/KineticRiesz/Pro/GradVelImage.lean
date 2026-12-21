module

public import KineticRiesz.Pro.GradVelEnergy

/-! The velocity displacement keeps the shear weight comparable in both
directions. Apply the slice change of variables first and the flow image
bound second. All constants are uniform in the two times. -/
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

open KineticRiesz.Impl.LaneM.Grad.QAsmImage KineticRiesz.Pro.GradMean

theorem vel_image (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (R : ℝ) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∃ Cim : ℝ≥0∞, Cim ≠ ∞ ∧ ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ V : Pos d → Pos d → Pos d,
      Continuous (Function.uncurry V) → (∀ x, LipschitzWith ε₀ (V x)) → (∀ x v, ‖V x v‖ ≤ R) →
      (∀ z, shearWeight w t (slicePhi V z) ≤ Cw * shearWeight w t z) ∧
      ∀ u ∈ Icc (0 : ℝ) T, ∀ g : Pos d → ℝ≥0∞, Measurable g →
        ∫⁻ z, ENNReal.ofReal (shearWeight w t z) * g ((flowAt Zf u t (slicePhi V z)).1) ≤
          Cim * ∫⁻ y, g y := by
  obtain ⟨C,hC,hcomp⟩ := shear_compare hw T R
  obtain ⟨D,hD,himage⟩ := image_density_flow hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨ε₀,hε,_,hslice⟩ := lintegral_comp_slicePhi_le (d := d)
  refine ⟨C,hC,ENNReal.ofReal C * (2 * D),ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) hD), ε₀,hε,?_⟩
  intro t ht V hc hl hb
  have hsub (z : Phase d) : ‖slicePhi V z - z‖ ≤ R := by
    have h := hb z.1 z.2
    simp only [slicePhi, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self,
      norm_zero, add_sub_cancel_left]
    exact max_le ((norm_nonneg _).trans h) h
  constructor
  · intro z
    rw [← (show z + (slicePhi V z - z) = slicePhi V z by abel)]
    exact hcomp t ht z _ (hsub z)
  intro u hu g hg
  let G := fun z : Phase d => ENNReal.ofReal (shearWeight w t z) * g ((flowAt Zf u t z).1)
  have hm : Measurable G := (measurable_shearWeight hw t).mul
    (hg.comp (flowAt_continuous hd hs hK2 hKb hr hw hsol hZ u t).fst.measurable)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C * G (slicePhi V z) := by
      refine lintegral_mono fun z => ?_
      have hnorm : ‖z - slicePhi V z‖ ≤ R := by rw [norm_sub_rev]; exact hsub z
      have h := hcomp t ht (slicePhi V z) _ hnorm
      rw [show slicePhi V z + (z - slicePhi V z) = z by abel] at h
      unfold G
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl
    _ = ENNReal.ofReal C * ∫⁻ z, G (slicePhi V z) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * (2 * (D * ∫⁻ y, g y)) :=
      mul_le_mul' le_rfl ((hslice V ε₀ hc hl le_rfl G hm).trans
        (mul_le_mul' le_rfl (himage u hu t ht g hg)))
    _ = _ := by simp only [mul_assoc]

#print axioms vel_image
end KineticRiesz.Pro.GradPair
