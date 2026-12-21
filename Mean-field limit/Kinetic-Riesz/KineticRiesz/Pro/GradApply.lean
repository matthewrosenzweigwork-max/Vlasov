module
public import KineticRiesz.Pro.GradContext

/-! Apply the two endpoint estimates to the actual velocity shifts,
retaining the two possible test-space choices (lines 2650–2738). -/
set_option autoImplicit false
@[expose] public section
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


open KineticRiesz.Pro.GradMean

variable {E₁ E₂ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

theorem applied_of_data (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ δ R C Cw : ℝ} {Cim : ℝ≥0∞}
    (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) (hCw : 0 < Cw) (hC : 0 ≤ C)
    (hV : ShiftInputs K χ f w Zf e r₀ δ R Cw Cim)
    (Θ : Mat d →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    (hp : ∀ L Ck : ℝ, 0 ≤ L → 0 ≤ Ck → PairInputs Θ Cim C C Cw L Ck C) :
    Applied Θ K χ f w Zf e r₀ δ R C := by
  obtain ⟨-, ⟨L,hL⟩, -⟩ := flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Ck,hCk,hk⟩ := oriented_facts hd hs hK2 hKb hχ hαs
  obtain ⟨_,_,hAn⟩ := Afield_norm_le hd hs hK2 hKb hχ hw hsol hαs hr₀
  obtain ⟨ε,D,hε,hD,hP⟩ := hp L Ck L.coe_nonneg hCk
  obtain ⟨N₀,hN₀⟩ := hV ε hε
  refine ⟨D,hD,N₀,?_⟩
  intro D' hD' N hN κ K₀ H M hκ hR t ht u hu keep src I₂ hsub i j ζ hζ r hrr o ch B β hdata A U
  have hω : Measurable (shearWeight w t) :=
    (hw.2.1.continuous.comp ((continuous_fst.sub
      (continuous_snd.const_smul t)).prodMk continuous_snd)).measurable
  have hωp : ∀ z, 0 < shearWeight w t z := fun z => hw.1 _
  have hX (z z' : Phase d) : ‖(flowAt Zf u t z).1 - (flowAt Zf u t z').1‖ ≤ L * ‖z-z'‖ :=
    (norm_fst_le (flowAt Zf u t z - flowAt Zf u t z')).trans
      ((hL u t).norm_sub_le z z')
  obtain ⟨hkc,-,⟨Mk,-,hkM⟩,hki,-⟩ := hk r hrr o
  obtain ⟨a,ha,haz,h⟩ := hP (shearWeight w t) hω (integrable_shearWeight hw t) hωp
    (fun z => (flowAt Zf u t z).1) (hL u t).continuous.fst hX
    r (rho d e) R hrr.1 _ hkc ⟨Mk,hkM⟩ hki B hdata.hD hdata.hD0
    β hdata.hβ hdata.hi hdata.hb hdata.hlip hdata.h
  refine ⟨a,ha,fun z => (haz z).trans ?_,?_⟩
  · have ht' := hωp z
    have hr' := hrr.1
    gcongr
  intro Z hgood
  have hv := hN₀ N hN κ K₀ H M hκ hR t ht keep src hsub Z hgood
  obtain ⟨hE,-,-,-,hEi,hEn,-⟩ := hv i j ζ hζ
  obtain ⟨hF,hFl,hFr,hFw,hFi,hFn,hFd⟩ := hv j i ζ hζ
  have hac : Continuous (fun z => A z Z) :=
    (Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR)
      δ (KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR) _ I₂ i j ht ch).comp (continuous_const.update i continuous_id)
  have hab : ∃ L : ℝ, ∀ z, ‖A z Z‖ ≤ L :=
    ⟨_,fun z => hAn κ K₀ δ H M N hκ hR t ht I₂ (Function.update Z i z) i j ch⟩
  refine (h _ hac hab _ _ hE hF hFl hFr hFw (hEi u hu) (hFi u hu)).trans ?_
  have hr' := hrr.1
  refine add_le_add (mul_le_mul' (mul_le_mul' ?_ le_rfl) (add_le_add hEn (add_le_add hFn hFd)))
    (mul_le_mul' ?_ le_rfl)
  · apply ENNReal.ofReal_le_ofReal
    gcongr
  · apply ENNReal.ofReal_le_ofReal
    gcongr

#print axioms applied_of_data
end KineticRiesz.Pro.GradPair
