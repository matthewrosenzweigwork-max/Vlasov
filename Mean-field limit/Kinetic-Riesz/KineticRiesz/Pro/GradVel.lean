module
public import KineticRiesz.Pro.GradVelImage

/-! Uniform velocity-slice bounds for both labels. The threshold is
chosen before the two times, the good configuration, the index set,
the ordered pair and the interpolation parameter. -/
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

theorem vShift_bounds (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ δ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) (hδ0 : 0 < δ) :
    ∃ R Cw : ℝ, 0 < R ∧ 0 < Cw ∧ ∃ Cim : ℝ≥0∞, Cim ≠ ∞ ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ κ K₀ H M : ℝ, 0 < κ →
    ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
    ∀ keep src : Finset (Fin N), src ⊆ keep → ∀ Z, GoodEvent 1 e r₀ δ H M Zf t keep Z →
    ∀ i j : Fin N, ∀ ζ ∈ Icc (0 : ℝ) 1,
      let V := vShift K χ r₀ M δ H (alpha d e) f Zf src Z i j ζ t
      let U := fun z : Phase d => Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z i z) i j t
      Continuous (Function.uncurry V) ∧ (∀ x, LipschitzWith ε (V x)) ∧ (∀ x v, ‖V x v‖ ≤ R) ∧
      (∀ z, shearWeight w t (slicePhi V z) ≤ Cw * shearWeight w t z) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ g : Pos d → ℝ≥0∞, Measurable g →
        ∫⁻ z, ENNReal.ofReal (shearWeight w t z) * g ((flowAt Zf u t (slicePhi V z)).1) ≤
          Cim * ∫⁻ y, g y) ∧
      (∫⁻ z : Phase d, ‖V z.1 z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ≤
        (∫⁻ z, ‖U z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ∧
      (∫⁻ z : Phase d, ‖fderiv ℝ (V z.1) z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ≤
        (∫⁻ z : Phase d, ‖fderiv ℝ (fun v => U (z.1,v)) z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) := by
  obtain ⟨R,hR,hlip⟩ := KineticRiesz.Impl.LaneAG.g8_ushift_slice_lip hd hs hK2 hKb hr hχ hw
    hf₀ hsol hZ hαs hr₀
  obtain ⟨Cw,hCw,Cim,hCim,ε₀,h₀,himage⟩ := vel_image hd hs hK2 hKb hr hw hsol hZ R
  refine ⟨R,Cw,hR,hCw,Cim,hCim,?_⟩
  intro ε hε
  have hlim : Tendsto (fun N : ℕ => R * (N : ℝ) ^ (-(δ / 4))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < δ / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul R
    rw [mul_zero] at h
    exact h
  have hp : (0:ℝ) < (↑(min ε₀ ε) : ℝ) := by exact_mod_cast lt_min h₀ hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hp))
  refine ⟨N₀,?_⟩
  intro N hN κ K₀ H M hκ hreg t ht keep src hsub Z hgood i j ζ hζ V U
  obtain ⟨hN2,hM,hH,_⟩ := regime_basic hκ hreg
  have hN' : 2 ≤ N := by exact_mod_cast hN2
  have hG := goodEvent_mono hN' hH.le hM ht.1
    ((Finset.filter_subset (fun k => k ≠ i ∧ k ≠ j) src).trans hsub) hgood
  have hG' : GoodEvent 2 e r₀ δ H M Zf t (src.filter (fun k => k ≠ i ∧ k ≠ j)) Z :=
    ⟨fun z => (hG.1 z).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)),
      fun z => (hG.2 z).trans (by norm_num)⟩
  obtain ⟨hb,hl⟩ := hlip κ K₀ δ H M N hκ hreg t ht src Z i j hG'
  have hc : Continuous (Function.uncurry V) := by
    have hU : Continuous U := (Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ
      hr₀ hM δ hH (alpha d e) src i j ht).comp (continuous_const.update i continuous_id)
    exact hU.const_smul (-ζ)
  have hbound : ∀ x v, ‖V x v‖ ≤ R :=
    fun x v => (vel_smul_contract hζ (U (x,v))).trans (hb (x,v))
  have hl' (x : Pos d) : LipschitzWith (min ε₀ ε) (V x) := by
    apply LipschitzWith.of_dist_le_mul
    intro v v'
    rw [dist_eq_norm,dist_eq_norm]
    change ‖-ζ • U (x,v) - -ζ • U (x,v')‖ ≤ _
    rw [← smul_sub]
    refine (vel_smul_contract hζ _).trans ((hl x v' v).trans ?_)
    exact mul_le_mul_of_nonneg_right (hN₀ N hN) (norm_nonneg _)
  obtain ⟨hweight,himg⟩ := himage t ht V hc
    (fun x => (hl' x).weaken (min_le_left _ _)) hbound
  exact ⟨hc,fun x => (hl' x).weaken (min_le_right _ _),hbound,hweight,himg,
    vel_smul_energy hζ U (shearWeight w t)⟩

#print axioms vShift_bounds
end KineticRiesz.Pro.GradPair
