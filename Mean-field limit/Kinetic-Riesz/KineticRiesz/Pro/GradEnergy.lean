module
public import KineticRiesz.Impl.LaneC.PropGradientInterQEnd2
public import KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov

/-! G8. Measurability in the exterior labels. Take the parameter in
measurable_fderiv_with_param to be (configuration, target position). -/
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


theorem q_partial {N : ℕ} {U : Phase d → Config d N → Pos d}
    (hU : Continuous (fun p : Config d N × Phase d => U p.2 p.1)) :
    Measurable (fun p : Config d N × Phase d =>
      fderiv ℝ (fun v => U (p.2.1,v) p.1) p.2.2) := by
  have hc : Continuous (Function.uncurry fun (p : Config d N × Pos d) (v : Pos d) =>
      U (p.2,v) p.1) := hU.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hD : Measurable (fun p : Config d N × Phase d =>
      fderiv ℝ (fun v => U (p.2.1,v) p.1) p.2.2) :=
    (measurable_fderiv_with_param ℝ hc).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  exact hD

include hw in
theorem q_energy {N : ℕ} {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {V : Config d N × Phase d → F} (t : ℝ) (hV : Measurable V) :
    Measurable fun Z => ∫⁻ z, ‖V (Z,z)‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z) := by
  have hW : Measurable (fun p : Config d N × Phase d => ENNReal.ofReal (shearWeight w t p.2)) :=
    ((measurable_shearWeight hw t).comp measurable_snd)
  exact ((hV.enorm.pow_const 2).mul hW).lintegral_prod_right'

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
theorem q_energies {N : ℕ} (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ)
    (S : Finset (Fin N)) (i j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (ch : Bool) :
    let A := fun (z : Phase d) (Z : Config d N) =>
      Afield K χ r₀ M δ H α f Zf S (Function.update Z i z) i j t ch
    let U := fun (z : Phase d) (Z : Config d N) =>
      Ushift K χ r₀ M δ H α f Zf S (Function.update Z i z) i j t
    (Measurable fun Z => ∫⁻ z, ‖A z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ∧
    (Measurable fun Z => ∫⁻ z, ‖U z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ∧
    (Measurable fun Z => ∫⁻ z, ‖fderiv ℝ (fun v => U (z.1,v) Z) z.2‖ₑ ^ 2 *
      ENNReal.ofReal (shearWeight w t z)) := by
  intro A U
  have hA : Continuous (fun p : Config d N × Phase d => A p.2 p.1) :=
    (Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α S i j ht ch).comp
      (continuous_fst.update i continuous_snd)
  have hU : Continuous (fun p : Config d N × Phase d => U p.2 p.1) :=
    (Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α S i j ht).comp
      (continuous_fst.update i continuous_snd)
  exact ⟨q_energy (V := fun p => A p.2 p.1) hw t hA.measurable, q_energy (V := fun p => U p.2 p.1) hw t hU.measurable,
    q_energy (V := fun p => fderiv ℝ (fun v => U (p.2.1,v) p.1) p.2.2) hw t (q_partial (U := U) hU)⟩

#print axioms q_energies
end KineticRiesz.Impl.LaneC.PropGradientAux

