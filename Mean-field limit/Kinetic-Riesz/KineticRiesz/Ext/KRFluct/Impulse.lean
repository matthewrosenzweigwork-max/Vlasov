module
public import KineticRiesz.Ext.KRFluct.Param

/-! Impulse transfer to the actual particle law. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion (isProbabilityMeasure_densMeas_sol measurable_kernel)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
theorem impulse_product (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {t : Icc (0:ℝ) T}
    {g : Phase d → ℝ} {G : Icc (0:ℝ) t → Phase d → ℝ}
    (hG : BackwardSolves K T (fun t => f t) Zf t g G) :
    Tendsto (fun N => ∫⁻ a in Icc (0:ℝ) T, ∫⁻ Z, ENNReal.ofReal (absResidual K f t G N (a,Z))
        ∂(prodLaw (f a) N)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hG.2.1
  obtain ⟨B,hB,hbound⟩ := centeredForce_control hd hK2 hs hKb hr hw hf hsol hZ
  let r : ℝ := 2 / ((7:ℝ)/5) - 3/2
  have hr0 : r < 0 := by norm_num [r]
  have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < -r)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdec : Tendsto (fun N : ℕ => ENNReal.ofReal (32 * (N:ℝ)^r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (ht.const_mul 32))
  let L := B * ENNReal.ofReal C
  have hL : L ≠ ⊤ := by unfold L; finiteness
  have hvol : volume (Icc (0:ℝ) T) ≠ ⊤ := by simp
  have hlim : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (32 * (N:ℝ)^r) * L * volume (Icc (0:ℝ) T)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const hdec (Or.inr hL)) (Or.inr hvol)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
  have := isProbabilityMeasure_densMeas_sol hf hsol ha
  have hc : (clampT T a : ℝ) = a := congrArg Subtype.val (projIcc_of_mem T.2 ha)
  let b := centeredForce K (f a) (G (clampSub t a))
  have hgb := hG.1 (clampSub t a)
  obtain ⟨-, hcent, hnorm⟩ := hbound a ha _ C hgb (fun x => (hC _ x).2)
  have hm : Measurable (Function.uncurry b) :=
    removeFirst_meas (rowForce_meas (measurable_kernel hK2)
      (hsol.regular a ha).1.continuous.measurable hgb)
  have hR : Measurable (residual (N := N) b) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        hm.comp (show Measurable (fun z : Config d N => (z i,z j)) by fun_prop))
  simp only [absResidual, hc, ← Real.norm_eq_abs, ofReal_norm]
  change (∫⁻ Z, ‖residual (N := N) b Z‖ₑ ∂Measure.pi fun _ => densMeas (f a)) ≤ _
  rw [← eLpNorm_one_eq_lintegral_enorm hR.aestronglyMeasurable]
  have hp : (1:ℝ≥0∞) ≤ ENNReal.ofReal (7/5) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_
  exact (residual_eLpNorm N hN hcent (p := 7/5) (by norm_num) (by norm_num)).trans
    (mul_le_mul_right hnorm _)
theorem impulse_transfer (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {t : Icc (0:ℝ) T}
    {g : Phase d → ℝ} {G : Icc (0:ℝ) t → Phase d → ℝ}
    (hG : BackwardSolves K T (fun t => f t) Zf t g G) (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun N => Q N {Z | ε ≤ ∫⁻ a in Icc (0:ℝ) T,
      (if h : a ∈ Icc (0:ℝ) T then ENNReal.ofReal
        (absResidual K f t G N (a, particlePath (newtonField K) T Z ⟨a,h⟩)) else 0)})
      atTop (𝓝 0) :=
  integral_transfer hd hK2 hs hKb hr hw hf hT0 hT hQ hsol (absResidual K f t G)
    (meas_absResidual hsol hG (measurable_kernel hK2)) (fun _ _ => abs_nonneg _)
    (impulse_product hd hK2 hs hKb hr hw hf hsol hZ hG) ε hε

#print axioms impulse_transfer
end KineticRiesz.Pro.Fluct
