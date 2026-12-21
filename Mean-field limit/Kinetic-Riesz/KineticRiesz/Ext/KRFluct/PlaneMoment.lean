module
public import KineticRiesz.Ext.KRFluct.PlaneBound
public import KineticRiesz.Ext.KRField.Meas
public import KineticRiesz.Ext.KRTight.Empirical
/-! Uniform coefficient derivative moment. -/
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

theorem planeKick_meas (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (ρ : Phase d → ℝ) (hρ : Measurable ρ) (ξ : PhaseE d) (N : ℕ) :
    Measurable (planeKick (N := N) K ρ ξ) := by
  have hK : Measurable (newtonField (N := N) K) :=
    Impl.LaneE.Criterion.measurable_pairField _ hK2
  have hF := KineticRiesz.Pro.MainC.measurable_force hρ (measurable_kernel hK2)
  unfold planeKick
  have hs : Measurable (fun Z : Config d N => ∑ i, planeDeriv ξ (Z i) (0,discrepancy K ρ Z i)) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (planeDeriv_cont_joint_local (d := d)).measurable.comp
      (f := fun Z : Config d N => (ξ,Z i,(0,discrepancy K ρ Z i))) (measurable_const.prodMk
      ((measurable_pi_apply i).prodMk (measurable_const.prodMk
        ((((measurable_pi_apply i).comp hK).snd).sub (hF.comp (measurable_pi_apply i).fst)))))
  exact hs.const_smul ((Real.sqrt N)⁻¹)

theorem coefficient_norm (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ N, 2 ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ ξ : PhaseE d,
      eLpNorm (coefDeriv K (f t) ξ) (ENNReal.ofReal (7/5)) (prodLaw (f t) N) ≤
        M * ENNReal.ofReal (1+‖ξ‖^2) := by
  obtain ⟨A,hA,hA'⟩ := kick_norm hd hK2 hs hKb hr hw hf hsol hZ
  obtain ⟨B,hB,hB'⟩ := transport_empirical_second hd hK2 hs hKb hr hw hf hsol
  refine ⟨A + A + B, by finiteness, ?_⟩
  intro N hN t ht ξ
  have := isProbabilityMeasure_densMeas_sol hf hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  have hp : 1 ≤ ENNReal.ofReal (7/5) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp2 : ENNReal.ofReal (7/5) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hb : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hc : ‖Complex.imCLM‖ ≤ 1 :=
    Complex.imCLM.opNorm_le_bound zero_le_one fun z => by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  let Y := planeKick (N := N) K (f t) ξ
  let D (Z : Config d N) := ((Real.sqrt N)⁻¹ : ℂ) *
      ∑ i, (planeDeriv ξ (Z i) ((Z i).2,vlasovForce K (f t) (Z i).1) -
        ∫ y, planeDeriv ξ y (y.2,vlasovForce K (f t) y.1) ∂densMeas (f t))
  have he : coefDeriv (N := N) K (f t) ξ = Y + D := funext (split_coefDeriv K (f t) ξ)
  rw [he, add_mul, add_mul]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_
    ((eLpNorm_le_eLpNorm_of_exponent_le hp2).trans (hB' N t ht ξ)))
  have hm : Measurable Y := planeKick_meas hK2 _ (hsol.regular t ht).1.continuous.measurable ξ N
  refine (eLp_complex_bound hp Y hm.aestronglyMeasurable).trans ?_
  have her : (fun z => (Y z).re) = kick K (f t) (Complex.reCLM ∘ plane ξ) :=
    funext (projected_planeKick Complex.reCLM K (f t) ξ)
  have hei : (fun z => (Y z).im) = kick K (f t) (Complex.imCLM ∘ plane ξ) :=
    funext (projected_planeKick Complex.imCLM K (f t) ξ)
  rw [her, hei]
  exact add_le_add (hA' N hN t ht ξ Complex.reCLM hb) (hA' N hN t ht ξ Complex.imCLM hc)
theorem coefDeriv_moment (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ N, 2 ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ ξ : PhaseE d,
      ∫⁻ Z : Config d N, ENNReal.ofReal ((‖coefDeriv K (f t) ξ Z‖ / (1+‖ξ‖^2)) ^ ((7:ℝ)/5))
        ∂prodLaw (f t) N ≤ M := by
  obtain ⟨B,hB,hB'⟩ := coefficient_norm hd hK2 hs hKb hr hw hf hsol hZ
  let p : ℝ := 7/5
  have hp : 0 < p := by norm_num [p]
  refine ⟨B ^ p, by finiteness, ?_⟩
  intro N hN t ht ξ
  have hν : 0 < (1:ℝ)+‖ξ‖^2 := by positivity
  let v := ((1:ℝ)+‖ξ‖^2)⁻¹ • (coefDeriv (N := N) K (f t) ξ)
  have hnorm : eLpNorm v (ENNReal.ofReal p) (prodLaw (f t) N) ≤ B := by
    unfold v
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
    refine (mul_le_mul_right (hB' N hN t ht ξ) _).trans_eq ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hν.ne',
      ENNReal.ofReal_one, mul_one]
  have hmem : MemLp v (ENNReal.ofReal p) (prodLaw (f t) N) := hnorm.trans_lt hB.lt_top
  have h := ENNReal.rpow_le_rpow hnorm hp.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    one_div, ENNReal.rpow_inv_rpow hp.ne'] at h
  refine le_trans (le_of_eq (lintegral_congr fun Z => ?_)) h
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp only [p,v, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν.le),
    div_eq_mul_inv, mul_comm]

#print axioms coefficient_norm
#print axioms coefDeriv_moment
end KineticRiesz.Pro.Fluct
