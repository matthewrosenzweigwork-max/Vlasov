module
public import KineticRiesz.Pro.MainCDeleteRaw

/-! Equation (C), manuscript lines 2880–2902. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem fine_C_error (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hαs : 1+s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ r ∈ Ioc (0 : ℝ) (1/2),
    ∀ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0:ℝ) T,
    ∫⁻ Z, ‖ustat (fluct (Kr K χ r) (f t)) Z - fineC K χ ψ r b f (aAt a₀ Zf) t Z‖ₑ
      ∂prodLaw (f t) N ≤ ENNReal.ofReal
        (C * (Real.sqrt N * r^rho d e + Acal d e N r * b^(3/2:ℝ))) := by
  obtain ⟨B,hB,hKr⟩ := dyad_field_abs hd hs hK2 hKb hχ hw hsol hαs
  obtain ⟨A,hA⟩ := scoretail hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨C,L,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨M,hM,hm⟩ := shearWeight_mass_le hw
  let D := Real.sqrt (1+C^2*M)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨max (D*B) (|A| * B),by positivity,?_⟩
  intro N hN r hR b hb t ht
  have hprob := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have h0 := hsol.nonneg t ht
  have hgp := isProbDensity_of_continuous hg.continuous h0 hprob
  have hr0 := hR.1
  have hb0 := hb.1
  let J := vlasovForce (Kr K χ r) (f t)
  have hk := (Kr_continuous hχ hK2.continuousOn hr0).measurable
  have hj : Measurable J := measurable_force hg.continuous.measurable hk
  have hJ (x) : ‖J x‖ ≤ B*r^rho d e := by
    have heq : J x = ∫ y, Kr K χ r (x-y.1) ∂densMeas (f t) := by
      rw [densMeas, integral_withDensity_eq_integral_toReal_smul
        hg.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [ENNReal.toReal_ofReal (h0 z)])
    rw [heq,← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans (hKr t ht r hR x)
  have hs2 : (1:ℝ≥0∞) + ENNReal.ofReal (C^2) * ENNReal.ofReal M = ENNReal.ofReal (D^2) := by
    rw [show D^2 = 1 + C^2*M by exact Real.sq_sqrt (by positivity),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (sq_nonneg _)]
  have hrow := row_error hw hf₀ hsol ht hD
    ((score_moment hg hgp hw (hG t ht).2.2.2.1 (hm t)).trans_eq hs2) hj hJ N
  let v := velScore (f t) - regScore ψ b (aAt a₀ Zf t) (f t)
  have hvel := deletedVelocity_meas hg
  have ha : Continuous (fun z => ψ (aAt a₀ Zf t z / b)) :=
    hψ.1.continuousOn.comp_continuous ((hG t ht).1.continuous.div_const _)
      (fun z => div_nonneg (ha₀.2.1 _).1 hb0.le)
  have hv : Measurable v := hvel.sub (ha.measurable.smul hvel)
  have htail : ∫⁻ x, ‖v x‖ₑ ∂densMeas (f t) ≤ ENNReal.ofReal (|A| * b^(3/2:ℝ)) := by
    have h := hA b hb t ht 1 (by simp)
    rw [Nat.cast_one,show (5/2:ℝ)-1 = 3/2 by norm_num] at h
    simp only [pow_one, ofReal_norm] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))

  have hraw := raw_mean_bound hN hk hv _ (hKr t ht r hR) htail
  have hrows : Measurable (fun Z : Config d N => ‖∑ i, scoreRow (f t) J (Z i)‖ₑ) := by
    have hsc : Measurable (scoreRow (f t) J) := hvel.inner (hj.comp measurable_fst)
    exact (Finset.measurable_fun_sum _ (fun i _ => hsc.comp (measurable_pi_apply i))).enorm
  refine le_trans ?_ (le_trans (add_le_add hraw hrow) ?_)
  · rw [← lintegral_add_right _ hrows]
    refine lintegral_mono fun Z => ?_
    rw [endpoint_sub hN hg h0]
    exact enorm_sub_le
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold Acal
    rw [mul_add,add_comm]
    refine add_le_add ?_ ?_
    · exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms fine_C_error

end KineticRiesz.Pro.MainC
