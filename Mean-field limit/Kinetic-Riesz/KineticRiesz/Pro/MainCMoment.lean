module
public import KineticRiesz.Pro.MainCCenter

/-! Uniform moments of the uncorrected pair kernel. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneB.Vacuum
variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem score_weight {a b W C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (h : a ≤ C * Real.sqrt W * Real.sqrt b) :
    (a / b)^2 * b ≤ C^2 * W := by
  rcases hb.eq_or_lt with he|hb'
  · rw [← he]; simp; positivity
  rw [div_pow, show a^2 / b^2 * b = a^2 / b by field_simp, div_le_iff₀ hb']
  simpa only [mul_pow, Real.sq_sqrt hW, Real.sq_sqrt hb] using pow_le_pow_left₀ ha h 2

theorem score_moment {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) (hgp : IsProbDensity g)
    {u C M : ℝ} (hw : IsAdmissibleWeight w)
    (hC : ∀ z, ‖fderiv ℝ g z‖ ≤ C * Real.sqrt (shearWeight w u z) * Real.sqrt (g z))
    (hM : ∫⁻ z, ENNReal.ofReal (shearWeight w u z) ≤ ENNReal.ofReal M)
    [IsProbabilityMeasure (densMeas g)] :
    ∫⁻ z, (1 + ENNReal.ofReal ((‖fderiv ℝ g z‖ / g z)^2)) ∂densMeas g ≤
      1 + ENNReal.ofReal (C^2) * ENNReal.ofReal M := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
  refine add_le_add le_rfl ?_
  have hm := hg.continuous.measurable.ennreal_ofReal
  rw [densMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans ?_ (mul_le_mul_right hM (ENNReal.ofReal (C^2)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (score_weight (norm_nonneg _) (hgp.1 z) (hw.1 _).le (hC z))

theorem point_moment {g : Phase d → ℝ} (hn : ∀ z, 0 ≤ g z) (z y : Phase d) {p : ℝ}
    (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    ‖fluct K g z y‖ₑ ^ p ≤
      (1 + ENNReal.ofReal ((‖fderiv ℝ g z‖ / g z)^2)) *
         ‖K (z.1-y.1) - vlasovForce K g z.1‖ₑ ^ p := by
  set D := K (z.1-y.1) - vlasovForce K g z.1
  have hp0 : 0 ≤ p := by linarith
  have hz := hn z
  have ht : ‖fluct K g z y‖ ≤ (‖fderiv ℝ g z‖ / g z) * ‖D‖ := by
    rw [fluct, norm_div, Real.norm_of_nonneg hz, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hz
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
      (fderiv ℝ g z).le_opNorm ((0 : Pos d), D)
  rw [← ofReal_norm]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ht) hp0).trans ?_
  have hq := div_nonneg (norm_nonneg (fderiv ℝ g z)) hz
  rw [ENNReal.ofReal_mul hq, ofReal_norm, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  refine mul_le_mul_left ?_ _
  rw [ENNReal.ofReal_rpow_of_nonneg hq hp0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add
    zero_le_one (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total (‖fderiv ℝ g z‖ / g z) 1 with h|h
  · exact (Real.rpow_le_one hq h hp0).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le h hp2).trans (le_add_of_nonneg_left zero_le_one)

theorem fluct_moment (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpd : (1 + s) * p < d) :
    ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Measurable (Function.uncurry (fluct K (f t))) ∧
      ∫⁻ z, ‖Function.uncurry (fluct K (f t)) z‖ₑ ^ p ∂((densMeas (f t)).prod (densMeas (f t))) ≤ R := by
  obtain ⟨Z, hZ, -⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique hd hK2 hs hKb hr hw hsol
  obtain ⟨B,hB,hL⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp hpd
  obtain ⟨a₀, C₀, ha₀⟩ := (isLengthAdmissible_iff.mp hf₀).2.2.2
  obtain ⟨C, LL, hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨M, -, hM⟩ := shearWeight_mass_le hw
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith
  obtain ⟨L, -, hLip, -⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  refine ⟨(1 + ENNReal.ofReal (C^2) * ENNReal.ofReal M) * ENNReal.ofReal B, by finiteness,
    fun t ht => ?_⟩
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) hμ
  have hkm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hm := measurable_fluct hg hkm (hLip t ht).continuous.measurable
  refine ⟨hm, ?_⟩
  rw [lintegral_prod _ (hm.enorm.pow_const p).aemeasurable]
  have hA := score_moment hg hgp hw (hG t ht).2.2.2.1 (hM t)
  refine le_trans ?_ (mul_le_mul_left hA (ENNReal.ofReal B))
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  refine le_trans (lintegral_mono fun y => point_moment (K := K) (hsol.nonneg t ht) z y hp hp2) ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul_right (hL t ht z.1) _

#print axioms fluct_moment
end KineticRiesz.Pro.MainC
