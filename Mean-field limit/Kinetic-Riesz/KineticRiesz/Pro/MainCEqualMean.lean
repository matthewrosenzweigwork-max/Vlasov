module
public import KineticRiesz.Pro.MainCEqualFlux
public import KineticRiesz.Pro.MainCCanonAggregate
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

theorem mean_margin {s xs e a c₀ c₁ c₂ κ p ξ γ : ℝ} (hd : d = 2)
    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) :
    0 < xStar e + a/2 - 0.23*(1+s) := by
  subst d
  have hu := (hp.htwo rfl).1 1
  have hv := (hp.htwo rfl).1 2
  change 0.46 * alpha 2 e - a - (alpha 2 e - 1) < 0 at hu
  change (1-rho 2 e)-0.46*rho 2 e < 0 at hv
  have hw := hp.hα
  norm_num [xStar,alpha,rho] at hu hv hw ⊢
  linarith

theorem mean_power {s e a h₀ : ℝ} (hr : 0 < r) (hh : 0 < h₀) (B C : ℝ) :
    B * (r ^ (0.46:ℝ)) ^ (-((1+s)/2)) * (2 * (C * r ^ xStar e * Real.sqrt (h₀*r^a))) =
    (2 * B * C * Real.sqrt h₀) * r^(xStar e + a/2 - 0.23*(1+s)) := by
  rw [Real.sqrt_mul hh.le,Real.sqrt_eq_rpow (r^a),← Real.rpow_mul hr.le,
    ← Real.rpow_mul hr.le,show xStar e + a/2 - 0.23*(1+s) =
      0.46 * (-((1+s)/2)) + (xStar e + a * (1/2)) by ring,
    Real.rpow_add hr,Real.rpow_add hr]
  ring

theorem score_pair_bound (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {F : Phase d → Phase d → ℝ} (hF : Measurable (Function.uncurry F))
    (hU : Measurable fun q => U (t,q)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : eLpNorm (Function.uncurry F) 2 (μ.prod μ) ≤ ENNReal.ofReal A)
    (hu : eLpNorm (fun z => U (t,z)) 2 (μ.prod μ) ≤ ENNReal.ofReal B) :
    let H := fun z : Phase d × Phase d => F z.1 z.2 * symPair U t z.1 z.2
    Integrable H (μ.prod μ) ∧
    |∫ z, H z ∂μ.prod μ| ≤ A * (2 * B) := by
  intro H
  let G := fun z : Phase d × Phase d => symPair U t z.1 z.2
  let V := fun z => U (t,z)
  have hG : Measurable G := hU.add (hU.comp measurable_swap)
  have hg : eLpNorm G 2 (μ.prod μ) ≤ ENNReal.ofReal (2*B) := by
    change eLpNorm (V + V ∘ Prod.swap) 2 (μ.prod μ) ≤ _
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_comp_measurePreserving hU.aestronglyMeasurable Measure.measurePreserving_swap,
      two_mul,ENNReal.ofReal_add hB hB]
    exact add_le_add hu hu
  have hl : (∫⁻ z, ‖H z‖ₑ ∂μ.prod μ) ≤ ENNReal.ofReal (A * (2*B)) := by
    rw [ENNReal.ofReal_mul hA]
    refine le_trans ?_ (mul_le_mul' hf hg)
    rw [eLpNorm_two_eq hF,eLpNorm_two_eq hG]
    simp only [H,enorm_mul]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) Real.HolderConjugate.two_two
      hF.enorm.aemeasurable hG.enorm.aemeasurable
  exact ⟨⟨(hF.mul hG).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by
      rw [← Real.enorm_eq_ofReal_abs]; exact (enorm_integral_le_lintegral_enorm _).trans hl)⟩

theorem defect_mean {s CK xs e a c₀ c₁ c₂ κ p ξ γ h₀ C : ℝ} {Cp : ℝ → ℝ}
    (hd₂ : d = 2) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) (hh₀ : 0 < h₀) :
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧
    ∀ {N : ℕ} {r b l : ℝ} {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
    let R := r^(0.46:ℝ)
    let h := h₀*r^a
    let U := B K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q
    let μ := fun t => densMeas (f t)
    2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q →
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      Integrable (Function.uncurry (partnerDeriv K χ R U t)) ((μ t).prod (μ t)) ∧
      |pairMean (μ t) (defect K χ R f U t)| ≤ D * r^δ := by
  have hd : 2 ≤ d := by omega
  obtain ⟨J,hJ,hS⟩ := KR_score hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ
  obtain ⟨L,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨CR,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  refine ⟨2 * J * |C| * Real.sqrt h₀,_,by positivity,mean_margin hd₂ hp,?_⟩
  intro N r b l Q R h U μ hN hQ
  let cut := inRange1 N c₀ r
  have hb := hQ.hl.trans_le hQ.hlb
  have hU := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb hN
    hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl cut hQ.path).1
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb l cut
  obtain ⟨M,LG,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hQ.hr1 hQ.hb1 hQ.hl cut
  filter_upwards [pair_ae hsol hU] with t ht'
  have ht := Ioo_subset_Icc_self ht'.1
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) hμ
  have hR := hKR R hQ.hR hQ.hR1
  have hlip := pairB_phase_lip hN hQ.hh ht hL hR hG hQ.path hGL
  have hpos := pairLip_nonneg L (CR * R ^ (-(2+s))).toNNReal LG hQ.hh
  have hi := part_integrable (μ t) hR.continuous hpos hlip (norm_KR_le hd hs hKb hχ hQ.hR hQ.hR1)
  have hUc : Continuous fun z => U (t,z) := hU.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hr0 := hQ.hr
  have hR0 := hQ.hR
  have hb2 : eLpNorm (fun z => U (t,z)) 2 ((μ t).prod (μ t)) ≤
      ENNReal.ofReal (|C| * r^xStar e * Real.sqrt h) :=
    ((le_add_right le_rfl).trans (hQ.B2 t ht)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (by positivity)))
  obtain ⟨hsi,hsb⟩ := score_pair_bound (μ t) (scoreForce_meas hg hR.continuous.measurable)
    hUc.measurable (by positivity) (by positivity) (hS R ⟨hQ.hR,hQ.hR1⟩ t ht) hb2
  obtain ⟨hi',he⟩ := partner_ibp hg hgp hU ht
    (fun p => (pairBA_bound hQ.hh ht (fun u hu => (hGL u hu).1) Q p).1) ht'.2 hi hsi
  refine ⟨hi',?_⟩
  change |pairMean (μ t) (projDiff (μ t) (partnerDeriv K χ R U t))| ≤ _
  rw [(projDiff_mean hi').1,he,abs_neg,← mean_power hr0 hh₀]
  exact hsb

#print axioms defect_mean
end KineticRiesz.Pro.MainC.Equal
