module
public import KineticRiesz.Pro.MainCTailPair
public import KineticRiesz.Pro.MainCL2

/-! The bounded part has a centered, uniformly square integrable score contraction. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.LemPairAux

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {χ : Pos d → ℝ}

theorem mean_force {g : Phase d → ℝ} (h : Continuous g) (hn : ∀ z, 0 ≤ g z)
    (G : Pos d → Pos d) (x : Pos d) :
    ∫ y, G (x - y.1) ∂densMeas g = vlasovForce G g x := by
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul
    h.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold vlasovForce
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [ENNReal.toReal_ofReal (hn z)])

theorem bounded_centered {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) (hgp : IsProbDensity g)
    [IsProbabilityMeasure (densMeas g)] (G : Pos d → Pos d) (hm : Measurable G)
    {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B)
    (hi : Integrable (Function.uncurry (fluct G g)) ((densMeas g).prod (densMeas g))) :
    IsCentered (densMeas g) (densMeas g) (fluct G g) := by
  refine ⟨hi, Eventually.of_forall fun z => ?_, ?_⟩
  · have hiG : Integrable (fun y : Phase d => G (z.1 - y.1)) (densMeas g) :=
      Integrable.of_bound (hm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable B
        (Eventually.of_forall fun y => hB _)
    apply integral_fluct_right z (hiG.sub (integrable_const _))
    rw [integral_sub hiG (integrable_const _), mean_force hg.continuous hgp.1,
      integral_const, probReal_univ, one_smul, sub_self]
  · filter_upwards [hi.prod_left_ae] with y hy
    exact integral_fluct_left hg hgp y hy

theorem bounded_square (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (G : Pos d → Pos d) (hm : Measurable G) {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) T,
      IsCentered (densMeas (f t)) (densMeas (f t)) (fluct G (f t)) ∧
      eLpNorm (Function.uncurry (fluct G (f t))) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L := by
  obtain ⟨Z, hZ, -⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique hd hK2 hs hKb hr hw hsol
  obtain ⟨a₀, C₀, ha₀⟩ := (isLengthAdmissible_iff.mp hf₀).2.2.2
  obtain ⟨C, LL, hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨M, -, hM⟩ := shearWeight_mass_le hw
  let R := (1 + ENNReal.ofReal (C^2) * ENNReal.ofReal M) * ENNReal.ofReal ((B+B)^2)
  have hR : R ≠ ⊤ := by unfold R; finiteness
  refine ⟨(R ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun t ht => ?_⟩
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) hμ
  have hmeas := measurable_fluct hg hm (measurable_force hg.continuous.measurable hm)
  have hA := score_moment hg hgp hw (hG t ht).2.2.2.1 (hM t)
  have hF (x : Pos d) : ‖vlasovForce G (f t) x‖ ≤ B := by
    rw [← mean_force hg.continuous hgp.1]
    simpa using norm_integral_le_of_norm_le_const (μ := densMeas (f t))
      (f := fun y => G (x - y.1)) (C := B) (Eventually.of_forall fun y => hB _)
  have hb : ∫⁻ z, ‖Function.uncurry (fluct G (f t)) z‖ₑ ^ (2 : ℝ)
      ∂((densMeas (f t)).prod (densMeas (f t))) ≤ R := by
    rw [lintegral_prod _ (hmeas.enorm.pow_const (2 : ℝ)).aemeasurable]
    refine le_trans ?_ (mul_le_mul_left hA (ENNReal.ofReal ((B+B)^2)))
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    have he (a : ℝ≥0∞) : a = ∫⁻ _y, a ∂densMeas (f t) := by simp
    refine le_trans ?_ (he _).symm.le
    refine lintegral_mono fun y => ?_
    refine (point_moment (K := G) hgp.1 z y (p := 2) (by norm_num) le_rfl).trans ?_
    apply mul_le_mul_right
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hB _) (hF _))) 2)
  have hnorm : eLpNorm (Function.uncurry (fluct G (f t))) 2
      ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal (R ^ (1 / 2 : ℝ)).toReal := by
    rw [eLpNorm_two_eq hmeas, ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hR).ne]
    exact ENNReal.rpow_le_rpow hb (by norm_num)
  have hLp : MemLp (Function.uncurry (fluct G (f t))) 2
      ((densMeas (f t)).prod (densMeas (f t))) :=
    hnorm.trans_lt ENNReal.ofReal_lt_top
  exact ⟨bounded_centered hg hgp G hm hB (hLp.integrable (by norm_num)), hnorm⟩

theorem far_square (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ)
    {r : ℝ} (hr₀ : 0 < r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) T,
      IsCentered (densMeas (f t)) (densMeas (f t)) (fluct (Kfar K χ r) (f t)) ∧
      eLpNorm (Function.uncurry (fluct (Kfar K χ r) (f t))) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L := by
  obtain ⟨B, -, hB⟩ := Kfar_bdd_lip hd hs hK2 hKb hχ hr₀
  exact bounded_square hd hK2 hs hKb hr hw hf₀ hT hsol _
    (Kfar_contDiff hχ hK2 hr₀).continuous.measurable (B := B) (fun x => (hB x 0).1)

#print axioms far_square
end KineticRiesz.Pro.MainC
