module
public import KineticRiesz.Pro.MainCScoreResidual
public import KineticRiesz.Pro.MainCScoreMeas


set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem fluct_centered_bdd {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hgp : IsProbDensity g) [IsProbabilityMeasure (densMeas g)]
    (hk : Measurable K) {B : ℝ} (hB : ∀ y, ‖K y‖ ≤ B)
    (hI : eLpNorm (Function.uncurry (fluct K g)) 2
      ((densMeas g).prod (densMeas g)) < ⊤) :
    IsCentered (densMeas g) (densMeas g) (fluct K g) := by
  have h2 : MemLp (Function.uncurry (fluct K g)) 2 ((densMeas g).prod (densMeas g)) :=
    hI
  have hi := h2.integrable (by norm_num)
  refine ⟨hi,Eventually.of_forall fun z => ?_,?_⟩
  · have hK : Integrable (fun y : Phase d => K (z.1-y.1)) (densMeas g) :=
      Integrable.of_bound (hk.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable B
        (Eventually.of_forall fun _ => hB _)
    have he : vlasovForce K g z.1 = ∫ y, K (z.1-y.1) ∂densMeas g := by
      rw [densMeas, integral_withDensity_eq_integral_toReal_smul
        hg.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      unfold vlasovForce
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp only [ENNReal.toReal_ofReal (hgp.1 y)])
    apply integral_fluct_right z (hK.sub (integrable_const _))
    rw [integral_sub hK (integrable_const _), he, integral_const, probReal_univ, one_smul, sub_self]
  · filter_upwards [hi.prod_left_ae] with y hy
    exact integral_fluct_left hg hgp y hy

theorem scoreA_scale (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) (hβ : 0 ≤ beta e) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T,
      IsCentered (densMeas (f t)) (densMeas (f t)) (scoreA K χ ψ e r f (aAt a₀ Z) T t) ∧
      eLpNorm (Function.uncurry (scoreA K χ ψ e r f (aAt a₀ Z) T t)) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal (C * r^(xStar e / 2)) := by
  obtain ⟨A,hA,hK⟩ := kr_avg_sq hd hK2 hs hKb hw hsol hχ hpow.hα
  obtain ⟨_,_,hB⟩ := kr_bounds hd hs hK2 hKb hχ
  obtain ⟨D,hD⟩ := scoretail hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨_,_,hsc⟩ := score_scale hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow
  refine ⟨2 * (2 * Real.sqrt ((max D 0) * A)) + 1, by positivity, ?_⟩
  intro r hR t ht
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) hμ
  have hkm := (Kr_continuous hχ hK2.continuousOn hR.1).measurable
  have hk := fluct_centered_bdd hg hgp hkm (hB r hR.1 hR.2).1
    ((hsc r hR t ht).trans_lt ENNReal.ofReal_lt_top)
  let b := r ^ beta e
  have hb : b ∈ Ioc (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hR.1 _,
    Real.rpow_le_one hR.1.le (hR.2.trans (by norm_num)) hβ⟩
  obtain ⟨B,L,hW⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hR.1 hb.1 hR.2 hb.2 (show (0:ℝ) < 1 from one_pos) false
  let U := fun x => velScore (f t) x - regScore ψ b (aAt a₀ Z t) (f t) x
  have hπ : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  have hmU : Measurable U := by
    have hc := regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb.1
    have h : Continuous (regScore ψ b (aAt a₀ Z t) (f (projIcc 0 (T:ℝ) T.2 t))) :=
      hc.comp (continuous_const.prodMk continuous_id)
    rw [hπ] at h
    exact (score_meas hg).sub h.measurable
  have hmD : Measurable (Function.uncurry (scoreR (Kr K χ r) (f t) U)) :=
    ((hkm.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))).sub
      ((measurable_force hg.continuous.measurable hkm).comp
         (measurable_fst.comp measurable_fst))).inner (hmU.comp measurable_fst)
  have hsU : ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂densMeas (f t) ≤
      ENNReal.ofReal (max D 0 * r^(beta e * (1/2))) := by
    refine le_trans (hD b hb t ht 2 (by simp)) ?_
    rw [show (5/2:ℝ) - ((2:ℕ):ℝ) = 1/2 by norm_num,Real.rpow_mul hR.1.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hb.1.le _))
  have hU := scoreR_norm_le hg (hsol.nonneg t ht) hkm (hB r hR.1 hR.2).1 hmU hA
    (le_max_right D 0) hR.1 (hK r hR t ht) hsU
  have hres := centered_residual hk (W := pairG K χ ψ r b 1 false (f t) (aAt a₀ Z t))
    (hW t ht).2.continuous.stronglyMeasurable (hW t ht).1 hmD
    (scoreR_diff hg (hsol.nonneg t ht) hkm (hB r hR.1 hR.2).1 ψ b)
  unfold scoreA
  simp only [hπ]
  refine ⟨hres.1,hres.2.trans ((mul_le_mul_right hU _).trans ?_)⟩
  rw [show beta e * (1/2) / 2 - e = xStar e / 2 by unfold beta xStar; ring,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hR.1.le _))

#print axioms fluct_centered_bdd
#print axioms scoreA_scale
end KineticRiesz.Pro.MainC
