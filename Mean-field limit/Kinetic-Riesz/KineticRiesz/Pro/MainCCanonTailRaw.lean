module
public import KineticRiesz.Pro.MainCCanonTailPoint
public import KineticRiesz.Pro.MainCCanonTailOcc
public import KineticRiesz.Pro.MainCCanonRemHit
public import KineticRiesz.Pro.MainCFixedVel
public import KineticRiesz.Impl.LaneC.PropGradientPairs
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux
open Metric KineticRiesz.Impl.LaneC.PropGradientAux
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

attribute [local irreducible] flowAt pairG
theorem tail_raw_sq (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hα : 1+s ≤ alpha d e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ hbar > (0:ℝ), ∀ {N : ℕ} {c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q →
      l^(2/3:ℝ) ≤ b → h ≤ hbar → ∀ t ∈ Icc (0:ℝ) T,
      let U := fun c p => B K χ ψ f (aAt a₀ Zf) r b l h c Q (t,p)
      (eLpNorm (U false - U true) 2 ((densMeas (f t)).prod (densMeas (f t)))) ^ 2 ≤
        ENNReal.ofReal (D * r^(2*xStar e) * l * h) := by
  have hd : 2 ≤ d := by omega
  have hd' : d ≠ 2 := by omega
  obtain ⟨D,hD,hcost⟩ := tail_speed_cost hd3 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα
  obtain ⟨L,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  refine ⟨12*D,by positivity,1/(32*((L:ℝ)+1)),by positivity,?_⟩
  intro N c₀ r R b l h C Cp Q hN hQ hlb hsmall t ht U
  have hh := hQ.hh
  have hrp := hQ.hr
  have hb := hQ.hl.trans_le hQ.hlb
  have hl := hQ.hl
  have hut := max_le (show t-h ≤ t by linarith) ht.1
  have hsub : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  have hth : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have hF := fun u hu => hL u (hsub hu)
  have hk : LipschitzWith 0 (KR K χ R) := by
    rw [show KR K χ R = fun _ => 0 by funext y; simp [KR,hd']]
    exact LipschitzWith.const _
  have hsm : ((L:ℝ)+2*(((N:ℝ)-1)⁻¹ * ((0:ℝ≥0):ℝ))) * (t-max (t-h) 0)^2 ≤ 1/8 := by
    have hlim := (le_div_iff₀ (show 0 < 32*((L:ℝ)+1) by positivity)).mp hsmall
    have h2 : (t-max (t-h) 0)^2 ≤ h := by nlinarith [hQ.hh1]
    simp only [NNReal.coe_zero,mul_zero,add_zero]
    nlinarith [mul_le_mul_of_nonneg_left h2 L.2]
  have hpath := rem_is_unshifted hd' hd hK2 hKb hr hw hsol hZ hN ht (hQ.path t ht)
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let μ := (densMeas (f t)).prod (densMeas (f t))
  have hc := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1
  let W := fun (p : Phase d × Phase d) (u : ℝ) => (flowAt Zf u t p.1).2 - (flowAt Zf u t p.2).2
  have hx : Continuous fun q : (Phase d × Phase d) × ℝ => flowAt Zf q.2 t q.1.1 :=
    hc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.fst))
  have hy : Continuous fun q : (Phase d × Phase d) × ℝ => flowAt Zf q.2 t q.1.2 :=
    hc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.snd))
  have hW : Continuous (Function.uncurry W) := hx.snd.sub hy.snd
  let G (c : Bool) (p : Phase d × Phase d) (u : ℝ) :=
    pairG K χ ψ r b l c (f (projIcc 0 (T:ℝ) T.2 u)) (aAt a₀ Zf u)
      (flowAt Zf u t p.1) (flowAt Zf u t p.2)
  have hG (c : Bool) : Continuous (Function.uncurry (G c)) :=
    (pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrp hb l c).comp
      (continuous_snd.prodMk (hx.prodMk hy))
  let J (c : Bool) (p : Phase d × Phase d) (u : ℝ) := (1-(t-u)/h) * G c p u
  have hJ (c) : Continuous (Function.uncurry (J c)) :=
    (show Continuous (fun q : (Phase d × Phase d) × ℝ => 1-(t-q.2)/h) by fun_prop).mul (hG c)
  let V (p : Phase d × Phase d) (u : ℝ) := G false p u - G true p u
  have hV : Continuous (Function.uncurry V) := (hG false).sub (hG true)
  have he (u : ℝ) (hu : u ∈ Icc (max (t-h) 0) t) : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem _ (hsub hu))
  have heq (c : Bool) : U c = fun p => ∫ u in max (t-h) 0..t, J c p u := by
    funext p
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hut] at hu
    simp only [J,G,hpath _ _ hu,he _ hu]
  have hm (c : Bool) : Measurable (U c) := by
    rw [heq]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (hJ c) _ _).measurable
  have hp (p : Phase d × Phase d) :
      ‖(U false-U true) p‖ₑ^2 ≤ ENNReal.ofReal (12*r) *
      ∫⁻ u in Icc (max (t-h) 0) t, ‖W p u‖ₑ^(-1:ℝ)*‖V p u‖ₑ^(2:ℝ) := by
    have hv : Measurable (fun u => ‖V p u‖ₑ) :=
      (hV.comp (continuous_const.prodMk continuous_id)).measurable.enorm
    have hsupp (u : ℝ) (hu : u ∈ Icc (max (t-h) 0) t)
        (hy' : ¬ ‖(Q t p u).1.1-(Q t p u).2.1‖ ≤ 2*r) : ‖V p u‖ₑ = 0 := by
      rw [hpath p u hu] at hy'
      have hz (c : Bool) : G c p u = 0 :=
        pairG_eq_zero_of_far (Kr_eq_zero_of_far hχ hrp) (lt_of_not_ge hy')
      simp [V,hz]
    have hocc := speed_occupation_sq hχ (hQ.path t ht) hF hk hN hsm hrp p hv hsupp
    rw [← ENNReal.rpow_two]
    refine le_trans ?_ (hocc.trans_eq ?_)
    · apply ENNReal.rpow_le_rpow _ (by norm_num)
      have hint (c) : IntervalIntegrable (J c p) volume (max (t-h) 0) t :=
        ((hJ c).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [Pi.sub_apply,heq,heq,← intervalIntegral.integral_sub (hint false) (hint true),
        intervalIntegral.integral_of_le hut]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_
        (lintegral_mono_set Ioc_subset_Icc_self))
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      have hw' : ‖1-(t-u)/h‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs, abs_le]
        have h1 : 0 ≤ (t-u)/h := div_nonneg (by linarith [hu.2]) hh.le
        have h2 : (t-u)/h ≤ 1 := (div_le_one hh).mpr (by linarith [hu.1])
        constructor <;> linarith
      simp only [J,← mul_sub,enorm_mul]
      exact mul_le_of_le_one_left zero_le hw'
    · congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      rw [hpath _ _ hu]
  rw [← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ ((hm false).sub (hm true)).aestronglyMeasurable]
  have hmv : Measurable (Function.uncurry
      (fun p u => ‖W p u‖ₑ^(-1:ℝ) * ‖V p u‖ₑ^(2:ℝ))) :=
    (hW.measurable.enorm.pow_const _).mul (hV.measurable.enorm.pow_const _)
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  erw [lintegral_lintegral_swap hmv.aemeasurable]
  refine le_trans (b := ENNReal.ofReal (12*r) *
      ∫⁻ _ in Icc (max (t-h) 0) t, ENNReal.ofReal (D*r^(rho d e-alpha d e)*l)) ?_ ?_
  · apply mul_le_mul_right
    refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
    have hmp : MeasurePreserving (flowAt Zf u t) (densMeas (f t)) (densMeas (f u)) :=
      ⟨(flowAt_continuous hd hs hK2 hKb hr hw hsol hZ u t).measurable,
        map_flowAt_densAt hd hs hK2 hKb hr hw hsol hZ (hsub hu) ht⟩
    have hμ' := isProbabilityMeasure_densMeas_sol hf₀ hsol (hsub hu)
    let A := fun c => pairG K χ ψ r b l c (f u) (aAt a₀ Zf u)
    have hg (c) : Measurable (Function.uncurry (A c)) := by
      obtain ⟨B,L',h'⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
        hrp hb hQ.hr1 hQ.hb1 hl c
      exact (h' u (hsub hu)).2.continuous.measurable
    have hm' : Measurable (fun p : Phase d × Phase d =>
        ‖p.1.2-p.2.2‖ₑ ^ (-1:ℝ) * ‖A false p.1 p.2-A true p.1 p.2‖ₑ ^ (2:ℝ)) :=
      ((measurable_fst.snd.sub measurable_snd.snd).enorm.pow_const _).mul
        (((hg false).sub (hg true)).enorm.pow_const _)
    simp only [W,V,G,he u hu]
    exact ((hmp.prod hmp).lintegral_comp hm').trans_le
      (hcost r ⟨hrp,hQ.hr1⟩ u (hsub hu) b ⟨hb,hQ.hb1⟩ l hl hlb)
  · rw [setLIntegral_const,Real.volume_Icc]
    refine (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hth) _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have he' : r^(2*xStar e) = r * r^(rho d e-alpha d e) := by
      rw [show 2*xStar e = 1 + (rho d e-alpha d e) by unfold rho alpha xStar; ring,
        Real.rpow_add hrp,Real.rpow_one]
    rw [he']
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

#print axioms tail_raw_sq
end KineticRiesz.Pro.MainC
