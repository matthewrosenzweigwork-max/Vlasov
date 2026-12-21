module
public import KineticRiesz.Pro.MainCClipMidPrice
public import KineticRiesz.Pro.MainCClipMidPair
public import KineticRiesz.Impl.LaneC.PropGradientFinePairAux

/-! Weighted clipping in the velocity range. Estimate all terms at a common
endpoint and leave the remaining disjoint source integral explicit. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.ShiftsAux

section
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ l : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℝ → Phase d × Phase d → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem mid_raw_mass (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hrp : 0 < r) (hb : 0 < b)
    (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hQ : ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2))
    {C : ℝ≥0∞}
    (hC : ∀ u ∈ Icc (0:ℝ) T, Measurable (Function.uncurry (markedPair K χ ψ r b f a₀ Zf u)) ∧
      (∫⁻ p, ‖Function.uncurry (markedPair K χ ψ r b f a₀ Zf u) p‖ₑ
        ∂(densMeas (f u)).prod (densMeas (f u))) ≤ C)
    (l : ℝ) :
    let U := fun p => B K χ ψ f (aAt a₀ Zf) r b l h false Q (t,p)
    Measurable U ∧ (∫⁻ p, ‖U p‖ₑ ∂(densMeas (f t)).prod (densMeas (f t))) ≤ C * ENNReal.ofReal h := by
  intro U
  have hprob := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hm := max_le (show t-h ≤ t by linarith) ht.1
  have hc := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrp hb l false
  let G (p : Phase d × Phase d) (u : ℝ) := (1-(t-u)/h) *
    pairG K χ ψ r b l false (f (projIcc 0 (T:ℝ) T.2 u)) (aAt a₀ Zf u)
      (flowAt Zf u t p.1) (flowAt Zf u t p.2)
  have hGc : Continuous (Function.uncurry G) := by
    have hx : Continuous fun q : (Phase d × Phase d) × ℝ => flowAt Zf q.2 t q.1.1 :=
      hc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.fst))
    have hy : Continuous fun q : (Phase d × Phase d) × ℝ => flowAt Zf q.2 t q.1.2 :=
      hc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.snd))
    have hp : Continuous fun q : (Phase d × Phase d) × ℝ =>
        (q.2,flowAt Zf q.2 t q.1.1,flowAt Zf q.2 t q.1.2) :=
      continuous_snd.prodMk (hx.prodMk hy)
    have hw' : Continuous (fun q : (Phase d × Phase d) × ℝ => 1-(t-q.2)/h) := by fun_prop
    have hGc' := hw'.mul (hG.comp hp)
    convert hGc' using 1 <;> funext q <;> rfl
  have he (u : ℝ) (hu : u ∈ Icc (max (t-h) 0) t) : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem _ (Icc_subset_Icc (le_max_right (t-h) 0) ht.2 hu))
  have heq : U = fun p => ∫ u in max (t-h) 0..t, G p u := by
    funext p
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hm] at hu
    simp only [G,hQ _ _ hu,he _ hu]
  rw [heq]
  refine ⟨(intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    hGc _ _).measurable,?_⟩
  simp only [intervalIntegral.integral_of_le hm]
  refine (lintegral_mono fun p => enorm_integral_le_lintegral_enorm _).trans ?_
  have hmG : Measurable (Function.uncurry (fun p u => ‖G p u‖ₑ)) := hGc.measurable.enorm
  erw [lintegral_lintegral_swap hmG.aemeasurable]
  refine le_trans (b := ∫⁻ _ in Ioc (max (t-h) 0) t, C) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' := Ioc_subset_Icc_self hu
    have huT := Icc_subset_Icc (le_max_right (t-h) 0) ht.2 hu'
    have hmp : MeasurePreserving (flowAt Zf u t) (densMeas (f t)) (densMeas (f u)) :=
      ⟨(flowAt_continuous hd hs hK2 hKb hr hw hsol hZ u t).measurable,
        map_flowAt_densAt hd hs hK2 hKb hr hw hsol hZ huT ht⟩
    have hprob' := isProbabilityMeasure_densMeas_sol hf₀ hsol huT
    obtain ⟨hV,hVC⟩ := hC u huT
    refine le_trans ?_ (((hmp.prod hmp).lintegral_comp hV.enorm).trans_le hVC)
    refine lintegral_mono fun p => ?_
    have hle : ENNReal.ofReal |1-(t-u)/h| ≤ 1 := by
      rw [← clipTriangle_eq hh hu']
      simpa using ENNReal.ofReal_le_ofReal (clipTriangle_le t h u)
    unfold G
    rw [enorm_mul,Real.enorm_eq_ofReal_abs]
    refine (mul_le_of_le_one_left zero_le hle).trans ?_
    change _ ≤ ‖markedPair K χ ψ r b f a₀ Zf u (flowAt Zf u t p.1) (flowAt Zf u t p.2)‖ₑ
    simp only [pairG,he _ hu',Bool.false_eq_true,ite_false,mul_one,markedPair,rawPair,regScore]
    rw [real_inner_comm]
  · rw [setLIntegral_const,Real.volume_Ioc]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [le_max_left (t-h) 0])) _

#print axioms mid_raw_mass
end

section
variable {d N : ℕ} {A B C e r h ξ c₀ L : ℝ}

theorem mid_contact_power (hd3 : 3 ≤ d) (he : e < 1/2)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : h ≤ 1) (ha : Acal d e N r ≤ r^(-2*e)) :
    (N:ℝ) * (r^rho d e)^2 * h ≤ r^(2*xStar e) := by
  have hrp := hr.1
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd3
  calc
    _ ≤ (N:ℝ) * (r^rho d e)^2 := mul_le_of_le_one_right (by positivity) hh
    _ = Acal d e N r * r^rho d e := by unfold Acal; ring
    _ ≤ r^(-2*e) * r^rho d e := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = r^(-2*e + rho d e) := (Real.rpow_add hrp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hrp hr.2 (by unfold rho xStar alpha; linarith)

theorem mid_contact_clip (hN : 1 ≤ (N:ℝ)) (hr : 0 < r) (hrt : r ≤ (N:ℝ)^(-c₀))
    (hξ : ξ < xStar e) (hξ₀ : 0 < ξ) (hL : r^ξ ≤ L) (hC : 0 ≤ C) :
    ENNReal.ofReal (2/L) * ENNReal.ofReal (C*r^(2*xStar e)) ≤
      ENNReal.ofReal (2*C*(N:ℝ)^(-(c₀*(2*xStar e-ξ)))) := by
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hL₀ : 0 < L := (Real.rpow_pos_of_pos hr _).trans_le hL
  have he : r^(2*xStar e) / r^ξ ≤ (N:ℝ)^(-(c₀*(2*xStar e-ξ))) := by
    rw [← Real.rpow_sub hr]
    refine (Real.rpow_le_rpow hr.le hrt (show 0 ≤ 2*xStar e-ξ by linarith)).trans_eq ?_
    rw [← Real.rpow_mul hN₀.le,neg_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [show 2/L*(C*r^(2*xStar e)) = 2*C*(r^(2*xStar e) / L) by ring]
  gcongr

theorem mid_error_components {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N : ℕ) {W : X → ℝ≥0∞} (hW : Measurable W)
    {U V R : X → ℝ} (hU : Measurable U) (hV : Measurable V)
    {A B : ℝ≥0∞}
    (hA : (N:ℝ≥0∞) * (∫⁻ x, W x * ‖U x‖ₑ ∂μ) ≤ A)
    (hB : (N:ℝ≥0∞) * (∫⁻ x, W x * ‖V x‖ₑ ∂μ) ≤ B) :
    (N:ℝ≥0∞) * (∫⁻ x, W x * ‖U x + V x + R x‖ₑ ∂μ) ≤ A+B +
      (N:ℝ≥0∞) * ∫⁻ x, W x * ‖R x‖ₑ ∂μ := by
  refine le_trans ?_ (add_le_add (add_le_add hA hB) le_rfl)
  rw [← mul_add,← mul_add]
  refine mul_le_mul_right ?_ _
  have hu : Measurable (fun x => W x * ‖U x‖ₑ) := hW.mul hU.enorm
  have hv : Measurable (fun x => W x * ‖V x‖ₑ) := hW.mul hV.enorm
  rw [← lintegral_add_left hu,← lintegral_add_left (show Measurable (fun x =>
    W x * ‖U x‖ₑ + W x * ‖V x‖ₑ) from hu.add hv)]
  refine lintegral_mono fun x => ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_right ((enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)) _

#print axioms mid_contact_power
#print axioms mid_contact_clip
#print axioms mid_error_components
end

section
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem mid_projection_contact (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hψ : IsScoreCutoff ψ) (c₂ : ℝ) :
    ∃ τ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (1/2),
    (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b → ∀ h ∈ Ioc (0:ℝ) τ,
    ∀ Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    (∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2)) →
    ∀ l : ℝ, ∀ p : Tag N, p.1 ≠ p.2 →
    let U := fun x y => B K χ ψ f (aAt a₀ Zf) r b l h false Q (t,x,y)
    let P := orderedField (midProjectionTerm N (densMeas (f t)) U)
    (N:ℝ≥0∞) * (∫⁻ Z, tagW (markedPair K χ ψ r b f a₀ Zf t) p Z *
      ‖P Finset.univ Z - P (afterTag p) Z‖ₑ ∂prodLaw (f t) N) ≤
        ENNReal.ofReal (C * N * (r^rho d e)^2 * h) := by
  obtain ⟨τ,hτ,A,B',hA,_,N₀,hc⟩ := vel_contacts hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀
    hd35 hr₀d hκ hαs δ hδ0 hδ1
  obtain ⟨G,hG,N₁,hbad⟩ := markBad_bound hK2 hs hKb hr hw hf₀ hT hsol hZ hr₀ hd35 hr₀d
    hκ hαs δ hδ0 hδ1 c₂
  obtain ⟨W,C,_,hC,hpair⟩ := marked_pair_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  refine ⟨τ,hτ,midProjCoef A G C W CK s,?_,max 3 (max N₀ N₁),?_⟩
  · unfold midProjCoef; positivity
  intro N hN H M hR t ht b hb r hrr hrb hbb h hh Q hQ l p hp U P
  have hN3 : 3 ≤ N := by omega
  have hprob := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hp' := isProbabilityMeasure_densAt hf₀ hsol ht
  have : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hrs : r ∈ Ioc (0:ℝ) 1 := ⟨hrr.1,hrr.2.trans (by norm_num)⟩
  have hct := hc N (by omega) H M hR t ht b hb.1 ∅ 0 (left_mem_Icc.mpr zero_le_one) h hh.2 r hrs
  have hD := hbad N (by omega) H M hR t ht r b hrb hbb
  obtain ⟨hU,hU₁⟩ := mid_raw_mass hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrr.1 hb.1
    hh.1 ht hQ (C := ENNReal.ofReal (C * r^rho d e))
    (fun u hu => ⟨(hpair r hrr b hb u hu).1,(hpair r hrr b hb u hu).2.1⟩) l
  obtain ⟨hV,hV₁,hV'⟩ := hpair r hrr b hb t ht
  have h₀ : max (t-h) 0 ≤ t := max_le (by linarith [hh.1]) ht.1
  have h₁ : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  refine le_trans (projection_contact_sum (U := U) hN3 hU hV p hp hU₁ hV₁ ?_)
    (midProjCost_le (W:=W) (CK:=CK) N hA hG hC hrs hh.1 h₁ hαs hD)
  intro q hq hshare he he'
  let L := ENNReal.ofReal (markScale W CK s r)
  refine le_trans ?_ (mul_le_mul_right (integrated_single hct h₀ p q hp hq hshare he he') (L*L))
  rw [← lintegral_const_mul' _ _ (by unfold L; finiteness)]
  refine lintegral_mono fun Z => ?_
  rw [mul_mul_mul_comm L L]
  refine mul_le_mul' ?_ (mid_raw_hit hd hK2 hs hKb hr hw hsol hZ (by omega : 2 ≤ N)
    ht hh.1 hQ (Cσ:=W) (fun u hu => (hpair r hrr b hb u hu).2.2) q Z l)
  rw [hit_at_anchor hZ]
  exact hV' (Z p.1) (Z p.2)

#print axioms mid_projection_contact
end

section
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem mid_contact_deletion (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : e < 1/2)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hψ : IsScoreCutoff ψ) (c₂ : ℝ) :
    ∃ τ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (1/2),
    (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b → ∀ h ∈ Ioc (0:ℝ) τ,
    Acal d e N r ≤ r^(-2*e) →
    ∀ Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    (∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2)) →
    ∀ l : ℝ, ∀ p : Tag N, p.1 ≠ p.2 →
    let U := B K χ ψ f (aAt a₀ Zf) r b l h false Q
    let P := fun t p => project (fun t => densMeas (f t)) U (t,p)
    let S := fun keep : Finset (Fin N) => mid K χ ψ r₀ M δ H (alpha d e) r b h f a₀ Zf keep P t
    let W := fun keep src : Finset (Fin N) => midW K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t 1
      f a₀ Zf keep src (fun u => 1-(t-u)/h)
    let V := tagW (markedPair K χ ψ r b f a₀ Zf t) p
    (N:ℝ≥0∞) * (∫⁻ Z, V Z * ‖S Finset.univ Z - S (afterTag p) Z‖ₑ ∂prodLaw (f t) N) ≤
      ENNReal.ofReal (C * r^(2*xStar e)) +
      (N:ℝ≥0∞) * ∫⁻ Z, V Z * ‖W (afterTag p) Finset.univ Z - W (afterTag p) (afterTag p) Z‖ₑ
        ∂prodLaw (f t) N := by
  obtain ⟨τ,hτ,A,D,hA,hD,N₀,hc⟩ := midW_contact hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀
    hd35 hr₀d hκ hαs δ hδ0 hδ1 hψ c₂
  obtain ⟨τ',hτ',C,hC,N₁,hpr⟩ := mid_projection_contact hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
    hχ hr₀ hd35 hr₀d hκ hαs δ hδ0 hδ1 hψ c₂
  obtain ⟨_,L,_,_,hpair⟩ := marked_pair_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  refine ⟨min 1 (min τ τ'),lt_min one_pos (lt_min hτ hτ'),C+A+D,by positivity,max N₀ N₁,?_⟩
  intro N hN H M hR t ht b hb r hrr hrb hbb h hh ha Q hQ l p hp U P S W V
  have hprob := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  have hrs : r ∈ Ioc (0:ℝ) 1 := ⟨hrr.1,hrr.2.trans (by norm_num)⟩
  have h₀ : max (t-h) 0 ≤ t := max_le (by linarith [hh.1]) ht.1
  obtain ⟨hh₁,hh'⟩ := le_min_iff.mp hh.2
  obtain ⟨hhτ,hhτ'⟩ := le_min_iff.mp hh'
  let X := orderedField (midProjectionTerm N (densMeas (f t)) (fun x y => U (t,x,y)))
  have hX := hpr N (by omega) H M hR t ht b hb r hrr hrb hbb h ⟨hh.1,hhτ'⟩ Q hQ l p hp
  have hY := hc N (by omega) H M hR t ht b hb r hrr hrb hbb h ⟨hh.1,hhτ⟩
    1 (right_mem_Icc.mpr zero_le_one) Finset.univ p hp
  have hU := (mid_raw_mass hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrr.1 hb.1
    hh.1 ht hQ (C := ENNReal.ofReal (L * r^rho d e))
    (fun u hu => ⟨(hpair r hrr b hb u hu).1,(hpair r hrr b hb u hu).2.1⟩) l).1
  have hXm (keep : Finset (Fin N)) : Measurable (X keep) :=
    orderedField_meas (midProjectionTerm_meas (U := fun x y => U (t,x,y)) hU) keep
  have hWm (keep : Finset (Fin N)) : Measurable (W keep Finset.univ) := by
    have hm := orderedField_meas
      (V := midTerm K χ ψ r₀ M δ H (alpha d e) r b h t 1 f a₀ Zf Finset.univ)
      (midTerm_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrr.1 hb.1
        hh.1 ht Finset.univ) keep
    convert hm using 1
    exact funext fun Z => (midTerm_sum _ _ Z).symm
  have hVm : Measurable V := tagW_meas (hpair r hrr b hb t ht).1 p
  let E := afterTag p
  have heq (Z : Config d N) : S Finset.univ Z - S E Z =
      X Finset.univ Z - X E Z + (W Finset.univ Finset.univ Z - W E Finset.univ Z) +
      (W E Finset.univ Z - W E E Z) := by
    have hu (I : Finset (Fin N)) : S I Z = X I Z + W I I Z :=
      mid_decompose h₀ hQ I Z l
    rw [hu,hu]; ring
  change (N:ℝ≥0∞) * (∫⁻ Z, V Z * ‖S Finset.univ Z - S E Z‖ₑ ∂prodLaw (f t) N) ≤ _
  simp_rw [heq]
  refine le_trans (mid_error_components (prodLaw (f t) N) N hVm
    (U:=fun Z => X Finset.univ Z - X E Z)
    (V:=fun Z => W Finset.univ Finset.univ Z - W E Finset.univ Z)
    (R:=fun Z => W E Finset.univ Z - W E E Z)
    ((hXm _).sub (hXm _)) ((hWm _).sub (hWm _)) hX hY) (add_le_add ?_ le_rfl)
  have hpw := mid_contact_power hd35.1 he hrs hh₁ ha
  have hrp := hrs.1
  have hhp := hh.1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_le_mul_of_nonneg_left hpw hC,mul_le_mul_of_nonneg_left hpw hA]

#print axioms mid_contact_deletion
end

end KineticRiesz.Pro.MainC
