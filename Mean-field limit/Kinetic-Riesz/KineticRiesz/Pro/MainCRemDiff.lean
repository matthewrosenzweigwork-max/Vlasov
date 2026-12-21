module
public import KineticRiesz.Pro.MainCRemPair
public import KineticRiesz.Pro.MainCRemFreeze
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {R l : ℝ} {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem rem_is_unshifted (hd3 : d ≠ 2) (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hN : 2 ≤ N) (ht : t ∈ Icc (0:ℝ) T)
    (hQ : IsPairPath K χ f N R (max (t-h) 0) t (Q t)) :
    ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2) := by
  obtain ⟨L,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hk : LipschitzWith 0 (KR K χ R) := by
    rw [show KR K χ R = fun _ => 0 by funext y; simp [KR,hd3]]
    exact LipschitzWith.const _
  have hu := isPairPath_of_flow (χ := χ) (R := R) (N := N) hd3 hZ (le_max_right (t-h) 0) ht
  have hf (u) (hw : u ∈ Ioc (max (t-h) 0) t) :=
    hL u (Icc_subset_Icc (le_max_right _ _) ht.2 (Ioc_subset_Icc_self hw))
  intro p u h
  have he : projIcc 0 (T:ℝ) T.2 t = ⟨t,ht⟩ := projIcc_of_mem _ ht
  simp only [flowAt, he]
  exact pairPath_unique hf hk hN hu hQ p u h

theorem rem_score_zero
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (hQ : ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2))
    (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r b : ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) (p : Phase d × Phase d) (v : Pos d) :
    pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t) p (0,v) = 0 := by
  unfold pairBScoreDeriv
  let F := fun vv : Pos d × Pos d =>
    ∫ u in max (t-h) 0..t, (1-(t-u)/h) *
      inner ℝ (Kr K χ r ((Q t p u).1.1 - (Q t p u).2.1))
        (ψ (aAt a₀ Zf u (Q t (withVel p vv) u).1 / b) • velScore (f u) (Q t (withVel p vv) u).1)
  change fderiv ℝ F _ _ = 0
  by_cases hd : DifferentiableAt ℝ F (p.1.2,p.2.2)
  · have hline := along_line hd (0,v)
    have he : (fun u : ℝ => F ((p.1.2,p.2.2) + (u-1) • (0,v))) = fun _ => F (p.1.2,p.2.2) := by
      funext u
      unfold F
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [uIcc_of_le (max_le (by linarith) ht.1)] at ha
      simp only [hQ _ _ ha,withVel,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
    rw [he] at hline
    exact hline.unique (hasDerivAt_const _ _)
  rw [fderiv_zero_of_not_differentiableAt hd]; rfl

theorem rem_velocity (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hQ : ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2))
    (p : Phase d × Phase d)
    (hu : DifferentiableAt ℝ (B K χ ψ f (aAt a₀ Zf) r b l h false Q) (t,p)) (v : Pos d × Pos d) :
    let X := fun x u => (flowAt Zf u t x).1
    let S := midScore ψ b t f a₀ Zf
    velocity (B K χ ψ f (aAt a₀ Zf) r b l h false Q) t p v =
      pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t) p v +
      ∫ u in max (t-h) 0..t, midIntegrand (Kr K χ r) (1-(t-u)/h) (S p.1 u)
        (X p.1 u) (X p.2 u)
        (velJacAt Zf u t p.1 v.1 - velJacAt Zf u t p.2 v.2) := by
  intro X S
  obtain ⟨hD,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hK := Kr_contDiff hχ hK2 hr₀
  have hR := regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
  let V := fun q : Pos d × Pos d => (t,withVel p q)
  let v₀ := (p.1.2,p.2.2)
  let G := fun (q : Pos d × Pos d) u => X (withVel p q).1 u - X (withVel p q).2 u
  let F := fun q u => Kr K χ r (G q u)
  let L := fun (q : Pos d × Pos d) u => 1 - (t-u)/h
  let A := fun q u => L q u •
    (ψ (aAt a₀ Zf u (flowAt Zf u t (withVel p q).1) / b) •
      velScore (f (projIcc 0 (T:ℝ) T.2 u)) (flowAt Zf u t (withVel p q).1))
  let D := fun q u =>
    ((velJacAt Zf u t (withVel p q).1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) -
    ((velJacAt Zf u t (withVel p q).2).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)))
  let J := fun q u => (fderiv ℝ (Kr K χ r) (G q u)).comp (D q u)
  have hX (i : (Phase d × Phase d) → Phase d) (hi : Continuous i) :
      Continuous (fun z : (Pos d × Pos d) × ℝ => flowAt Zf z.2 t (i (withVel p z.1))) :=
    hF.comp (continuous_snd.prodMk (continuous_const.prodMk (hi.comp (by unfold withVel; fun_prop))))
  have hV (i : (Phase d × Phase d) → Phase d) (hi : Continuous i) :
      Continuous (fun z : (Pos d × Pos d) × ℝ => velJacAt Zf z.2 t (i (withVel p z.1))) :=
    continuous_const.clm_comp ((hJ.comp (continuous_snd.prodMk
      (continuous_const.prodMk (hi.comp (by unfold withVel; fun_prop))))).clm_comp continuous_const)
  have hG : Continuous (Function.uncurry G) := (hX _ continuous_fst).fst.sub (hX _ continuous_snd).fst
  have hFc : Continuous (Function.uncurry F) := hK.continuous.comp hG
  have hA : Continuous (Function.uncurry A) :=
    (show Continuous (Function.uncurry L) by unfold L Function.uncurry; fun_prop).smul
      (hR.comp (continuous_snd.prodMk (hX _ continuous_fst)))
  have hd : Continuous (Function.uncurry D) :=
    ((hV _ continuous_fst).clm_comp continuous_const).sub ((hV _ continuous_snd).clm_comp continuous_const)
  have hj : Continuous (Function.uncurry J) := ((hK.continuous_fderiv (by decide)).comp hG).clm_comp hd
  have hfd (q : Pos d × Pos d) (u) : HasFDerivAt (fun w => F w u) (J q u) q := by
    have hg : HasFDerivAt (fun w => G w u) (D q u) q :=
      ((velJac_hasFDerivAt (hD u t (p.1.1,q.1))).comp q hasFDerivAt_fst).sub
        ((velJac_hasFDerivAt (hD u t (p.2.1,q.2))).comp q hasFDerivAt_snd)
    exact ((hK.differentiable (by decide)) _).hasFDerivAt.comp q hg
  let U := fun q => B K χ ψ f (aAt a₀ Zf) r b l h false Q (V q)
  change DifferentiableAt ℝ (B K χ ψ f (aAt a₀ Zf) r b l h false Q) (V v₀) at hu
  have hU : DifferentiableAt ℝ U v₀ := hu.comp v₀ (show DifferentiableAt ℝ V v₀ by
    unfold V withVel; fun_prop)
  have hi (u) (hu : u ∈ uIcc (max (t-h) 0) t) :
      u ∈ Icc (max (t-h) 0) t ∧ (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := by
    rw [uIcc_of_le (max_le (by linarith) ht.1)] at hu
    exact ⟨hu,congrArg Subtype.val (projIcc_of_mem T.2 (Icc_subset_Icc (le_max_right _ _) ht.2 hu))⟩
  have he (q) : U q = ∫ u in max (t-h) 0..t, inner ℝ (F q u) (A q u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [V,pairG,Bool.false_eq_true,ite_false,mul_one,hQ _ _ (hi u hu).1,F,G,X,A,L,(hi u hu).2,
      inner_smul_right]
  have key := rem_freeze hFc hA hj hfd _ _ v₀ U hU he v
  refine key.trans (congrArg₂ (· + ·) ?_ ?_)
  · unfold pairBScoreDeriv
    refine congrArg (fun H => fderiv ℝ H v₀ v) (funext fun q => ?_)
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [F,G,X,A,L,(hi u hu).2,inner_smul_right,hQ _ _ (hi u hu).1,withVel,v₀]
  · refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [A,L,(hi u hu).2,real_inner_smul_left,J,D,ContinuousLinearMap.comp_apply,
      sub_apply,
      G,X,v₀,withVel,midIntegrand,S,midScore]
    rfl

#print axioms rem_velocity
end KineticRiesz.Pro.MainC
