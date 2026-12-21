module
public import KineticRiesz.Pro.MainCRemDiff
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

variable {R l : ℝ} {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem rem_H (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hQ : ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2))
    (x y z : Phase d)
    (hxy : DifferentiableAt ℝ (B K χ ψ f (aAt a₀ Zf) r b l h false Q) (t,x,y))
    (hyx : DifferentiableAt ℝ (B K χ ψ f (aAt a₀ Zf) r b l h false Q) (t,y,x)) :
    H K f (B K χ ψ f (aAt a₀ Zf) r b l h false Q) t x y z =
      posAccel K χ ψ r b h f a₀ Zf t x y z +
      scoreAccel K f (pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t)) t x y z := by
  let k := (kick K (f t) x z).2
  have hv := rem_velocity (l:=l) hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb hh ht hQ
  have h1 := (velocity_apply hxy (k,0)).symm.trans (hv _ hxy _)
  have h2 := (velocity_apply hyx (0,k)).symm.trans (hv _ hyx _)
  rw [rem_score_zero ht hh hQ,zero_add] at h2
  have hi : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  have hl : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  obtain ⟨hc,_⟩ := remPos_cont hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb h t
  have hi1 := ((hc x y x k).mono hi).intervalIntegrable_of_Icc (μ := volume) hl
  have hi2 := ((hc y x x k).mono hi).intervalIntegrable_of_Icc (μ := volume) hl
  unfold posAccel remPos
  rw [intervalIntegral.integral_sub hi1 hi2]
  have hh' := congrArg₂ (· + ·) h1 h2
  refine hh'.trans ?_
  simp only [scoreAccel,midIntegrand,kick,k,map_zero,sub_zero,zero_sub,map_neg,inner_neg_right,mul_neg,
    intervalIntegral.integral_neg]
  ring

theorem rem_score_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hN : 2 ≤ N) (hR : 0 < R) (hR1 : R ≤ 1)
    (hQ : IsPairPath K χ f N R (max (t-h) 0) t (Q t)) :
    Measurable (pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t)) := by
  obtain ⟨L,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨C,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hf (u) (hw : u ∈ Ioc (max (t-h) 0) t) :=
    hL u (Icc_subset_Icc (le_max_right _ _) ht.2 (Ioc_subset_Icc_self hw))
  have hP := pairPath_continuousOn hf (hKR R hR hR1) hN hQ
  let S := fun (u:ℝ) (x:Phase d) => ψ (aAt a₀ Zf u x / b) • velScore (f (projIcc 0 (T:ℝ) T.2 u)) x
  have hR : Continuous (Function.uncurry S) :=
    regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
  have he (u) (hu : u ∈ Icc (max (t-h) 0) t) (z) :
      S u z = ψ (aAt a₀ Zf u z / b) • velScore (f u) z := by
    have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
    have hp : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu')
    simp only [S,hp]
  have hc := score_integral_continuous (h:=h) (max_le (by linarith) ht.1) hP
    (Kr_continuous hχ hK2.continuousOn hr₀) hR he
  have hm := measurable_fderiv_with_param ℝ (f := fun (zz : Phase d × Phase d)
    (vv : Pos d × Pos d) => ∫ u in max (t-h) 0..t, (1 - (t - u) / h) *
        inner ℝ (Kr K χ r ((Q t zz u).1.1 - (Q t zz u).2.1))
          (ψ (aAt a₀ Zf u (Q t (withVel zz vv) u).1 / b) • velScore (f u) (Q t (withVel zz vv) u).1)) hc
  have hu := hm.comp (show Measurable fun p : Phase d × Phase d => (p,p.1.2,p.2.2) by fun_prop)
  exact hu

#print axioms rem_H
#print axioms rem_score_meas
end KineticRiesz.Pro.MainC
