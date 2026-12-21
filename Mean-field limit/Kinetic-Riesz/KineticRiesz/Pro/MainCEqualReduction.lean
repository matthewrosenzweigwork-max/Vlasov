module
public import KineticRiesz.Pro.MainCEqualSplit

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

theorem algebra (μ : Measure (Phase d)) (Z : Config d N)
    (u v g a j x y : Phase d → Phase d → ℝ) (c V : ℝ) :
    ustat u Z - ustat (fun z w => v z w + a z w - c * j z w) Z -
      scalar N μ (fun z w => x z w - y z w) -
      (ustat (fun z w => g z w - a z w - ((N:ℝ)-1)⁻¹ * y z w) Z +
        ((N:ℝ)-1)⁻¹ * ustat x Z + c * ustat j Z + V) =
    (ustat u Z - ustat v Z - ustat g Z) -
      sameDev μ (fun z w => x z w - y z w) Z - V := by
  simp only [scalar,sameDev,ustat,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-! The output of this reduction has the signs in eq:red. In particular the
three-label remainder to be cancelled in the next range has a minus sign. -/
theorem unshifted_reduction {s CK e c₀ C : ℝ} {Cp : ℝ → ℝ}
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q) :
    let cut := inRange1 N c₀ r
    let a := aAt a₀ Z
    let U := B K χ ψ f a r b l h cut Q
    let μ := fun t => densMeas (f t)
    let P := project μ U
    let E := equalKernel K χ R f U
    let F := fun t => fluct (Kr K χ r) (f t)
    let V := scoreA K χ ψ e r f a T
    let AA := project μ (A K χ ψ f a r b l h cut Q)
    let G := fun t => recenter (μ t) (pairG K χ ψ r b l cut (f t) (a t))
    let J := weakJ K f P
    let D := fun t => remainder (μ t) (H K f P t)
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      ustat (F t) z -
        ustat (fun x y => V t x y + AA (t,x,y) - ((N:ℝ)-2)/(N-1) * J t x y) z -
        scalar N (μ t) (E t) -
        material K (pairStatistic P) t z =
      (ustat (F t) z - ustat (V t) z - ustat (G t) z) -
        sameDev (μ t) (E t) z - tripleStatistic (D t) z := by
  intro cut a U μ P E F V AA G J D
  obtain ⟨_,_,hJ⟩ := J_estimate hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
  have hder := (unshifted_derivative hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hQ.hr (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1
    hQ.hr1 hQ.hb1 hQ.hl cut hQ.path).2
  filter_upwards [ae_restrict_mem measurableSet_Icc,hder,(hJ hN hQ).2] with t ht hd' ht'
  have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hu : ustat (N := N) (contract (μ t) (H K f P t)) =ᵐ[prodLaw (f t) N] ustat (J t) :=
    ustat_eq_ae (μ t) N ht'
  have hW := source_split hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hQ ht
  filter_upwards [hd'.2.2,hu] with z hz hj
  rw [hz,hW,hj]
  exact algebra (μ t) z (F t) (V t) (G t) (fun x y => AA (t,x,y)) (J t)
    (samePair K f P t) (recenter (μ t) (partnerDeriv K χ R U t))
    (((N:ℝ)-2)/(N-1)) (tripleStatistic (D t) z)

#print axioms unshifted_reduction
end KineticRiesz.Pro.MainC.Equal
