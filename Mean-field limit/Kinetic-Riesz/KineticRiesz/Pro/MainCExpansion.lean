module
public import KineticRiesz.Pro.MainCHCenter
public import KineticRiesz.Pro.MainCHInt
public import KineticRiesz.Pro.MainCContract

/-! Full unshifted derivative assembly through eq:third, including
the centered contraction, triply centered remainder and the estimate
from lem:stats with its constant fixed before the scale parameters. -/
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

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats

theorem H_canonical (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b)
    (hN : 2 ≤ N) (hR : 0 < R) (hR1 : R ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hr1 : r ≤ 1/2) (hb1 : b ≤ 1) (hlam : 0 < lam) (cut : Bool)
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v)) :
    let U := B K χ ψ f (aAt a₀ Z) r b lam h cut Q
    let μ := fun t => densMeas (f t)
    let P := project μ U
    let G := H K f P
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), IsCentered (μ t) (μ t) (contract (μ t) (G t)) ∧
      CanonicalThree (μ t) (remainder (μ t) (G t)) := by
  intro U μ P G
  have hi := H_actual_integrable hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb hN hR
    hR1 hh hh1 hr1 hb1 hlam cut hQ
  have hd' := pairB_spatial_projection hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb hN hR
    hR1 hh hh1 hr1 hb1 hlam cut hQ
  filter_upwards [ae_restrict_mem measurableSet_Icc,hd'] with t ht hdiff
  have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  exact contract_centered (G := G t) (hi t ht) (H_middle_zero (ν := μ) (U := U) K f hdiff)
    (ae_of_all _ fun p => (H_last_zero hf₀ hsol ht P p.1 p.2).2)

theorem unshifted_derivative (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b)
    (hN : 2 ≤ N) (hR : 0 < R) (hR1 : R ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hr1 : r ≤ 1/2) (hb1 : b ≤ 1) (hlam : 0 < lam) (cut : Bool)
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v)) :
    let U := B K χ ψ f (aAt a₀ Z) r b lam h cut Q
    let μ := fun t => densMeas (f t)
    let P := project μ U
    let V := pairSource K χ ψ f (aAt a₀ Z) N R r b lam h cut Q
    let W := fun t => recenter (μ t) (fun x y => V t (x,y))
    let J := fun t => contract (μ t) (H K f P t)
    let G := fun t => remainder (μ t) (H K f P t)
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (pairStatistic (N := N) P) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      IsCentered (μ t) (μ t) (J t) ∧ CanonicalThree (μ t) (G t) ∧
      ∀ᵐ z ∂prodLaw (f t) N,
        material K (pairStatistic P) t z =
          ustat (W t) z + ((N:ℝ)-1)⁻¹ * ustat (samePair K f P t) z +
          ((N:ℝ)-2) / (N-1) * ustat (J t) z + tripleStatistic (G t) z := by
  intro U μ P V W J G
  obtain ⟨hlip, hd'⟩ := unshifted_primitive hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb
    hN hR hR1 hh hh1 hr1 hb1 hlam cut hQ
  have hc := H_canonical hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb hN hR
    hR1 hh hh1 hr1 hb1 hlam cut hQ
  refine ⟨hlip, ?_⟩
  filter_upwards [hc,hd'] with t ht ht'
  refine ⟨ht.1,ht.2,?_⟩
  filter_upwards [ht'] with z hz
  rw [hz,pairError_eq_third K f _ hN]
  simp only [add_assoc]
  rfl

theorem canonical_three_estimate (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (G : Phase d → Phase d → Phase d → ℝ) (p : ℝ),
      CanonicalThree μ G → 1 ≤ p → p ≤ 2 →
      eLpNorm (tripleStatistic (N := N) G) (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (C * (N:ℝ) ^ (3/p-2)) *
          eLpNorm (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2)
            (ENNReal.ofReal p) (μ.prod (μ.prod μ)) := by
  obtain ⟨C,hC,h⟩ := (lem_stats (d := d)).2.2.2
  refine ⟨C,hC,fun N μ _ G p hG hp hp2 => ?_⟩
  rw [show tripleStatistic (N := N) G = _ from funext (triple_as_filter G)]
  exact h N μ G p hG hp hp2

#print axioms unshifted_derivative
#print axioms canonical_three_estimate
end KineticRiesz.Pro.MainC
