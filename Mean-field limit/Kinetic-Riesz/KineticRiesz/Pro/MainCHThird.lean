module
public import KineticRiesz.Pro.MainCHMoment

/-! Probabilistic third-label estimate at the exact pair velocity
derivative interface. The contraction is already retained in the pair
statistic, so the three-label estimate is applied to the remainder. -/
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

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

noncomputable def thirdCost (C D : ℝ) (N : ℕ) (p : ℝ) (E : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (N:ℝ) ^ (3/p-2)) *
    (4 * ((2 * E) * (ENNReal.ofReal D) ^ (1/p)))

theorem H_triple_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v))
    {p C D : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hM : ∀ t ∈ Icc (0:ℝ) T, ∀ x : Pos d,
      ∫⁻ y, ‖K (x-y.1)-vlasovForce K (f t) x‖ₑ ^ p ∂densAt f t ≤ ENNReal.ofReal D)
    (hstat : ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (G : Phase d → Phase d → Phase d → ℝ) (p : ℝ),
      CanonicalThree μ G → 1 ≤ p → p ≤ 2 →
      eLpNorm (tripleStatistic (N := N) G) (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (C * (N:ℝ) ^ (3/p-2)) * threeLp μ p G) :
    let U := B K χ ψ f (aAt a₀ Z) r b lam h cut Q
    let μ := fun t => densMeas (f t)
    let P := project μ U
    let G := fun t => remainder (μ t) (H K f P t)
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      eLpNorm (tripleStatistic (N := N) (G t)) (ENNReal.ofReal p) (prodLaw (f t) N) ≤
        thirdCost C D N p
          (eLpNorm (fun z => ‖pairBVelDeriv K χ ψ f (aAt a₀ Z) r b lam h
            (max (t-h) 0) t cut (Q t) z‖) (ENNReal.ofReal p) ((μ t).prod (μ t))) := by
  intro U μ P G
  have hpro := pairB_spatial_projection hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb
    hN hR hR1 hh hh1 hr1 hb1 hlam cut hQ
  have hc := H_canonical hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb hN hR
    hR1 hh hh1 hr1 hb1 hlam cut hQ
  obtain ⟨hU,_,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb
    hN hR hR1 hh hh1 hr1 hb1 hlam cut hQ
  obtain ⟨_,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  filter_upwards [pair_ae hsol hU,hpro,hc] with t ht hdiff hcanon
  have hts := Ioo_subset_Icc_self ht.1
  have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol hts
  have hcont : Continuous fun p => U (t,p) := hU.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hts,mem_univ _⟩)
  have hfm := (hL t hts).continuous.measurable
  have he := H_remove_middle (ν := μ) (U := U) K f hdiff
  have hrm := remove_middle_cost hp (H_meas hKm hfm U) (H_meas hKm hfm P) he
  have hm := H_moment hp hKm hfm hcont ht.2 (hM t hts)
  refine (hstat N (μ t) (G t) p hcanon.2 hp hp2).trans ?_
  exact mul_le_mul_right (hrm.trans (mul_le_mul_right hm 4)) _

#print axioms H_triple_bound
end KineticRiesz.Pro.MainC
