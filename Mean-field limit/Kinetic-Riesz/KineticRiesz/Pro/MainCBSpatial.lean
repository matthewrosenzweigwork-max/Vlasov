module
public import KineticRiesz.Pro.MainCSpatialProj

/-! Spatial derivatives of the actual projected pair primitive against
the evolving law. The row and column integrability are part of the result. -/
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

theorem pairB_spatial_projection (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ p ∂(μ t).prod (μ t), ∀ v w : Phase d,
      Integrable (fun x => spatial U t (x,p.2) (0,w)) (μ t) ∧
      Integrable (fun y => spatial U t (p.1,y) (v,0)) (μ t) ∧
      spatial (project μ U) t p (v,w) =
        spatial U t p (v,w) -
          (∫ x, spatial U t (x,p.2) (0,w) ∂μ t) -
          (∫ y, spatial U t (p.1,y) (v,0) ∂μ t) := by
  intro U μ
  obtain ⟨hU,hP,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hr₀ hb hN hR hR1 hh hh1 hr1 hb1 hlam cut hQ
  obtain ⟨L, _, hL, _⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨_, _, hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb lam cut
  obtain ⟨M,LG,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb
    hr1 hb1 hlam cut
  filter_upwards [pair_ae hsol hU,pair_ae hsol hP] with t ht ht'
  have hts := Ioo_subset_Icc_self ht.1
  have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol hts
  have hcont : Continuous fun p => U (t,p) := hU.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hts,mem_univ _⟩)
  have hbound : ∀ p, |U (t,p)| ≤ (M:ℝ)*h := fun p =>
    (pairBA_bound hh hts (fun u hu => (hGL u hu).1) Q p).1
  have hlip := pairB_phase_lip hN hh hts hL (hKR R hR hR1) hG hQ hGL
  have hproj := spatial_projection (ν := μ) hbound hlip hcont ht.2 ht'.2
  have hrow : ∀ᵐ x ∂μ t, ∀ᵐ y ∂μ t, DifferentiableAt ℝ U (t,x,y) :=
    Measure.ae_ae_of_ae_prod ht.2
  have hcol : ∀ᵐ y ∂μ t, ∀ᵐ x ∂μ t, DifferentiableAt ℝ U (t,x,y) :=
    Measure.ae_ae_of_ae_prod (p := fun p : Phase d × Phase d => DifferentiableAt ℝ U (t,p.2,p.1))
      (ae_swap_of_ae (p := fun p => DifferentiableAt ℝ U (t,p)) ht.2)
  filter_upwards [hproj,Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hcol] with p hp hrow' hcol'
  exact fun v w => ⟨(spatial_col hbound hlip hcont p.2 w hcol').2,
    (spatial_row hbound hlip hcont p.1 v hrow').2, hp v w⟩

#print axioms pairB_spatial_projection
end KineticRiesz.Pro.MainC
