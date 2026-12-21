module
public import KineticRiesz.Pro.MainCJRow
public import KineticRiesz.Pro.MainCJCenter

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

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

theorem J_estimate (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N : ℕ} {e c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q →
      let U := B K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q
      let μ := fun t => densMeas (f t)
      let P := project μ U
      let J := weakJ K f P
      (∀ t ∈ Icc (0:ℝ) T,
        IsCentered (μ t) (μ t) (J t) ∧
        eLpNorm (Function.uncurry (J t)) 2 ((μ t).prod (μ t)) ≤
          ENNReal.ofReal (D * (4 * (|C| * r^xStar e * Real.sqrt h)))) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        Function.uncurry (contract (μ t) (H K f P t)) =ᵐ[(μ t).prod (μ t)] Function.uncurry (J t)) := by
  obtain ⟨D,hD,hscore⟩ := score_sigma_total hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨_,_,hLip,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hcent := pair_centered hd hK2 hs hKb hr hw hf₀ hT hsol
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  refine ⟨D.toReal,ENNReal.toReal_nonneg,?_⟩
  intro N e c₀ r R b l h C Cp Q hN hQ U μ P J
  let cut := inRange1 N c₀ r
  have hb := hQ.hl.trans_le hQ.hlb
  obtain ⟨hU,hP,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb hN
    hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl cut hQ.path
  obtain ⟨M,_,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hQ.hr1 hQ.hb1 hQ.hl cut
  have hPP (t) (ht : t ∈ Icc (0:ℝ) T) :
      (∀ p, |P (t,p)| ≤ 4*((M:ℝ)*h)) ∧ IsCentered (μ t) (μ t) (fun x y => P (t,x,y)) := by
    have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hcont : Continuous (fun q => U (t,q)) := hU.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
    have hp := recenter_props (μ := μ t) (T := fun x y => U (t,x,y)) hcont.stronglyMeasurable
      ((M:ℝ)*h) (fun x y => (pairBA_bound hQ.hh ht (fun u hu => (hGL u hu).1) Q (x,y)).1)
    exact ⟨fun p => hp.2.1 p.1 p.2,hp.2.2⟩
  constructor
  · intro t ht
    have : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hm := measurable_fluct (hsol.regular t ht).1 hKm (hLip t ht).continuous.measurable
    have hpm : Continuous (fun q => P (t,q)) := hP.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
    obtain ⟨hpb,hpc⟩ := hPP t ht
    refine ⟨weakJ_centered (hcent t ht) hpm.measurable hpb hpc,?_⟩
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD]
    obtain ⟨ha,hwa,_⟩ := hG t ht
    exact square_of_rows (weakJ_meas hm hpm.measurable) fun z =>
      weakJ_row ENNReal.ofReal_ne_top hm hpm.measurable ha.continuous.measurable
        (fun x => hQ.rows_project ht hU x (hwa.2.1 x).1) z (hscore t ht b hb z)
  · have hi := H_actual_integrable hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb hN
      hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl cut hQ.path
    filter_upwards [pair_ae hsol hP] with t ht'
    have ht := Ioo_subset_Icc_self ht'.1
    have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hgp := isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht) hμ
    exact contract_eq_weakJ (hsol.regular t ht).1 hgp hP ht (hPP t ht).1 ht'.2 (hcent t ht) (hi t ht)

#print axioms J_estimate
end KineticRiesz.Pro.MainC
