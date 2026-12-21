module
public import KineticRiesz.Pro.MainCCanonRemSplit
public import KineticRiesz.Pro.MainCRemH
public import KineticRiesz.Pro.MainCPairStats

/-! The full projected derivative minus the raw position derivative,
in the second range, with the contraction still evaluated on the actual
projected primitive. -/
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
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem scoreAccel_row (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (t : ℝ)
    {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {D : Phase d × Phase d → Pos d × Pos d →L[ℝ] ℝ} (hm : Measurable D)
    (hD : Integrable (fun q => ‖D q‖) (μ.prod μ)) :
    ∀ᵐ x ∂μ, ∀ z, Integrable (fun y => scoreAccel K f D t x y z) μ := by
  filter_upwards [hD.prod_right_ae] with x hx
  intro z
  let v : Pos d × Pos d := ((kick K (f t) x z).2,0)
  have hmeas : Measurable (fun y => scoreAccel K f D t x y z) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((hm.comp (measurable_const.prodMk measurable_id)).prodMk (measurable_const (a:=v)))
  exact (hx.mul_const ‖v‖).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun y => (D (x,y)).le_opNorm v)

theorem midR_projected_split (hd3 : d ≠ 2) (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q)
    (hrN : r < (N:ℝ)^(-c₀)) :
    let ν := fun t => densMeas (f t)
    let U := B K χ ψ f (aAt a₀ Zf) r b l h false Q
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
    let μ := ν t
    let G := H K f (project ν U) t
    let P := posAccel K χ ψ r b h f a₀ Zf t
    let D := pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t)
    let S := scoreAccel K f D t
    ∀ᵐ Z ∂prodLaw (f t) N,
      tripleStatistic (remainder μ G) Z - midR K χ ψ r b h f a₀ Zf t Z =
      tripleStatistic (remainder μ (centerMid μ S)) Z +
        ((N:ℝ)-2)/(N-1) * (ustat (contract μ (centerMid μ S)) Z -
          ustat (contract μ G) Z - ustat (omitMid μ P) Z) -
        ((N:ℝ)-1)⁻¹ * ustat (fun x y => P x y y) Z := by
  intro ν U
  have hb := hQ.hl.trans_le hQ.hlb
  have hpro := pairB_spatial_projection hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl false hQ.path
  obtain ⟨hU,_,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl false hQ.path
  filter_upwards [pair_ae hsol hU,hpro] with t ht hdiff
  intro μ G P D S
  have hts := Ioo_subset_Icc_self ht.1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol hts
  have he := H_remove_middle (ν := ν) (U := U) K f hdiff
  have hp := rem_is_unshifted hd3 hd hK2 hKb hr hw hsol hZ hN hts (hQ.path t hts)
  have hraw : ∀ᵐ q ∂μ.prod μ, ∀ z, H K f U t q.1 q.2 z = P q.1 q.2 z + S q.1 q.2 z := by
    filter_upwards [ht.2,ae_swap_of_ae ht.2] with q hxy hyx
    exact fun z => rem_H hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb hQ.hh hts hp
      q.1 q.2 z hxy hyx
  have hm : Measurable D := rem_score_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hQ.hr hb hQ.hh hts hN hQ.hR hQ.hR1 (hQ.path t hts)
  have hmD : MemLp (fun q => ‖D q‖) (ENNReal.ofReal (3/2)) (μ.prod μ) :=
      (hQ.BpScore t hts hrN (3/2) (by constructor <;> norm_num)).trans_lt ENNReal.ofReal_lt_top
  have hrow := scoreAccel_row K f t hm (hmD.integrable (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)))
  have hpr : ∀ᵐ q ∂μ.prod μ, ∀ z, G q.1 q.2 z =
      P q.1 q.2 z + centerMid μ S q.1 q.2 z - omitMid μ P q.1 z := by
    filter_upwards [he, hraw, Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_ae_of_ae_prod hraw), Measure.quasiMeasurePreserving_fst.ae hrow,
      hdiff, ae_swap_of_ae hdiff] with q hq hq' hxy hS h1 h2
    intro z
    let v := kick K (f t) q.1 z
    have hh : Integrable (fun y => H K f U t q.1 y z) μ :=
      (h1 v 0).2.1.add (h2 0 v).1
    have hP : omitMid μ P q.1 z =
        (∫ y, H K f U t q.1 y z ∂μ) - omitMid μ S q.1 z := by
      unfold omitMid
      rw [← integral_sub hh (hS z)]
      apply integral_congr_ae
      filter_upwards [hxy] with y hy
      exact (sub_eq_iff_eq_add.mpr (hy z)).symm
    change H K f (project ν U) t q.1 q.2 z = _
    rw [hq z,hq' z,hP,centerMid]
    ring
  filter_upwards [triple_mid_split μ hN (G:=G) (P:=P) (S:=S) hpr] with Z hZ'
  rw [midR_expand hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb hQ.hh hts]
  exact hZ'

#print axioms midR_projected_split
end KineticRiesz.Pro.MainC
