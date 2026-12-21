module
public import KineticRiesz.Pro.MainCCanonRemScore
public import KineticRiesz.Pro.MainCCanonRemPoint

/-! Last-label cancellation after the middle integration. -/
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


theorem omitMid_zero_of_sub {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {G P S : Phase d → Phase d → Phase d → ℝ}
    (hG : Integrable (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (hS : Integrable (fun r : Phase d × Phase d × Phase d => S r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (h0 : ∀ x y, ∫ z, G x y z ∂μ = 0)
    (h1 : ∀ x y, ∫ z, S x y z ∂μ = 0)
    (he : ∀ᵐ q ∂μ.prod μ, ∀ z, G q.1 q.2 z = P q.1 q.2 z + S q.1 q.2 z) :
    ∀ᵐ x ∂μ, ∫ z, omitMid μ P x z ∂μ = 0 := by
  filter_upwards [hG.prod_right_ae,hS.prod_right_ae,Measure.ae_ae_of_ae_prod he] with x hg hs hx
  have hp : Integrable (fun q : Phase d × Phase d => P x q.1 q.2) (μ.prod μ) := by
    refine (hg.sub hs).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx] with q hq
    exact sub_eq_iff_eq_add.mpr (hq q.2)
  unfold omitMid
  rw [← integral_integral_swap hp]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hx,hg.prod_right_ae,hs.prod_right_ae] with y hy hg' hs'
  have hG' : Integrable (G x y) μ := hg'
  have hS' : Integrable (S x y) μ := hs'
  have hp' : P x y = fun z => G x y z - S x y z := funext fun z => (sub_eq_iff_eq_add.mpr (hy z)).symm
  simp only [hp',integral_sub hG' hS',h0,h1,sub_zero]

theorem posAccel_omit_zero (hd3 : d ≠ 2) (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {p : ℝ} (hp : p ∈ Ioo (1:ℝ) 2) (hpd : (1+s)*p < d)
    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q)
    (hrN : r < (N:ℝ)^(-c₀)) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      ∀ᵐ x ∂densMeas (f t),
      ∫ z, omitMid (densMeas (f t)) (posAccel K χ ψ r b h f a₀ Zf t) x z ∂densMeas (f t) = 0 := by
  let ν := fun t => densMeas (f t)
  let U := B K χ ψ f (aAt a₀ Zf) r b l h false Q
  have hb := hQ.hl.trans_le hQ.hlb
  obtain ⟨hU,_,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl false hQ.path
  obtain ⟨L,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨CR, _, hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb l false
  obtain ⟨M,LG,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hQ.hr1 hQ.hb1 hQ.hl false
  obtain ⟨C₁,_,hM⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ
    (p:=1) le_rfl (by rw [mul_one]; linarith [s_lt_of_eqRange hr])
  obtain ⟨B',hB',hM'⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp.1.le hpd
  filter_upwards [pair_ae hsol hU] with t hta
  let μ := ν t
  let D := pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t)
  let S := scoreAccel K f D t
  let P := posAccel K χ ψ r b h f a₀ Zf t
  have ht := Ioo_subset_Icc_self hta.1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hD : Measurable D := rem_score_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hQ.hr (hQ.hl.trans_le hQ.hlb) hQ.hh ht hN hQ.hR hQ.hR1 (hQ.path t ht)
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hf := (hL t ht).continuous.measurable
  have hS := scoreAccel_meas hKm hf hD
  have hscore := (scoreAccel_moment (μ:=μ) hp.1.le hKm hf hD (hM' t ht)).trans
    (mul_le_mul_left (hQ.BpScore t ht hrN p hp) _)
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.1.le
  have hm : MemLp (fun q : Phase d × Phase d × Phase d => S q.1 q.2.1 q.2.2)
      (ENNReal.ofReal p) (μ.prod (μ.prod μ)) := hscore.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
  have hi := hm.integrable h1
  have hlip := pairB_phase_lip hN hQ.hh ht hL (hKR R hQ.hR hQ.hR1) hG hQ.path hGL
  have hpos := pairLip_nonneg L (CR * R ^ (-(2+s))).toNNReal LG hQ.hh
  have hg := H_integrable (U:=U) (μ:=μ) (C:=C₁) hpos hlip hKm hf (by
    intro x; simpa only [μ,ν,ENNReal.rpow_one,densAt,densMeas] using hM t ht x)
  refine omitMid_zero_of_sub (μ:=μ) (P:=P) (G:=H K f U t) (S:=S) hg hi
    (fun x y => (H_last_zero hf₀ hsol ht U x y).2) (scoreAccel_last_zero hf₀ hsol ht D) ?_
  have he := rem_is_unshifted hd3 hd hK2 hKb hr hw hsol hZ hN ht (hQ.path t ht)
  filter_upwards [hta.2,ae_swap_of_ae hta.2] with q hxy hyx
  exact fun z => rem_H hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb hQ.hh ht he
    q.1 q.2 z hxy hyx

#print axioms posAccel_omit_zero
end KineticRiesz.Pro.MainC
