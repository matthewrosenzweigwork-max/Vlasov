module
public import KineticRiesz.Pro.MainCCanonRemCommute
public import KineticRiesz.Pro.MainCCanonRemFirst
public import KineticRiesz.Pro.MainCCanonRemWeighted
public import KineticRiesz.Pro.MainCCanonRemPairLP

/-! The first-label contraction of the middle-centered score derivative. -/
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

theorem score_pair_estimate (hd3 : d ≠ 2) (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hα : 1+s ≤ alpha d e) {p : ℝ} (hp : p ∈ Ioo (1:ℝ) 2) (hpd : (1+s)*p < d) :
    ∃ A B' h₀ : ℝ, 0 ≤ A ∧ 0 ≤ B' ∧ 0 < h₀ ∧ ∀ {N : ℕ} {c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q →
      r < (N:ℝ)^(-c₀) → h ≤ h₀ → ∀ t ∈ Icc (0:ℝ) T,
      let μ := densMeas (f t)
      let D := pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t)
      let S := scoreAccel K f D t
      eLpNorm (ustat (N:=N) (contract μ (centerMid μ S))) (ENNReal.ofReal p) (prodLaw (f t) N) ≤
        ENNReal.ofReal (32*(N:ℝ)^(2/p-1)) *
          (2 * (ENNReal.ofReal (A*r^(rho d e)*h) * ENNReal.ofReal B'^(1/p))) := by
  obtain ⟨A,h₀,hA,hh₀,hpt⟩ := score_D_first hd3 hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα
  obtain ⟨B',hB',hM⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp.1.le hpd
  obtain ⟨_,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  refine ⟨A,B',h₀,hA,hB',hh₀,?_⟩
  intro N c₀ r R b l h C Cp Q hN hQ hrN hsmall t ht μ D S
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hD : Measurable D := rem_score_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hQ.hr (hQ.hl.trans_le hQ.hlb) hQ.hh ht hN hQ.hR hQ.hR1 (hQ.path t ht)
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hf := (hL t ht).continuous.measurable
  have hS := scoreAccel_meas hKm hf hD
  have hscore := (scoreAccel_moment (μ:=μ) hp.1.le hKm hf hD (hM t ht)).trans
    (mul_le_mul_left (hQ.BpScore t ht hrN p hp) _)
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.1.le
  have hm : MemLp (fun q : Phase d × Phase d × Phase d => S q.1 q.2.1 q.2.2)
      (ENNReal.ofReal p) (μ.prod (μ.prod μ)) := hscore.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
  have hi := hm.integrable h1
  have hcon := (centerMid_canonical (S:=S) (μ:=μ) hi (scoreAccel_last_zero hf₀ hsol ht D)).1
  have hrc := centerMid_contract_cost (S:=S) (μ:=μ) hp.1.le hS hi
  have hb := scoreAccel_contract_raw (μ:=μ) hp.1 hKm hf hD ENNReal.ofReal_ne_top
    (hpt hN hQ hsmall t ht) (hM t ht)
  exact (centered_pair_p hN hcon p hp.1.le hp.2.le).trans
    (mul_le_mul_right (hrc.trans (mul_le_mul_right hb 2)) _)

#print axioms score_pair_estimate
end KineticRiesz.Pro.MainC
