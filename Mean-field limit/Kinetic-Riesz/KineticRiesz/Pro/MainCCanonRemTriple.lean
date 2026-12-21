module
public import KineticRiesz.Pro.MainCCanonRemScore

/-! The second-range score-only derivative costs no factor h/r. -/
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

theorem score_triple_core {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {p : ℝ} {A : ℝ≥0∞} {S : Phase d → Phase d → Phase d → ℝ}
    (hp : 1 ≤ p)
    (hS : Measurable (fun q : Phase d × Phase d × Phase d => S q.1 q.2.1 q.2.2))
    (h0 : ∀ x y, ∫ z, S x y z ∂μ = 0)
    (hscore : threeLp μ p S ≤ A) (hA : A < ⊤) :
    IsCentered μ μ (contract μ (centerMid μ S)) ∧
    CanonicalThree μ (remainder μ (centerMid μ S)) ∧
    threeLp μ p (remainder μ (centerMid μ S)) ≤ 4 * A := by
  have hm : MemLp (fun q : Phase d × Phase d × Phase d => S q.1 q.2.1 q.2.2)
      (ENNReal.ofReal p) (μ.prod (μ.prod μ)) := hscore.trans_lt hA
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨hcon,hcan⟩ := centerMid_canonical (S := S) (μ:=μ) (hm.integrable h1) h0
  refine ⟨hcon,hcan,?_⟩
  have hJ : Measurable (Function.uncurry (omitMid μ S)) :=
    (hS.comp (mp12 μ).measurable).stronglyMeasurable.integral_prod_left'.measurable
  have hc : Measurable (fun q : Phase d × Phase d × Phase d => centerMid μ S q.1 q.2.1 q.2.2) :=
    hS.sub (hJ.comp (measurable_fst.prodMk measurable_snd.snd))
  have hrem := remove_middle_cost (μ := μ) (A:=S) (B:=centerMid μ S) hp hS hc
    (Eventually.of_forall fun _ _ => rfl)
  exact hrem.trans (mul_le_mul_right hscore 4)

theorem score_triple_estimate (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {p : ℝ} (hp : p ∈ Ioo (1:ℝ) 2) (hpd : (1+s)*p < d) :
    ∃ A B' : ℝ, 0 < A ∧ 0 ≤ B' ∧ ∀ {N : ℕ} {e c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q →
      r < (N:ℝ)^(-c₀) → ∀ t ∈ Icc (0:ℝ) T,
      let μ := densMeas (f t)
      let D := pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t)
      let S := scoreAccel K f D t
      let R' := remainder μ (centerMid μ S)
      IsCentered μ μ (contract μ (centerMid μ S)) ∧ CanonicalThree μ R' ∧
      eLpNorm (tripleStatistic (N := N) R') (ENNReal.ofReal p) (prodLaw (f t) N) ≤
        ENNReal.ofReal (A * (N:ℝ) ^ (3/p-2)) *
          (4 * (ENNReal.ofReal (Cp p * r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
            h ^ (1 / p) * b ^ (-(max (2 - 5 / (2 * p)) 0))) * ENNReal.ofReal B' ^ (1/p))) := by
  obtain ⟨A,hA,hstat⟩ := canonical_three_estimate d
  obtain ⟨B',hB',hM⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp.1.le hpd
  obtain ⟨_,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  refine ⟨A,B',hA,hB',?_⟩
  intro N e c₀ r R b l h C Cp Q hN hQ hrN t ht μ D S R'
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hD : Measurable D := rem_score_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hQ.hr (hQ.hl.trans_le hQ.hlb) hQ.hh ht hN hQ.hR hQ.hR1 (hQ.path t ht)
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hf := (hL t ht).continuous.measurable
  have hS := scoreAccel_meas hKm hf hD
  have hscore := (scoreAccel_moment (μ:=μ) hp.1.le hKm hf hD (hM t ht)).trans
    (mul_le_mul_left (hQ.BpScore t ht hrN p hp) _)
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  obtain ⟨hcon,hcan,hbound⟩ := score_triple_core (μ:=μ) (S:=S) hp.1.le hS
    (scoreAccel_last_zero hf₀ hsol ht D) hscore
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
  exact ⟨hcon,hcan,(hstat N μ R' p hcan hp.1.le hp.2.le).trans (mul_le_mul_right hbound _)⟩

#print axioms score_triple_estimate
end KineticRiesz.Pro.MainC
