module
public import KineticRiesz.Ext.KRTagMoment.Kick
public import KineticRiesz.Ext.KRTagMoment.Powers
public import KineticRiesz.Ext.SF14.ScoreFree
public import KineticRiesz.Ext.KRFluct.Centered
public import KineticRiesz.Frozen.LaneE.VelPairFDeriv
/-! Distinct labels, manuscript lines 3584–3591. Both entries of the
velocity derivative are evaluated simultaneously. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Fluct
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {μ : Measure (Phase d)} {p : ℝ} {b : Phase d → Phase d → Pos d}

theorem distinct_control (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpd : (1+s)*p < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ (g : Phase d → Phase d → Pos d),
      let μ := densMeas (f t)
      let V := Function.uncurry (velPairFDeriv g)
      let G := kick K (f t) g
      AEStronglyMeasurable V (μ.prod μ) → eLpNorm V (ENNReal.ofReal p) (μ.prod μ) < ⊤ →
      Integrable (triple G) (μ.prod (μ.prod μ)) ∧
      (∀ᵐ x ∂μ, ∫ z, cutoffMean μ G x z ∂μ = 0) ∧
      ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
      eLpNorm (doubleSum (cutoffRest μ G) i) (ENNReal.ofReal p) (prodLaw (f t) N) ≤
        C * ENNReal.ofReal ((N:ℝ)^(2/p-3/2)) * eLpNorm V (ENNReal.ofReal p) (μ.prod μ) := by
  obtain ⟨D,hD,hB⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp hpd
  have hz := centered_integrable_mean_zero hd hK2 hs hKb hr hw hf hsol hZ
  have hp0 : 0 < p := by linarith
  refine ⟨(d:ℝ≥0∞) * 64 * 2 * (ENNReal.ofReal D + ENNReal.ofReal D)^(1/p),
    by finiteness,?_⟩
  intro t ht g μ V G hm hV
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf hsol ht
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfm := KineticRiesz.Pro.MainC.measurable_force (hsol.regular t ht).1.continuous.measurable hKm
  have hdm : Measurable (Function.uncurry (drift K (f t))) := by
    unfold Function.uncurry drift; fun_prop
  obtain ⟨hGm,hLG⟩ := kick_moment (μ:=μ) hdm ENNReal.ofReal_ne_top (fun x => hB t ht x.1) hp hm
  have hpn : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hi : Integrable (triple G) (μ.prod (μ.prod μ)) :=
    (show MemLp (triple G) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) from
      hLG.trans_lt (ENNReal.mul_lt_top hV (by finiteness))).integrable hpn
  have hc : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0 :=
    Eventually.of_forall (fun q => kick_zero (μ:=μ) (fun x => hz t ht x.1) g q.1 q.2)
  refine ⟨hi,cutoffMean_zero hi hc,fun N hN i => ?_⟩
  obtain ⟨hR,hc2,hc3,hLR⟩ := cutoffRest_bound hi hc hp
  refine (doubleSum_eLpNorm N hN hR hc2 hc3 i hp hp2).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right
    (hLR.trans (mul_le_mul_right hLG _)) _) (d:ℝ≥0∞)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64)]
  norm_num
  unfold V
  ring

#print axioms distinct_control
end KineticRiesz.Pro.Tagged
