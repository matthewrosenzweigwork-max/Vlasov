module
public import KineticRiesz.Ext.KRTagged.FlowCenter
public import KineticRiesz.Ext.KRTagged.Spatial
public import KineticRiesz.Ext.SF14.ScoreFree

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.SF KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {L : ℝ≥0} {χ : Pos d → ℝ} {r h : ℝ}


structure Regular (K : Pos d → Pos d) (χ : Pos d → ℝ) (f₀ : Phase d → ℝ)
    (f : ℝ → Phase d → ℝ) (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (r : ℝ) (M : ℝ) (D P : ℝ≥0) : Prop where
  prob : IsProbabilityMeasure (densMeas f₀)
  source : Continuous (Function.uncurry (source K χ f T r))
  center : ∀ (t : ℝ) {c : Phase d → Phase d → Pos d}
    (z z' : Phase d), Continuous (c z) → centerSecond (f (clampT T t)) c z z' =
      c z z' - ∫ y, c z (flow Zf t 0 y) ∂densMeas f₀
  diag : ∀ t z, flow Zf t t z = z
  cocycle : ∀ a ∈ Icc (0:ℝ) T, ∀ u t z, flow Zf u a (flow Zf a t z) = flow Zf u t z
  kdiff : Differentiable ℝ (dyadicPiece K χ r)
  klip : LipschitzWith D (dyadicPiece K χ r)
  bound : ∀ y, ‖dyadicPiece K χ r y‖ ≤ M
  zcont : Continuous (fun p : ℝ × ℝ × Phase d => flow Zf p.1 p.2.1 p.2.2)
  zdiff : ∀ a b, Differentiable ℝ (flow Zf a b)
  zlip : ∀ a b, LipschitzWith P (flow Zf a b)

open KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.LemPairAux

theorem regular (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (hL : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith L (phaseFieldAt K f a))
    (hχ : KineticRiesz.Fluct.IsRadialCutoff χ) (hr₀ : 0 < r) :
    ∃ M D P, Regular K χ f₀ f Zf r M D P := by
  have hcut := to_sec2 hχ
  have he : dyadicPiece K χ r = KineticRiesz.LaneC.Sec2.Kr K χ r := funext (as_Kr K χ r)
  have hc : ContDiff ℝ 2 (dyadicPiece K χ r) := he.symm ▸ Kr_contDiff hcut hK2 hr₀
  have hcs : HasCompactSupport (dyadicPiece K χ r) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Pos d) (2*r)) ?_
    intro x hx
    by_contra hb
    have h : 2*r < ‖x‖ := by simpa [mem_closedBall] using hb
    exact hx ((congrFun he x).trans (Kr_eq_zero_of_far hcut hr₀ x h))
  obtain ⟨M,hM⟩ := hcs.exists_bound_of_continuous hc.continuous
  obtain ⟨D,hD⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by norm_num))
  have hkd := hc.differentiable (by norm_num)
  obtain ⟨hz,hzc,_,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨P,hP⟩ := (flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ).2.1
  have hp := LaneE.densMeas_isProbabilityMeasure hf.1
  refine ⟨M,D.toNNReal,P,hp,source_cont hsol hZ hL hc.continuous hM hzc,
    fun t _ => center_law hsol hZ hL t,fun t z => (hZ _ z).1,
    fun a ha u t z => flow_cocycle hZ hL a ha t z u,hkd,?_,hM,hzc,
    fun a b z => (hz a b z).differentiableAt,hP⟩
  refine lipschitzWith_of_nnnorm_fderiv_le hkd fun y => ?_
  rw [← NNReal.coe_le_coe,coe_nnnorm,Real.coe_toNNReal']
  exact (hD y).trans (le_max_left _ _)

#print axioms regular
end KineticRiesz.Pro.Tagged.Material
