module
public import KineticRiesz.Ext.KRTagged.WindowFTC
public import KineticRiesz.Ext.SF14.Window
public import KineticRiesz.LaneE.ProdLaw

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

def flow (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (u t : ℝ) (z : Phase d) := Zf (clampT T u) (clampT T t) z

def travel (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (u t : ℝ) (p : Phase d × Phase d) := (flow Zf u t p.1, flow Zf u t p.2)

theorem center_law (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (hL : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith L (phaseFieldAt K f a))
    (t : ℝ) {c : Phase d → Phase d → Pos d}
    (z z' : Phase d) (hc : Continuous (c z)) :
    centerSecond (f (clampT T t)) c z z' =
      c z z' - ∫ y, c z (flow Zf t 0 y) ∂densMeas f₀ := by
  let s := clampT T t
  have hflow : flow Zf t 0 = Φ s := by
    funext y
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,T.2⟩
    have he := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.ode_eqOn hL
      (path_deriv hZ 0 y) (g := fun u => Φ u y) (hsol.flow_ode y) h0
      ((hZ _ _).1.trans (hsol.flow_zero y).symm)
    have hp : clampT T (s:ℝ) = s := projIcc_val _ _
    simpa only [hp] using! he s.2
  have hpush : (densMeas f₀).map (Φ s) = densMeas (f s) := hsol.pushforward _ s.2
  rw [hflow,← integral_map (hsol.flow_continuous _ s.2).aemeasurable hc.aestronglyMeasurable,hpush]
  have hm := (hsol.regular _ s.2).1.continuous.measurable.ennreal_ofReal
  rw [densMeas,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [centerSecond,ENNReal.toReal_ofReal (hsol.nonneg _ s.2 _)]
  rfl

def source (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (f : ℝ → Phase d → ℝ) (T : ℝ≥0) (r t : ℝ) (p : Phase d × Phase d) :=
  centerSecond (f (clampT T t)) (fun z z' => dyadicPiece K χ r (z.1-z'.1)) p.1 p.2

theorem source_cont (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (hL : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith L (phaseFieldAt K f a))
    (hc : Continuous (dyadicPiece K χ r)) {M : ℝ} (hb : ∀ y, ‖dyadicPiece K χ r y‖ ≤ M)
    (hz : Continuous (fun p : ℝ × ℝ × Phase d => flow Zf p.1 p.2.1 p.2.2))
    [IsProbabilityMeasure (densMeas f₀)] :
    Continuous (Function.uncurry (source K χ f T r)) := by
  let F := fun (p : ℝ × Phase d × Phase d) y =>
    dyadicPiece K χ r (p.2.1.1 - (flow Zf p.1 0 y).1)
  have hm (p) : Continuous (F p) :=
    hc.comp (continuous_const.sub (hz.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).fst)
  have hv (y) : Continuous (fun p => F p y) :=
    hc.comp ((continuous_snd.fst.fst).sub (hz.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).fst)
  have hi := continuous_of_dominated (μ := densMeas f₀) (F := F)
    (fun p => (hm p).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun y => hb _) (integrable_const M) (Eventually.of_forall hv)
  refine ((hc.comp ((continuous_snd.fst.fst).sub (continuous_snd.snd.fst))).sub hi).congr fun p => ?_
  exact (center_law hsol hZ hL p.1 (c := fun z z' => dyadicPiece K χ r (z.1-z'.1))
    p.2.1 p.2.2 (hc.comp (continuous_const.sub continuous_fst))).symm

#print axioms source_cont
end KineticRiesz.Pro.Tagged.Material
