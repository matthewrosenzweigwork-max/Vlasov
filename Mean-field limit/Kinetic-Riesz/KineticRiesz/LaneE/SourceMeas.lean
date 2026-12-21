module

public import KineticRiesz.LaneE.LinBackward
public import KineticRiesz.LaneE.FlowCont
public import KineticRiesz.Impl.LaneB.Glaeser

/-!
# Lane E checked helper: node linBackward#meas (b), interval integrability of the source

Route: `f_u = f₀ ∘ Z_{0,u}` (D's `Glaeser.twoTime_inverse`, `Glaeser.f_zero_eq`, A's
`charFlow_transport_eq`) together with joint continuity of the flow (`linBackward_flow_continuous`)
gives joint continuity of `(b, z') ↦ f_b z'`, hence joint measurability of the derivative
(`measurable_fderiv_with_param`) and of the integrand; the parametric integral is strongly
measurable in `b` (`StronglyMeasurable.integral_prod_right'`) and bounded by `C M`
(`linBackward_B0`). The gate cannot import Workers modules, so this block is replayed in
`Workers/E/combined/SourceMeas_combined.lean` (Duhamel block, LinBackward block, this block).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.LaneE

open KineticRiesz.Fluct

/-- linBackward#meas (b) (l.3252, l.3268-3269): for a jointly measurable bounded `G`, the
Duhamel integrand `b ↦ B_b G_b (Z_{b,a} z)` is interval integrable on `[a,t]`. -/
theorem linBackward_source_intervalIntegrable {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) (t : Icc (0 : ℝ) T)
    (G : Icc (0 : ℝ) t → Phase d → ℝ) (hGm : Measurable (Function.uncurry G))
    (hGb : ∃ M : ℝ, ∀ a z, |G a z| ≤ M) (a : Icc (0 : ℝ) t) (z : Phase d) :
    IntervalIntegrable (fun b => linSource K (f (clampT T b)) (G (clampSub t b))
      (Zf (clampT T b) (clampT T a) z)) volume a t := by
  obtain ⟨M, hM⟩ := hGb
  obtain ⟨C, hC⟩ := linBackward_B0 hd hK2 hs hKb hr hw hf hT hsol
  have hcont := linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  -- transport `f_u = f₀ ∘ Z_{0,u}` (D's `twoTime_inverse`, A's `charFlow_transport_eq`)
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  have hmeas := KineticRiesz.LaneA.weightedCharSol_force_meas hKm hsol hL
  set z0 : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.2 T.2⟩ with hz0
  have hf0 := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.f_zero_eq hf hsol T.2
  have hft : ∀ (u : Icc (0 : ℝ) T) y, f u y = f₀ (Zf z0 u y) := by
    intro u y
    have hinv := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.twoTime_inverse
      (F := fun r => vlasovForce K (f r)) hL hsol.flow_zero hsol.flow_ode hZ u y
    have h1 := KineticRiesz.LaneA.charFlow_transport_eq hL hB hmeas hsol.flow_zero hsol.flow_ode
      (fun t ht => (hsol.regular t ht).1.continuous) hsol.nonneg hsol.pushforward u u.2
      (Zf z0 u y)
    rw [hinv.2, hf0] at h1
    exact h1
  have hcT : Continuous (clampT T) :=
    show Continuous (projIcc (0 : ℝ) (T : ℝ) T.2) from continuous_projIcc
  have hcS : Continuous (clampSub t) :=
    show Continuous (projIcc (0 : ℝ) (t : ℝ) t.2.1) from continuous_projIcc
  -- joint continuity of `(b, z') ↦ f_b z'`
  have hfj : Continuous (Function.uncurry fun (b : ℝ) (y : Phase d) => f (clampT T b) y) := by
    have : (Function.uncurry fun (b : ℝ) (y : Phase d) => f (clampT T b) y) =
        fun p : ℝ × Phase d => f₀ (Zf z0 (clampT T p.1) p.2) := by
      funext p; exact hft _ _
    rw [this]
    exact hf.2.1.continuous.comp (hcont.comp (continuous_const.prodMk
      ((hcT.comp continuous_fst).prodMk continuous_snd)))
  have hD : StronglyMeasurable fun p : ℝ × Phase d => fderiv ℝ (f (clampT T p.1)) p.2 :=
    (measurable_fderiv_with_param ℝ hfj).stronglyMeasurable
  have hZc : Continuous fun b : ℝ => Zf (clampT T b) (clampT T a) z :=
    hcont.comp (hcT.prodMk (continuous_const (y := (clampT T a, z))))
  have hV : StronglyMeasurable fun p : ℝ × Phase d =>
      ((0 : Pos d), K (p.2.1 - (Zf (clampT T p.1) (clampT T a) z).1)) :=
    (measurable_const.prodMk (hKm.comp ((measurable_fst.comp measurable_snd).sub
      ((continuous_fst.comp (hZc.comp continuous_fst)).measurable)))).stronglyMeasurable
  have hGj : StronglyMeasurable fun p : ℝ × Phase d => G (clampSub t p.1) p.2 :=
    (hGm.comp ((hcS.measurable.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hH : StronglyMeasurable fun p : ℝ × Phase d =>
      fderiv ℝ (f (clampT T p.1)) p.2 (0, K (p.2.1 - (Zf (clampT T p.1) (clampT T a) z).1)) *
        G (clampSub t p.1) p.2 :=
    ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hD.prodMk hV)).mul hGj
  have hmeasb : StronglyMeasurable fun b => linSource K (f (clampT T b)) (G (clampSub t b))
      (Zf (clampT T b) (clampT T a) z) := by
    unfold linSource
    exact hH.integral_prod_right'.neg
  have hbd : ∀ b : ℝ, ‖linSource K (f (clampT T b)) (G (clampSub t b))
      (Zf (clampT T b) (clampT T a) z)‖ ≤ C * M := by
    intro b
    rw [Real.norm_eq_abs]
    exact (hC _ (clampT T b).2 _ (hGm.comp measurable_prodMk_left) M (hM _) _).2
  have hat : (a : ℝ) ≤ t := a.2.2
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
  exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hmeasb.aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)

end KineticRiesz.LaneE
