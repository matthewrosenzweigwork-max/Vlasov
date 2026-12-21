module
public import KineticRiesz.Ext.KRTagMoment.Force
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
theorem kick_zero {ρ : Phase d → ℝ} (hK : ∀ x, Integrable (drift K ρ x) μ ∧
    ∫ z, drift K ρ x z ∂μ = 0) (b : Phase d → Phase d → Pos d) (x y : Phase d) :
    ∫ z, kick K ρ b x y z ∂μ = 0 := by
  have hx := (hK x).1
  have hy := (hK y).1
  unfold kick
  rw [(velPairFDeriv b x y).integral_comp_comm (hx.prodMk hy),
      integral_pair hx hy, (hK x).2, (hK y).2]
  exact map_zero _

theorem kick_moment {ρ : Phase d → ℝ} (hK : Measurable (Function.uncurry (drift K ρ)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hB : ∀ x, ∫⁻ z, ‖drift K ρ x z‖ₑ ^ p ∂μ ≤ C)
    (hp : 1 ≤ p) (hd : AEStronglyMeasurable (Function.uncurry (velPairFDeriv b)) (μ.prod μ))
    [IsProbabilityMeasure μ] :
    AEStronglyMeasurable (triple (kick K ρ b)) (μ.prod (μ.prod μ)) ∧
    eLpNorm (triple (kick K ρ b)) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) ≤
      eLpNorm (Function.uncurry (velPairFDeriv b)) (ENNReal.ofReal p) (μ.prod μ) *
        (C+C) ^ (1/p) := by
  let D := Function.uncurry (velPairFDeriv b)
  let G (q : (Phase d × Phase d) × Phase d) := kick K ρ b q.1.1 q.1.2 q.2
  let H (q : (Phase d × Phase d) × Phase d) :=
    (drift K ρ q.1.1 q.2,drift K ρ q.1.2 q.2)
  have hm : Measurable H := (hK.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)).prodMk (hK.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have ha : AEStronglyMeasurable (triple (kick K ρ b)) (μ.prod (μ.prod μ)) := by
    have hmp : MeasurePreserving (fun q : Phase d × Phase d × Phase d => (q.1,q.2.1))
        (μ.prod (μ.prod μ)) (μ.prod μ) := (MeasurePreserving.id μ).prod measurePreserving_fst
    have hH : Measurable (fun q : Phase d × Phase d × Phase d => H ((q.1,q.2.1), q.2.2)) :=
      hm.comp (by fun_prop)
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hd.comp_measurePreserving hmp).prodMk hH.aestronglyMeasurable)
  refine ⟨ha,?_⟩
  have hG : AEStronglyMeasurable G ((μ.prod μ).prod μ) := ha.comp_measurePreserving (triple_last μ)
  have hp0 : 0 < p := by linarith
  have h0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hL : ∫⁻ q, ‖G q‖ₑ ^ p ∂(μ.prod μ).prod μ ≤
      (∫⁻ q, ‖D q‖ₑ ^ p ∂μ.prod μ) * (C+C) := by
    rw [lintegral_prod _ (hG.aemeasurable.enorm.pow_const p), ← lintegral_mul_const' _ _ (by finiteness)]
    refine lintegral_mono fun q => ?_
    have hsum : ∫⁻ z, ‖H (q,z)‖ₑ ^ p ∂μ ≤ C+C := by
      refine le_trans ?_ (add_le_add (hB q.1) (hB q.2))
      have hx : Measurable (drift K ρ q.1) := hK.comp measurable_prodMk_left
      rw [← lintegral_add_left (hx.enorm.pow_const p)]
      refine lintegral_mono fun z => ?_
      simp only [H,← ofReal_norm, Prod.norm_def]
      rcases le_total ‖drift K ρ q.1 z‖ ‖drift K ρ q.2 z‖ with h|h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_add_right le_rfl
    refine le_trans ?_ (mul_le_mul_right hsum (‖D q‖ₑ ^ p))
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((D q).le_opNorm (H (q,z)))
  have he : eLpNorm G (ENNReal.ofReal p) ((μ.prod μ).prod μ) =
      eLpNorm (triple (kick K ρ b)) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) :=
    eLpNorm_comp_measurePreserving ha (triple_last μ)
  rw [← he,eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hG,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hd, ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hL (by positivity : 0 ≤ 1/p)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

#print axioms kick_moment
end KineticRiesz.Pro.Tagged
