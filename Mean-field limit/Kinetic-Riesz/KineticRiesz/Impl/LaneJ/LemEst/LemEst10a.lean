module

public import KineticRiesz.Impl.LaneF.GridConv
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.rieszForce
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.Compact

/-!
# LE-10a (lane J, helper H1 for lem:est, author lane A): integrability of the Riesz force against a density

Statement: Workers/J/notes/LE10a_STATEMENT.lean.txt (sha256 0fd2c9f5...), the first D-E1 conjunct of the frozen
`lem_est` in generic form: for a continuous `ρ` vanishing outside the ball of radius `R` in `Phase d`, the map
`y ↦ rieszForce s (x - y.1)` is integrable against `densMeas ρ`.

Proof: `densMeas ρ` has density `ofReal ∘ ρ`, bounded by `M0` and supported in `K ×ˢ K` with `K = closedBall 0 R`.
The integrand is dominated by `M0 · (1_K(p)‖F(x-p)‖) · 1_K(v)`, integrable on the product by `Integrable.mul_prod`.
The factor `1_K(p)‖F(x-p)‖` is integrable by Haar translation and negation invariance applied to the staged local
integrability of `rieszForce`. Only staged results are used.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneJ.LemEst.Tor10a

theorem lemEst_10a {d : ℕ} (hd : 1 ≤ d) (s : ℝ) (hsd : s + 1 < d) (ρ : Phase d → ℝ) (hρ : Continuous ρ)
    (R : ℝ) (hR : ∀ z : Phase d, ρ z ≠ 0 → ‖z‖ ≤ R) (x : Pos d) :
    Integrable (fun y : Phase d => rieszForce s (x - y.1)) (densMeas ρ) := by
  have : (volume : Measure (Pos d)).IsNegInvariant :=
    ⟨by rw [Measure.neg]; exact (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving.map_eq⟩
  obtain ⟨Rp, hRp, hRsupp⟩ : ∃ Rp : ℝ, 0 < Rp ∧ ∀ z : Phase d, ρ z ≠ 0 → ‖z‖ ≤ Rp :=
    ⟨max R 0 + 1, by have := le_max_right R 0; linarith,
      fun z hz => (hR z hz).trans (by linarith [le_max_left R 0])⟩
  have hKc : IsCompact (closedBall (0 : Pos d) Rp) := isCompact_closedBall 0 Rp
  have hKmeas : MeasurableSet (closedBall (0 : Pos d) Rp) := measurableSet_closedBall
  have hS : ∀ y : Phase d, ρ y ≠ 0 → y ∈ closedBall (0 : Pos d) Rp ×ˢ closedBall (0 : Pos d) Rp := by
    intro y hy
    have hyR : ‖y‖ ≤ Rp := hRsupp y hy
    exact ⟨mem_closedBall_zero_iff.2 ((norm_fst_le y).trans hyR),
      mem_closedBall_zero_iff.2 ((norm_snd_le y).trans hyR)⟩
  -- uniform bound for ρ
  obtain ⟨C, hC⟩ := (hKc.prod hKc).exists_bound_of_continuousOn hρ.continuousOn
  have hM0nn : 0 ≤ max C 0 := le_max_right _ _
  have hM0 : ∀ y : Phase d, ‖ρ y‖ ≤ max C 0 := by
    intro y
    by_cases hy : ρ y = 0
    · rw [hy, norm_zero]
      exact hM0nn
    · exact (hC y (hS y hy)).trans (le_max_left _ _)
  -- weight ψ: continuous, compactly supported, and ≥ 1/(Rp+1) on the ball of radius Rp
  set ψ : Pos d → ℝ := fun t => max 0 (1 - ‖t‖ / (Rp + 1)) with hψdef
  have hψc : Continuous ψ :=
    continuous_const.max (continuous_const.sub (continuous_norm.div_const _))
  have hψnn : ∀ t, 0 ≤ ψ t := fun t => le_max_left _ _
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) (Rp + 1)) (fun t ht => ?_)
    have hbig : Rp + 1 < ‖t‖ := by
      rw [mem_closedBall_zero_iff, not_le] at ht
      exact ht
    have h1 : 1 < ‖t‖ / (Rp + 1) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hneg : 1 - ‖t‖ / (Rp + 1) ≤ 0 := by linarith
    show max 0 (1 - ‖t‖ / (Rp + 1)) = 0
    exact max_eq_left hneg
  -- local integrability and the convolution integrability of ψ · F(x - ·)
  have hloc : LocallyIntegrable (rieszForce (d := d) s) :=
    KineticRiesz.Impl.LaneF.locallyIntegrable_rieszForce hd s hsd
  have hconv : ConvolutionExistsAt ψ (rieszForce s) x (ContinuousLinearMap.lsmul ℝ ℝ) :=
    hψs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hψc hloc x
  -- measurability
  have hmeasF : Measurable (rieszForce (d := d) s) := by
    unfold rieszForce
    exact ((measurable_norm.pow_const (s + 2)).inv).smul measurable_id
  have hmeasK : Measurable (fun p : Pos d => ‖rieszForce s (x - p)‖) :=
    (hmeasF.comp (measurable_const.sub measurable_id)).norm
  have hmeasG : Measurable (fun y : Phase d => rieszForce s (x - y.1)) :=
    hmeasF.comp (measurable_const.sub measurable_fst)
  have hmeasD : Measurable (fun y : Phase d => (ENNReal.ofReal (ρ y)).toReal) :=
    ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp hρ.measurable)
  -- domination of the indicator on Pos d
  have hf1 : Integrable (indicator (closedBall (0 : Pos d) Rp) (fun p : Pos d => ‖rieszForce s (x - p)‖))
      volume := by
    refine Integrable.mono' ((hconv.norm).const_mul (Rp + 1))
      ((hmeasK.indicator hKmeas).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ closedBall (0 : Pos d) Rp
    · rw [Set.indicator_of_mem ht, ContinuousLinearMap.lsmul_apply, norm_smul,
        Real.norm_of_nonneg (hψnn t), Real.norm_of_nonneg (by positivity)]
      have hψge : 1 - ‖t‖ / (Rp + 1) ≤ ψ t := le_max_right _ _
      have hk : (Rp + 1) * (1 - ‖t‖ / (Rp + 1)) = (Rp + 1) - ‖t‖ := by
        field_simp
      have hnt : ‖t‖ ≤ Rp := mem_closedBall_zero_iff.1 ht
      have h1 : 1 ≤ (Rp + 1) * ψ t := by
        nlinarith [mul_le_mul_of_nonneg_left hψge (by linarith : (0 : ℝ) ≤ Rp + 1)]
      have hF := norm_nonneg (rieszForce s (x - t))
      nlinarith [mul_le_mul_of_nonneg_right h1 hF]
    · rw [Set.indicator_of_notMem ht]
      have : 0 ≤ (Rp + 1) * ‖ψ t • rieszForce s (x - t)‖ :=
        mul_nonneg (by linarith) (norm_nonneg _)
      rw [norm_zero]
      exact this
  have hdom : Integrable (fun y : Phase d =>
      max C 0 * (indicator (closedBall (0 : Pos d) Rp) (fun p : Pos d => ‖rieszForce s (x - p)‖) y.1 *
        indicator (closedBall (0 : Pos d) Rp) (fun _ : Pos d => (1 : ℝ)) y.2)) volume := by
    have hf2 : Integrable (indicator (closedBall (0 : Pos d) Rp) (fun _ : Pos d => (1 : ℝ))) volume :=
      (integrable_indicator_iff hKmeas).2 (integrableOn_const (C := (1 : ℝ)) (hKc.measure_lt_top).ne)
    exact (hf1.mul_prod hf2).const_mul (max C 0)
  -- reduce to the weighted integrand
  refine (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp hρ.measurable) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
  refine Integrable.mono' hdom (hmeasD.smul hmeasG).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  by_cases hy : ρ y = 0
  · simp only [Function.comp_apply, hy, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul, norm_zero]
    exact mul_nonneg hM0nn (mul_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  · have hyS := hS y hy
    have hf1y : indicator (closedBall (0 : Pos d) Rp) (fun p : Pos d => ‖rieszForce s (x - p)‖) y.1 =
        ‖rieszForce s (x - y.1)‖ := Set.indicator_of_mem hyS.1 _
    have hf2y : indicator (closedBall (0 : Pos d) Rp) (fun _ : Pos d => (1 : ℝ)) y.2 = 1 :=
      Set.indicator_of_mem hyS.2 _
    rw [hf1y, hf2y, mul_one, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hle : (ENNReal.ofReal (ρ y)).toReal ≤ max C 0 := by
      rw [ENNReal.toReal_ofReal']
      exact max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM0 y)) hM0nn
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

end KineticRiesz.Impl.LaneJ.LemEst.Tor10a
