module

public import KineticRiesz.Impl.LaneD.PairDensity

/-!
# th:failure (i), Fi5 = I1-log, steps G4 (density) and G5 (Gibbs lower bound, R3)

Author: worker-D. Reviewer: worker-B. Route: PRD-55 Fi5 addendum, notes R1-R5.

* `exists_density_le` (G4, the N3 mechanism with an `ℝ≥0∞` density): a measure carried by a measurable
  set `S` of finite volume and bounded by `C • volume` is `volume.withDensity ρ` with `ρ ≤ C` everywhere and
  `ρ = 0` off `S`.
* `integrable_log_density` (**R3**): for such `ρ` (bounded, supported in finite volume), `log ρ` is
  integrable with respect to `volume.withDensity ρ`, so the Bochner integral in I1-log is the honest one.
* `gibbs` (G5): if moreover `volume.withDensity ρ` is a probability measure and `vol S ≤ V`, then
  `-log V ≤ ∫ log ρ d(volume.withDensity ρ)` (pointwise `y log y ≥ y - 1` at `y = ρ V`; no Jacobian
  lower bound).
* `volume_box_le`: `vol (closedBall 0 ε ×ˢ closedBall 0 R) ≤ ε^d (R^d ω² + 1)` in `Phase d`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairLogGibbs

open MeasureTheory Set Filter Metric Topology KineticRiesz
open scoped ENNReal

variable {d : ℕ}

/-- **G4.** Density of a measure dominated by `C • volume` and carried by `S` (finite volume). -/
theorem exists_density_le {ν : Measure (Phase d)} {S : Set (Phase d)} (hS : MeasurableSet S)
    (hSv : (volume : Measure (Phase d)) S ≠ ⊤) (hνS : ν Sᶜ = 0) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hν : ν ≤ C • (volume : Measure (Phase d))) :
    ∃ ρ : Phase d → ℝ≥0∞, Measurable ρ ∧ (∀ z, ρ z ≤ C) ∧ (∀ z, z ∉ S → ρ z = 0) ∧
      ν = (volume : Measure (Phase d)).withDensity ρ := by
  have hle : ∀ s, ν s ≤ C * volume s := fun s => by
    have := Measure.le_iff'.1 hν s
    rwa [Measure.smul_apply, smul_eq_mul] at this
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [← measure_add_measure_compl hS, hνS, add_zero]
    exact (hle S).trans_lt (ENNReal.mul_lt_top hC.lt_top hSv.lt_top)⟩
  have hac : ν ≪ volume := Measure.absolutelyContinuous_of_le_smul hν
  have hr_le : ν.rnDeriv volume ≤ᵐ[volume] fun _ => C :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ => by
        rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
        exact hle s
  have hr0 : ∀ᵐ z ∂(volume : Measure (Phase d)), z ∈ Sᶜ → ν.rnDeriv volume z = 0 := by
    have h1 : ∫⁻ z in Sᶜ, ν.rnDeriv volume z = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, hνS]
    rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _), Filter.EventuallyEq,
      ae_restrict_iff' hS.compl] at h1
    exact h1
  refine ⟨S.indicator fun z => min (ν.rnDeriv volume z) C, ?_, fun z => ?_,
    fun z hz => indicator_of_notMem hz _, ?_⟩
  · exact ((Measure.measurable_rnDeriv _ _).min measurable_const).indicator hS
  · by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact min_le_right _ _
    · rw [indicator_of_notMem hz]
      simp
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hr_le, hr0] with z hz1 hz2
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, min_eq_left hz1]
    · rw [indicator_of_notMem hz, hz2 hz]

/-! ### Elementary inequalities -/

theorem mul_log_ge {y : ℝ} (hy : 0 ≤ y) : y - 1 ≤ y * Real.log y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hy) hy.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hy.ne'] at h

theorem abs_mul_log_le {x : ℝ} (hx : 0 ≤ x) : |x * Real.log x| ≤ 1 + x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rcases le_total x 1 with h | h
  · have := Real.abs_log_mul_self_lt x hx h
    rw [mul_comm]
    nlinarith [sq_nonneg x]
  · have h1 : 0 ≤ Real.log x := Real.log_nonneg h
    have h2 := Real.log_le_sub_one_of_pos hx
    rw [abs_of_nonneg (mul_nonneg hx.le h1)]
    nlinarith

/-- Bounded functions supported in a set of finite volume are integrable. -/
theorem integrable_of_bdd_supp {f : Phase d → ℝ} (hf : AEStronglyMeasurable f volume)
    {S : Set (Phase d)} (hS : MeasurableSet S) (hSv : (volume : Measure (Phase d)) S ≠ ⊤) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (h0 : ∀ z, z ∉ S → f z = 0) : Integrable f volume := by
  have hI : Integrable (S.indicator fun _ => M) volume :=
    (integrableOn_const hSv).integrable_indicator hS
  refine hI.mono' hf (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, Real.norm_eq_abs]
    exact hM z
  · rw [indicator_of_notMem hz, h0 z hz, norm_zero]

/-- `ρ log ρ` is integrable for a bounded density supported in finite volume. -/
theorem integrable_mul_log {ρ : Phase d → ℝ≥0∞} (hρ : Measurable ρ) {S : Set (Phase d)}
    (hS : MeasurableSet S) (hSv : (volume : Measure (Phase d)) S ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    (hρM : ∀ z, ρ z ≤ ENNReal.ofReal M) (hρS : ∀ z, z ∉ S → ρ z = 0) :
    Integrable (fun z => (ρ z).toReal • Real.log (ρ z).toReal) volume := by
  refine integrable_of_bdd_supp (M := 1 + M ^ 2)
    (hρ.ennreal_toReal.smul hρ.ennreal_toReal.log).aestronglyMeasurable hS hSv (fun z => ?_)
    (fun z hz => by simp [hρS z hz])
  rw [smul_eq_mul]
  refine (abs_mul_log_le ENNReal.toReal_nonneg).trans ?_
  have h1 : (ρ z).toReal ≤ M := ENNReal.toReal_le_of_le_ofReal hM (hρM z)
  have h2 : 0 ≤ (ρ z).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **R3.** `log ρ` is integrable with respect to `volume.withDensity ρ` (bounded density supported in
finite volume): the Bochner integral of I1-log is not the zero of a non-integrable function. -/
theorem integrable_log_density {ρ : Phase d → ℝ≥0∞} (hρ : Measurable ρ) {S : Set (Phase d)}
    (hS : MeasurableSet S) (hSv : (volume : Measure (Phase d)) S ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    (hρM : ∀ z, ρ z ≤ ENNReal.ofReal M) (hρS : ∀ z, z ∉ S → ρ z = 0) :
    Integrable (fun z => Real.log (ρ z).toReal) ((volume : Measure (Phase d)).withDensity ρ) := by
  rw [integrable_withDensity_iff_integrable_smul' hρ
    (Eventually.of_forall fun z => (hρM z).trans_lt ENNReal.ofReal_lt_top)]
  exact integrable_mul_log hρ hS hSv hM hρM hρS

/-- **G5 (Gibbs).** `-log V ≤ ∫ log ρ dν` for a probability density `ρ ≤ M` vanishing off `S`,
`vol S ≤ V`. -/
theorem gibbs {ρ : Phase d → ℝ≥0∞} (hρ : Measurable ρ) {S : Set (Phase d)} (hS : MeasurableSet S)
    {V : ℝ} (hV : 0 < V) (hSV : (volume : Measure (Phase d)) S ≤ ENNReal.ofReal V) {M : ℝ}
    (hM : 0 ≤ M) (hρM : ∀ z, ρ z ≤ ENNReal.ofReal M) (hρS : ∀ z, z ∉ S → ρ z = 0)
    (h1 : (volume : Measure (Phase d)).withDensity ρ univ = 1) :
    -Real.log V ≤ ∫ z, Real.log (ρ z).toReal ∂((volume : Measure (Phase d)).withDensity ρ) := by
  have hSv : (volume : Measure (Phase d)) S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSV
  have hlt : ∀ᵐ z ∂(volume : Measure (Phase d)), ρ z < ⊤ :=
    Eventually.of_forall fun z => (hρM z).trans_lt ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hρ hlt]
  have hf0 : ∀ z, 0 ≤ (ρ z).toReal := fun z => ENNReal.toReal_nonneg
  have hfS : ∀ z, z ∉ S → (ρ z).toReal = 0 := fun z hz => by simp [hρS z hz]
  have hfi : Integrable (fun z => (ρ z).toReal) volume :=
    integrable_of_bdd_supp hρ.ennreal_toReal.aestronglyMeasurable hS hSv (M := M)
      (fun z => by rw [abs_of_nonneg (hf0 z)]; exact ENNReal.toReal_le_of_le_ofReal hM (hρM z)) hfS
  have hint1 : ∫ z, (ρ z).toReal = 1 := by
    rw [integral_toReal hρ.aemeasurable hlt]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1, ENNReal.toReal_one]
  have hgi : Integrable (S.indicator fun _ => V⁻¹) (volume : Measure (Phase d)) :=
    (integrableOn_const hSv).integrable_indicator hS
  have hint_g : ∫ z, S.indicator (fun _ => V⁻¹) z ∂(volume : Measure (Phase d)) =
      (volume : Measure (Phase d)).real S * V⁻¹ := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
  have hle : ∀ z, (ρ z).toReal * (1 - Real.log V) - S.indicator (fun _ => V⁻¹) z ≤
      (ρ z).toReal • Real.log (ρ z).toReal := by
    intro z
    rw [smul_eq_mul]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      rcases (hf0 z).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp only [zero_mul, zero_sub, Real.log_zero, mul_zero]
        exact neg_nonpos.2 (inv_pos.2 hV).le
      · have h := mul_log_ge (mul_nonneg (hf0 z) hV.le)
        rw [Real.log_mul hpos.ne' hV.ne'] at h
        have hV' : V * V⁻¹ = 1 := mul_inv_cancel₀ hV.ne'
        have key : ((ρ z).toReal * (1 - Real.log V) - V⁻¹) * V ≤
            (ρ z).toReal * Real.log (ρ z).toReal * V := by
          have : ((ρ z).toReal * (1 - Real.log V) - V⁻¹) * V =
              (ρ z).toReal * V - 1 - (ρ z).toReal * V * Real.log V := by
            rw [sub_mul, mul_comm V⁻¹ V, hV']
            ring
          rw [this]
          nlinarith
        exact le_of_mul_le_mul_right key hV
    · rw [indicator_of_notMem hz, hfS z hz]
      simp
  have hint : Integrable (fun z => (ρ z).toReal * (1 - Real.log V) -
      S.indicator (fun _ => V⁻¹) z) (volume : Measure (Phase d)) :=
    (hfi.mul_const (1 - Real.log V)).sub hgi
  have hmain := integral_mono hint (integrable_mul_log hρ hS hSv hM hρM hρS) hle
  rw [integral_sub (hfi.mul_const _) hgi, integral_mul_const, hint1, hint_g] at hmain
  have hSr : (volume : Measure (Phase d)).real S ≤ V :=
    ENNReal.toReal_le_of_le_ofReal hV.le hSV
  have h2 : (volume : Measure (Phase d)).real S * V⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hV).2 hSr
  linarith

/-- Volume of a position-velocity box. -/
theorem volume_box_le {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    (volume : Measure (Phase d)) (closedBall (0 : Pos d) ε ×ˢ closedBall (0 : Pos d) R) ≤
      ENNReal.ofReal (ε ^ d * (R ^ d *
        ((volume : Measure (Pos d)) (ball 0 1)).toReal ^ 2 + 1)) := by
  have hω : (volume : Measure (Pos d)) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  set ω := ((volume : Measure (Pos d)) (ball 0 1)).toReal with hωdef
  have hω' : (volume : Measure (Pos d)) (ball 0 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal hω).symm
  have h1 : 0 ≤ ε ^ d := pow_nonneg hε _
  have h2 : 0 ≤ R ^ d := pow_nonneg hR _
  have h3 : 0 ≤ ω := ENNReal.toReal_nonneg
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_closedBall _ _ hε,
    Measure.addHaar_closedBall _ _ hR, finrank_euclideanSpace_fin, hω',
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul (mul_nonneg h1 h3)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_nonneg h1 (mul_nonneg h2 (sq_nonneg ω))]

end KineticRiesz.Impl.LaneD.PairLogGibbs
