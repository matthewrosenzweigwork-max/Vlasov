module

public import KineticRiesz.Frozen.LaneE.Hq
public import KineticRiesz.Frozen.LaneE.ToE
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Negative Sobolev point masses. See manuscript lines 3360–3366. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open FourierTransform TemperedDistribution
open scoped ENNReal NNReal Real
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d : ℕ} {q : ℝ}

def decay (q : ℝ) (ξ : PhaseE d) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (-q/2)

def wave (q : ℝ) (x ξ : PhaseE d) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * inner ℝ ξ x) * Complex.I) * decay q ξ

@[simp]
theorem wave_norm (x ξ : PhaseE d) :
    ‖wave q x ξ‖ = decay q ξ := by
  have h : 0 < decay q ξ := by unfold decay; positivity
  simp [wave, Complex.norm_exp, abs_of_pos h]

theorem wave_cont (q : ℝ) : Continuous fun p : PhaseE d × PhaseE d => wave q p.1 p.2 := by
  unfold wave decay
  refine Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp ?_)
  exact (continuous_const.add (continuous_snd.norm.pow 2)).rpow_const (fun p => Or.inl (by dsimp; positivity))

theorem decay_sq (hq : (d:ℝ) < q) : Integrable fun ξ : PhaseE d => (decay q ξ)^2 := by
  have h : (Module.finrank ℝ (PhaseE d) : ℝ) < 2*q := by
    simp only [PhaseE, finrank_euclideanSpace_fin, Nat.cast_add]
    linarith
  refine (integrable_rpow_neg_one_add_norm_sq h).congr ?_
  filter_upwards with ξ
  unfold decay
  rw [← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

theorem wave_memLp (hq : (d:ℝ) < q) (x : PhaseE d) : MemLp (wave q x) 2 := by
  have h := ((wave_cont (d := d) q).comp (continuous_const.prodMk continuous_id)
    : Continuous (fun ξ => wave q x ξ))
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    (by simpa using (decay_sq hq))

def point (hq : (d:ℝ) < q) (x : PhaseE d) : Hq d q :=
  BesselPotentialSpace.ofLp (-q) (𝓕⁻ ((wave_memLp hq x).toLp))

theorem point_distr (hq : (d:ℝ) < q) (x : PhaseE d) :
    (point hq x : 𝓢'(PhaseE d, ℂ)) = delta x := by
  rw [point, toDistr_ofLp,besselPotential_neg_apply_eq_iff]
  rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply,
    ← Lp.fourierInv_toTemperedDistribution_eq]
  congr 1
  ext1 φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply,TemperedDistribution.fourier_apply,
    delta_apply, SchwartzMap.fourier_coe, Real.fourier_eq', Lp.toTemperedDistribution_apply]
  have h : (fun ξ : PhaseE d => (decay q ξ : ℂ)).HasTemperateGrowth := by
    unfold decay
    fun_prop
  apply integral_congr_ae
  filter_upwards [(wave_memLp hq x).coeFn_toLp] with ξ hξ
  unfold decay at h
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply h]
  simp only [wave, decay, smul_eq_mul]
  ring

theorem l2_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact L2.inner_def u u

theorem point_fourier (hq : (d:ℝ) < q) (x : PhaseE d) :
    𝓕 (point hq x).toLp = (wave_memLp hq x).toLp := by
  simp [point]

theorem norm_point_eq (hq : (d:ℝ) < q) (x : PhaseE d) :
    ‖point hq x‖ ^ 2 = ∫ ξ : PhaseE d, (decay q ξ)^2 := by
  rw [← norm_fourier_toLp_eq, point_fourier, l2_sq]
  apply integral_congr_ae
  filter_upwards [(wave_memLp hq x).coeFn_toLp] with ξ hξ
  rw [hξ, wave_norm]

theorem dist_point_eq (hq : (d:ℝ) < q) (x y : PhaseE d) :
    dist (point hq x) (point hq y) ^ 2 = ∫ ξ, ‖wave q x ξ - wave q y ξ‖^2 := by
  rw [dist_eq_norm, ← norm_fourier_toLp_eq, toLp_sub, ← fourierₗ_apply (R := ℂ), map_sub,
    fourierₗ_apply, fourierₗ_apply, point_fourier, point_fourier, l2_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (wave_memLp hq x).toLp (wave_memLp hq y).toLp,
      (wave_memLp hq x).coeFn_toLp, (wave_memLp hq y).coeFn_toLp] with ξ he hξ hξ'
  rw [he, Pi.sub_apply, hξ,hξ']

theorem continuous_point (hq : (d:ℝ) < q) :
    Continuous (point hq) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h' : Tendsto (fun y => dist (point hq y) (point hq x) ^ 2) (𝓝 x) (𝓝 0) := by
    simp_rw [dist_point_eq]
    have hc (y : PhaseE d) : Continuous (wave q y) :=
      (wave_cont q).comp (continuous_const.prodMk continuous_id)
    have hf (ξ : PhaseE d) : Continuous (fun y => wave q y ξ) :=
      (wave_cont q).comp (continuous_id.prodMk continuous_const)
    rw [← integral_zero (α := PhaseE d) (μ := volume) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ : PhaseE d => 4 * decay q ξ ^ 2) ?_ ?_ ((decay_sq hq).const_mul 4) ?_
    · exact Eventually.of_forall fun y => (((hc y).sub (hc x)).norm.pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun y => Eventually.of_forall fun ξ => ?_
      have h := norm_sub_le (wave q y ξ) (wave q x ξ)
      rw [wave_norm, wave_norm] at h
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2) (by linarith [sq_nonneg (decay q ξ)])
    · refine Eventually.of_forall fun ξ => ?_
      simpa using ((((hf ξ).tendsto x).sub tendsto_const_nhds).norm.pow 2 :
        Tendsto _ (𝓝 x) (𝓝 (‖wave q x ξ - wave q x ξ‖ ^ 2)))
  simpa using h'.sqrt

#print axioms point_distr
#print axioms continuous_point
end KineticRiesz.Pro.Fluct
