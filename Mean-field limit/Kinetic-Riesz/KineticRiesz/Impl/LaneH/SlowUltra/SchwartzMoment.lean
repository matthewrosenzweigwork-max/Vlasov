module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveStage
public import KineticRiesz.Impl.LaneH.SlowUltra.MomentDominated
public import KineticRiesz.Impl.LaneH.Packet.MomentId
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH.Packet
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

theorem schwartz_quadratic_dom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [μ.HasTemperateGrowth]
    (g : SchwartzMap E ℝ) (C : ℝ) : Integrable (fun z => C*(1+‖z‖^2)*‖g z‖) μ := by
  have h := (g.integrable (μ := μ)).norm.add (g.integrable_pow_mul μ 2)
  have he (z : E) : C*(1+‖z‖^2)*‖g z‖ = C*(‖g z‖ + ‖z‖^2*‖g z‖) := by ring
  simp_rw [he]
  exact h.const_mul C

theorem schwartz_mul_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [μ.HasTemperateGrowth]
    (g : SchwartzMap E ℝ) {f : E → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C*(1+‖z‖^2)) : Integrable (fun z => f z*g z) μ := by
  refine (schwartz_quadratic_dom g C).mono' (hf.mul g.continuous).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

theorem prod_coordinates_mul_le (z : Phase d) (i : Fin d) :
    |z.1 i*z.2 i| ≤ ‖z‖^2 := by
  rw [abs_mul,pow_two]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
  · exact ((PiLp.norm_apply_le z.1 i).trans (norm_fst_le z))
  · exact ((PiLp.norm_apply_le z.2 i).trans (norm_snd_le z))

theorem real_coordinate_sq_le (x : Pos d) (i : Fin d) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x i) _

theorem phase_poly_coordinates (G : SchwartzMap (Phase d) ℝ) (i : Fin d) :
    Integrable (fun z : Phase d => z.2 i^2 * G z) ∧
      Integrable (fun z : Phase d => (2*(z.1 i*z.2 i))*G z) := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have π := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine ⟨schwartz_mul_quadratic G ((π.comp continuous_snd).pow 2) (C := 1) ?_,
    schwartz_mul_quadratic G (continuous_const.mul ((π.comp continuous_fst).mul (π.comp continuous_snd)))
      (C := 2) ?_⟩
  · intro z
    rw [Real.norm_of_nonneg (sq_nonneg _),one_mul]
    have h := real_coordinate_sq_le z.2 i
    have h' := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
    linarith
  · intro z
    rw [norm_mul,Real.norm_eq_abs]
    norm_num
    have h := prod_coordinates_mul_le z i
    rw [abs_mul] at h
    change |z.1 i| * |z.2 i| ≤ _
    linarith

end KineticRiesz.Impl.LaneH.SlowUltra
