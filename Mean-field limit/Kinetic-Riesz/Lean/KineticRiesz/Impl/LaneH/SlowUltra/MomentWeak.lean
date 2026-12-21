module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyJointWeak
public import Mathlib.Analysis.Normed.Module.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def clipReal (H x : ℝ) : ℝ := max (-H) (min H x)

theorem clipReal_abs_le {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |clipReal H x| ≤ H := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hH) (min_le_left _ _)⟩

theorem clipReal_eq {H x : ℝ} (hx : |x| ≤ H) : clipReal H x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  unfold clipReal
  rw [min_eq_right h₂,max_eq_right h₁]

theorem clipReal_error {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |x-clipReal H x| ≤ |x| := by
  by_cases he : |x| ≤ H
  · rw [clipReal_eq he,sub_self,abs_zero]
    exact abs_nonneg _
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at he ⊢
      unfold clipReal
      have h : H ≤ x := le_of_lt (lt_of_not_ge he)
      rw [min_eq_left h,max_eq_right (neg_le_self hH),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_nonpos hx] at he
      unfold clipReal
      have h : x ≤ -H := by linarith [lt_of_not_ge he]
      rw [min_eq_right (h.trans (neg_le_self hH)),max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos hx]
      linarith

def clipBCF (g : E → ℝ) (hg : Continuous g) {H : ℝ} (hH : 0 ≤ H) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => clipReal H (g x), continuous_const.max (continuous_const.min hg)⟩ (2*H) (fun x y => by
      change dist (clipReal H (g x)) (clipReal H (g y)) ≤ 2*H
      rw [Real.dist_eq]
      linarith [abs_sub (clipReal H (g x)) (clipReal H (g y)),clipReal_abs_le hH (g x),clipReal_abs_le hH (g y)])

theorem linearGrowth_integrable (μ : Measure E) [IsProbabilityMeasure μ] {g : E → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hg : Continuous g) (hG : ∀ x, |g x| ≤ C*(1+‖x‖))
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) : Integrable g μ := by
  refine ((integrable_const (μ := μ) (2:ℝ)).add h₂ |>.const_mul C).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (hG x).trans (mul_le_mul_of_nonneg_left (by change 1+‖x‖ ≤ 2+‖x‖^2; nlinarith [sq_nonneg (‖x‖-1)]) hC)

theorem clipBCF_uniform_integral_error (μ : Measure E) [IsProbabilityMeasure μ] {g : E → ℝ}
    {C R M : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hg : Continuous g)
    (hG : ∀ x, |g x| ≤ C*(1+‖x‖)) (h₂ : Integrable (fun x : E => ‖x‖^2) μ)
    (hM : (∫ x, ‖x‖^2 ∂μ) ≤ M) :
    |(∫ x, g x ∂μ) - ∫ x, clipBCF g hg (mul_nonneg hC (by linarith : 0 ≤ 1+R)) x ∂μ|
      ≤ (2*C/R)*M := by
  have hp : 0 < R := by linarith
  let H := C*(1+R)
  have hH : 0 ≤ H := mul_nonneg hC (by linarith)
  let F := clipBCF g hg hH
  change |(∫ x, g x ∂μ) - ∫ x, F x ∂μ| ≤ _
  rw [← integral_sub (linearGrowth_integrable μ hC hg hG h₂) (F.integrable μ)]
  refine abs_integral_le_integral_abs.trans ?_
  have hgF := (linearGrowth_integrable μ hC hg hG h₂).sub (F.integrable μ)
  have hP (x : E) : |g x - F x| ≤ (2*C/R)*‖x‖^2 := by
    change |g x-clipReal H (g x)| ≤ _
    by_cases hx : ‖x‖ ≤ R
    · have hA : |g x| ≤ H := (hG x).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
      rw [clipReal_eq hA,sub_self,abs_zero]
      positivity
    · have hx' : R ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
      calc
        _ ≤ |g x| := clipReal_error hH _
        _ ≤ C*(1+‖x‖) := hG _
        _ ≤ C*(2*‖x‖) := mul_le_mul_of_nonneg_left (by linarith) hC
        _ ≤ _ := by
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ hp).2
          calc
            _ ≤ C*(2*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_left hx' (by positivity)
            _ = _ := by ring
  have hJ := integral_mono hgF.abs (h₂.const_mul (2*C/R)) hP
  rw [integral_const_mul] at hJ
  exact hJ.trans (mul_le_mul_of_nonneg_left hM (by positivity))

/-- Narrow convergence plus a uniform quadratic moment controls exactly the
linear-growth logarithmic tests used by the positive-packet entropy argument. -/
theorem narrow_linearGrowth {μ : ℕ → Measure E} {ν : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hWeak : ∀ F : E →ᵇ ℝ, Tendsto (fun n => ∫ x, F x ∂(μ n)) atTop (𝓝 (∫ x, F x ∂ν)))
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) {g : E → ℝ} (hg : Continuous g)
    (hG : ∀ x, |g x| ≤ C*(1+‖x‖))
    (hμI : ∀ n, Integrable (fun x : E => ‖x‖^2) (μ n))
    (hνI : Integrable (fun x : E => ‖x‖^2) ν)
    (hμ : ∀ n, (∫ x, ‖x‖^2 ∂(μ n)) ≤ M)
    (hν : (∫ x, ‖x‖^2 ∂ν) ≤ M) :
    Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := max 1 (12*C*M/ε+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hp : 0 < R := by linarith
  have hR' : 12*C*M/ε+1 ≤ R := le_max_right _ _
  have hb : (2*C/R)*M < ε/3 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    have h' : 12*C*M + ε ≤ R*ε := by
      have h := mul_le_mul_of_nonneg_right hR' hε.le
      calc
        _ = (12*C*M/ε+1)*ε := by field_simp
        _ ≤ _ := h
    nlinarith [mul_nonneg hC hM]
  let F := clipBCF g hg (H := C*(1+R)) (mul_nonneg hC (by linarith))
  filter_upwards [(Metric.tendsto_nhds.mp (hWeak F)) (ε/3) (by positivity)] with n hn
  have hL := clipBCF_uniform_integral_error (μ n) hC hR hg hG (hμI n) (hμ n)
  have hU := clipBCF_uniform_integral_error ν hC hR hg hG hνI hν
  rw [Real.dist_eq] at hn ⊢
  calc
    _ ≤ |(∫ x, g x ∂(μ n)) - ∫ x, F x ∂(μ n)| +
        |(∫ x, F x ∂(μ n)) - ∫ x, F x ∂ν| +
        |(∫ x, g x ∂ν) - ∫ x, F x ∂ν| := by
      have h := abs_add_le ((∫ x, g x ∂(μ n)) - ∫ x, F x ∂(μ n))
        ((∫ x, F x ∂(μ n)) - ∫ x, F x ∂ν)
      have h' := abs_sub ((∫ x, g x ∂(μ n)) - ∫ x, F x ∂ν)
        ((∫ x, g x ∂ν) - ∫ x, F x ∂ν)
      simp only [sub_add_sub_cancel] at h
      simp only [sub_sub_sub_cancel_right] at h'
      linarith
    _ < ε := by
      change _ ≤ (2*C/R)*M at hL hU
      linarith

end KineticRiesz.Impl.LaneH.SlowUltra
