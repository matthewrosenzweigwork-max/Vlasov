module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyJointWeak
public import Mathlib.Geometry.Manifold.SmoothApprox
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology
open scoped ContDiff BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A unit-valued smooth phase test detects any failure of narrow convergence.
Use uniform smooth approximation, without assuming tightness of the sequence. -/
theorem narrow_from_smooth_unit {μ : ℕ → Measure E} {ν : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      Tendsto (fun n => ∫ x, ψ x ∂(μ n)) atTop (𝓝 (∫ x, ψ x ∂ν)))
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hgf,_⟩ := f.continuous.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε/4)
    continuous_const (fun _ => by positivity)
  have hga : ContDiff ℝ ∞ g := hg
  have hgf' (x : E) : |g x-f x| ≤ ε/4 := by
    simpa only [Real.dist_eq] using (hgf x).le
  let C := ‖f‖ + ε/4 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hBound (x : E) : |g x| ≤ C := by
    have h0 := f.norm_coe_le_norm x
    have h1 := abs_add_le (g x-f x) (f x)
    rw [sub_add_cancel] at h1
    have h2 := hgf' x
    rw [Real.norm_eq_abs] at h0
    dsimp [C]; linarith
  let ψ := fun x => (g x+C)/(2*C)
  have hψ : ContDiff ℝ ∞ ψ := (hga.add contDiff_const).div_const _
  have hψ01 (x : E) : 0 ≤ ψ x ∧ ψ x ≤ 1 := by
    obtain ⟨hm,hp⟩ := abs_le.mp (hBound x)
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  have hG (x : E) : g x = 2*C*ψ x-C := by dsimp [ψ]; field_simp; ring
  have hψi (P : Measure E) [IsProbabilityMeasure P] : Integrable ψ P :=
    bounded_prob_integrable ⟨hψ.continuous.measurable,1,zero_le_one,fun x => by
      rw [abs_of_nonneg (hψ01 x).1]; exact (hψ01 x).2⟩ P
  have hgI (P : Measure E) [IsProbabilityMeasure P] : Integrable g P :=
    (integrable_const C).mono' hga.continuous.aestronglyMeasurable (by
      filter_upwards with x; simpa only [Real.norm_eq_abs] using hBound x)
  have he (P : Measure E) [IsProbabilityMeasure P] : (∫ x, g x ∂P) = 2*C*(∫ x, ψ x ∂P)-C := by
    simp_rw [hG]
    rw [integral_sub ((hψi P).const_mul _) (integrable_const _),integral_const_mul,integral_const]
    simp
  have hlimG : Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν)) := by
    simpa only [he] using ((h ψ hψ hψ01).const_mul (2*C)).sub tendsto_const_nhds
  have hE (P : Measure E) [IsProbabilityMeasure P] : |(∫ x, g x ∂P)-∫ x, f x ∂P| ≤ ε/4 := by
    rw [← integral_sub (hgI P) (f.integrable P)]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono ((hgI P).sub (f.integrable P)).abs (integrable_const _) hgf').trans_eq (by simp))
  filter_upwards [(Metric.tendsto_nhds.mp hlimG) (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hA := hE (μ n)
  have hB := hE ν
  let a := ∫ x, f x ∂μ n
  let b := ∫ x, g x ∂μ n
  let c := ∫ x, g x ∂ν
  let d := ∫ x, f x ∂ν
  change |a-d| < ε
  have hh : |a-d| ≤ |b-a|+|b-c|+|c-d| := by
    have h₁ := abs_add_le (a-b) (b-c)
    have h₂ := abs_add_le (a-c) (c-d)
    rw [sub_add_sub_cancel,abs_sub_comm a b] at h₁
    rw [sub_add_sub_cancel] at h₂
    linarith
  change |b-a| ≤ _ at hA
  change |c-d| ≤ _ at hB
  change |b-c| < _ at hn
  linarith

end KineticRiesz.Impl.LaneH.SlowUltra
