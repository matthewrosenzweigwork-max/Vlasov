module

public import KineticRiesz.LaneG.FailureUStatExch
public import KineticRiesz.Frozen.LaneH.InitEntropyCond
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Filter Topology KineticRiesz InformationTheory
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

/-- Total first-`k` projection, defaulted only at `N < k`, which does not affect any limit. -/
def projection {d : ℕ} (f₀ : Phase d → ℝ)
    (Q : (N : ℕ) → Measure (Config d N)) (k N : ℕ) : Measure (Config d k) :=
  if h : k ≤ N then margLE k h (Q N) else prodLaw f₀ k

theorem projection_of_le {d : ℕ} (f₀ : Phase d → ℝ)
    (Q : (N : ℕ) → Measure (Config d N)) {k N : ℕ} (h : k ≤ N) :
    projection f₀ Q k N = margLE k h (Q N) := by simp only [projection, dite_eq_left h]

theorem projection_add {d : ℕ} (f₀ : Phase d → ℝ)
    (Q : (N : ℕ) → Measure (Config d N)) (k n : ℕ) :
    projection f₀ Q k (k + n) = marg k n (Q (k + n)) := by
  rw [projection, dite_eq_left (Nat.le_add_right k n)]
  rfl

theorem probability_projection {d : ℕ} {f₀ : Phase d → ℝ}
    [IsProbabilityMeasure (densMeas f₀)] (Q : (N : ℕ) → Measure (Config d N))
    [∀ N, IsProbabilityMeasure (Q N)] (k N : ℕ) :
    IsProbabilityMeasure (projection f₀ Q k N) := by
  rw [projection]
  split
  · rw [margLE]
    infer_instance
  · rw [prodLaw]
    infer_instance

/-- Relative entropy of the manuscript's k-label marginals controls each bounded measurable test. -/
theorem tendsto_projected_test {d k : ℕ} {f₀ : Phase d → ℝ}
    [IsProbabilityMeasure (densMeas f₀)] (Q : (N : ℕ) → Measure (Config d N))
    [∀ N, IsProbabilityMeasure (Q N)] (hinit : KineticRiesz.LaneH.InitEntropyCond f₀ Q)
    (hk : 1 ≤ k) {g : Config d k → ℝ} (hgm : Measurable g)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, |g z| ≤ M) :
    Tendsto (fun N => ∫ z, g z ∂(projection f₀ Q k N)) atTop
      (𝓝 (∫ z, g z ∂(prodLaw f₀ k))) := by
  have hkl : Tendsto (fun N => klDiv (projection f₀ Q k N) (prodLaw f₀ k))
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat k]
    have hshift : (fun n => klDiv (projection f₀ Q k (n + k)) (prodLaw f₀ k)) =
        fun n => klDiv (marg k n (Q (k + n))) (prodLaw f₀ k) := by
      funext n
      exact congrArg (fun μ => klDiv μ (prodLaw f₀ k))
        ((congrArg (projection f₀ Q k) (Nat.add_comm n k)).trans
          (projection_add f₀ Q k n))
    rw [hshift]
    exact hinit k hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (M + 1)) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall : ∀ᶠ N in atTop,
      klDiv (projection f₀ Q k N) (prodLaw f₀ k) < ENNReal.ofReal (δ ^ 2 / 2) :=
    hkl.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with N hN
  have := probability_projection Q k N (f₀ := f₀)
  have : IsProbabilityMeasure (prodLaw f₀ k) := by rw [prodLaw]; infer_instance
  have h := abs_integral_sub_le_of_klDiv hgm hM (η := δ ^ 2 / 2)
    (by positivity) hN.le
  rw [show 2 * (δ ^ 2 / 2) = δ ^ 2 by ring, Real.sqrt_sq hδ.le] at h
  rw [Real.dist_eq]
  refine lt_of_le_of_lt h ?_
  have hh : M * δ < (M + 1) * δ :=
    mul_lt_mul_of_pos_right (by linarith) hδ
  have hval : (M + 1) * δ = ε / 2 := by
    rw [hδdef]
    field_simp
  linarith

/-- Domination by the untruncated nonnegative test, with no moment assumption on the approximating
measures. The limit law alone supplies the integrable dominating function. -/
theorem tendsto_integral_clip {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hgm : Measurable g) (hg : Integrable g μ) (hg0 : ∀ z, 0 ≤ g z) :
    Tendsto (fun j : ℕ => ∫ z, min (g z) (j : ℝ) ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · exact Eventually.of_forall fun j => (hgm.min measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun j => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 z) (Nat.cast_nonneg j))]
      exact min_le_left _ _
  · exact Eventually.of_forall fun z => by
      obtain ⟨J, hJ⟩ := exists_nat_ge (g z)
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop J] with j hj
      exact min_eq_left (hJ.trans (by exact_mod_cast hj))

/-- If the sum converges and each component has the correct lower limit, each component converges.
Only real estimates are used; no extended-real subtraction or unproved uniform integrability. -/
theorem tendsto_fst_of_energy_split {u v w : ℕ → ℝ} {a b : ℝ}
    (hw : Tendsto w atTop (𝓝 (a + b))) (heq : ∀ᶠ N in atTop, w N = u N + v N)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, a - ε < u N)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, b - ε < v N) :
    Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds] at hw ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [heq, hw _ hε3, hu _ hε3, hv _ hε3] with N hN h1 h2 h3
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

end KineticRiesz.Impl.LaneH.GibbsUltra
