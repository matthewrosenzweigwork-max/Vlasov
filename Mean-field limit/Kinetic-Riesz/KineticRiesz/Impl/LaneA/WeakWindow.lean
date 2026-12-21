module
public import KineticRiesz.Impl.LaneA.WeakTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {H F : ℝ → ℝ} {T : ℝ}

def Window (H F : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn H (Icc 0 T) ∧
  ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ioo 0 T →
    IntegrableOn (fun t => deriv ζ t * H t + ζ t * F t) (Ioo 0 T) ∧
    (∫ t in Ioo (0 : ℝ) T, deriv ζ t * H t + ζ t * F t) = 0

theorem Window.sub {H' F' : ℝ → ℝ} (h : Window H F T) (h' : Window H' F' T) :
    Window (fun x => H x - H' x) (fun x => F x - F' x) T := by
  refine ⟨h.1.sub h'.1,?_⟩
  intro ζ hf hc hs
  obtain ⟨hl,hl'⟩ := h.2 ζ hf hc hs
  obtain ⟨hr,hr'⟩ := h'.2 ζ hf hc hs
  simp only [mul_sub,sub_add_sub_comm]
  exact ⟨hl.sub hr,by rw [integral_sub hl hr,hl',hr',sub_zero]⟩

theorem time_cutoff (hT : 0 < T) :
    ∃ χ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      tsupport (χ n) ⊆ Ioo 0 T) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ n in atTop, χ n t = 1 := by
  let δ (n : ℕ) := (T/4) * (1 / ((n:ℝ) + 1))
  have hp (n) : 0 < δ n := by unfold δ;positivity
  have hu (n) : δ n ≤ T/4 := by
    conv_rhs => rw [← mul_one (T/4)]
    exact mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by simp) (by positivity)) (by positivity)
  let χ (n : ℕ) : ContDiffBump (T/2) :=
    ⟨T/2 - δ n,T/2 - δ n/2,by linarith [hu n],by linarith [hp n]⟩
  refine ⟨fun n => χ n,fun n => ⟨(χ n).contDiff,(χ n).hasCompactSupport,?_⟩,?_⟩
  · rw [(χ n).tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -(T / 2 - δ n / 2) ≤ x - T / 2 ∧ x - T / 2 ≤ T / 2 - δ n / 2 at hx
    constructor <;> linarith [hp n]
  · intro x hx
    have hlim : Tendsto δ atTop (𝓝 0) := by
      simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T/4))
    filter_upwards [hlim.eventually_lt_const hx.1,hlim.eventually_lt_const (sub_pos.mpr hx.2)]
      with n h1 h2
    apply (χ n).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(T / 2 - δ n) ≤ x - T / 2 ∧ x - T / 2 ≤ T / 2 - δ n
    constructor <;> linarith

theorem Window.measurable (hT : 0 < T) (h : Window H F T) :
    AEStronglyMeasurable F (volume.restrict (Ioo 0 T)) := by
  obtain ⟨χ,hχ,hlim⟩ := time_cutoff hT
  apply aestronglyMeasurable_of_tendsto_ae (f := fun n t => χ n t * F t) (u := atTop)
  · intro n
    obtain ⟨hc,hcp,hs⟩ := hχ n
    have hi := (h.2 (χ n) hc hcp hs).1
    have hj := (((hc.continuous_deriv (by simp)).continuousOn.mul h.1).integrableOn_Icc
        (μ := volume)).mono_set Ioo_subset_Icc_self
    convert (hi.sub hj).aestronglyMeasurable using 1
    ext x
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim t ht] with n hn
    simp [hn]

theorem Window.rate_integrable (hT : 0 < T) (h : Window H F T) {K : ℝ → ℝ}
    (hi : IntegrableOn K (Ioo 0 T)) (hk : ∀ᵐ t ∂volume.restrict (Ioo 0 T), |F t| ≤ K t) :
    IntegrableOn F (Ioo 0 T) :=
  (show Integrable K (volume.restrict (Ioo 0 T)) from hi).mono' (h.measurable hT) hk

theorem Window.increment (hT : 0 ≤ T) (h : Window H F T)
    (hi : IntegrableOn F (Ioo 0 T)) {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    H y - H x = ∫ t in x..y, F t := by
  have hf : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo (f := F) (b := T) (by finiteness)).mpr hi)
  have hw := weak_integral hT h.1 hi (fun ζ hζ hc hs => (h.2 ζ hζ hc hs).2)
  have h1 := hf.mono_set (show [[(0 : ℝ),x]] ⊆ [[(0 : ℝ),T]] from
    uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have h2 := hf.mono_set (show [[x,y]] ⊆ [[(0 : ℝ),T]] from
    uIcc_subset_uIcc (by rwa [uIcc_of_le hT]) (by rwa [uIcc_of_le hT]))
  rw [hw y hy,hw x hx,← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

theorem Window.bound (hT : 0 ≤ T) (h : Window H F T) (hi : IntegrableOn F (Ioo 0 T))
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x ≤ y)
    {K : ℝ → ℝ} (hk : IntegrableOn K (Ioo 0 T))
    (hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Icc x y → F t ≤ K t) :
    H y - H x ≤ ∫ t in x..y, K t := by
  rw [h.increment hT hi hx hy]
  have hf (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo 0 T)) : IntervalIntegrable f volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hf.mono_set (Ioo_subset_Ioo hx.1 hy.2)
  apply intervalIntegral.integral_mono_ae_restrict hxy (hf F hi) (hf K hk)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_mono
    (Measure.restrict_mono (Ioo_subset_Ioo hx.1 hy.2) le_rfl) hb] with t ht hh
  exact hh (Ioo_subset_Icc_self ht)

end KineticRiesz.Impl.LaneA.WeakEnvelope
