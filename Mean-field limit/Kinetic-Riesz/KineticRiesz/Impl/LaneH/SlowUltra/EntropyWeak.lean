module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyMeasurable
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Filter Topology Set InformationTheory
open scoped ENNReal BoundedContinuousFunction

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]

theorem boundedContinuous_test (f : α →ᵇ ℝ) : IsBoundedTest (f : α → ℝ) :=
  ⟨f.continuous.measurable,‖f‖,norm_nonneg _, fun x => by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩

/-- Upper clipping does not increase the exponential Lipschitz constant. -/
theorem exp_diff_le_of_le {M x y : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    ‖Real.exp x - Real.exp y‖ ≤ Real.exp M * ‖x - y‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Iic M)
    (fun t _ => Real.differentiable_exp t) _ (convex_Iic M) hy hx
  intro z hz
  rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 hz

omit [TopologicalSpace α] [OpensMeasurableSpace α] in
theorem bounded_integrable {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : IsBoundedTest f) :
    Integrable f μ ∧ Integrable (fun x => Real.exp (f x)) μ := by
  obtain ⟨hm,M,_hM,h⟩ := hf
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using h x), Integrable.of_bound
    (Real.continuous_exp.measurable.comp hm).aestronglyMeasurable (Real.exp M) (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (h x))

/-- Simultaneous L¹ approximation in both laws supplies bounded continuous tests
for the variational formula. No common uniform density bound is assumed. -/
theorem exists_continuous_score_approx (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [(μ + ν).WeaklyRegular] [NormalSpace α] [BorelSpace α] {f : α → ℝ} (hf : IsBoundedTest f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α →ᵇ ℝ, entropyScore μ ν f - ε ≤ entropyScore μ ν g := by
  obtain ⟨fm,M,hM,hfM⟩ := hf
  have hf' : IsBoundedTest f := ⟨fm,M,hM,hfM⟩
  let δ := ε / (1 + Real.exp M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨u,hu,_⟩ := (bounded_integrable (μ := μ + ν) hf').1.exists_boundedContinuous_integral_sub_le hδ
  let g0 := fun x => max (-M) (min M (u x))
  have hgL (x : α) : -M ≤ g0 x := le_max_left _ _
  have hgU (x : α) : g0 x ≤ M := max_le (by linarith) (min_le_left _ _)
  let g : α →ᵇ ℝ := ⟨⟨g0, continuous_const.max (continuous_const.min u.continuous)⟩,
    ⟨2 * M, fun x y => by
      change dist (g0 x) (g0 y) ≤ 2 * M
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hgL x,hgL y,hgU x,hgU y]⟩⟩
  have negabs (a : ℝ) : -|a| ≤ a := by linarith [neg_le_abs a]
  have hclip (x : α) : ‖f x - g x‖ ≤ ‖f x - u x‖ := by
    obtain ⟨hl,hu⟩ := abs_le.1 (hfM x)
    change ‖f x - g0 x‖ ≤ ‖f x - u x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    dsimp only [g0]
    rcases le_or_gt (u x) (-M) with hlow | hlow
    · rw [min_eq_right (by linarith), max_eq_left hlow]
      constructor <;> linarith [le_abs_self (f x - u x), negabs (f x - u x)]
    · rcases le_or_gt M (u x) with hhigh | hhigh
      · rw [min_eq_left hhigh, max_eq_right (by linarith)]
        constructor <;> linarith [le_abs_self (f x - u x), negabs (f x - u x)]
      · rw [min_eq_right hhigh.le, max_eq_right hlow.le]
        exact ⟨negabs _,le_abs_self _⟩
  have hμadd : μ ≤ μ + ν := Measure.le_add_right le_rfl
  have hνadd : ν ≤ μ + ν := Measure.le_add_left le_rfl
  have hInt (ξ : Measure α) [IsFiniteMeasure ξ] : Integrable (fun x => ‖f x - g x‖) ξ :=
    ((bounded_integrable (μ := ξ) hf').1.sub (bounded_integrable (μ := ξ) (boundedContinuous_test g)).1).norm
  have hIntu : Integrable (fun x => ‖f x - u x‖) (μ + ν) :=
    ((bounded_integrable (μ := μ + ν) hf').1.sub
      (bounded_integrable (μ := μ + ν) (boundedContinuous_test u)).1).norm
  have hclose : (∫ x, ‖f x - g x‖ ∂(μ + ν)) ≤ δ :=
    (integral_mono (hInt (μ + ν)) hIntu hclip).trans hu
  have hμ : (∫ x, ‖f x - g x‖ ∂μ) ≤ δ :=
    (integral_mono_measure hμadd (ae_of_all _ fun _ => norm_nonneg _) (hInt (μ + ν))).trans hclose
  have hν : (∫ x, ‖f x - g x‖ ∂ν) ≤ δ :=
    (integral_mono_measure hνadd (ae_of_all _ fun _ => norm_nonneg _) (hInt (μ + ν))).trans hclose
  have h1 := norm_integral_le_integral_norm (μ := μ) (fun x => f x - g x)
  rw [integral_sub (bounded_integrable (μ := μ) hf').1
    (bounded_integrable (μ := μ) (boundedContinuous_test g)).1,Real.norm_eq_abs] at h1
  have h2 := norm_integral_le_integral_norm (μ := ν) (fun x => Real.exp (f x) - Real.exp (g x))
  rw [integral_sub (bounded_integrable (μ := ν) hf').2
    (bounded_integrable (μ := ν) (boundedContinuous_test g)).2,Real.norm_eq_abs] at h2
  have h2' : (∫ x, ‖Real.exp (f x) - Real.exp (g x)‖ ∂ν) ≤ Real.exp M * δ := by
    refine (integral_mono (((bounded_integrable (μ := ν) hf').2.sub
      (bounded_integrable (μ := ν) (boundedContinuous_test g)).2).norm)
      ((hInt ν).const_mul (Real.exp M)) (fun x => ?_)).trans ?_
    · exact exp_diff_le_of_le ((le_abs_self _).trans (hfM x)) (hgU x)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hν (Real.exp_pos _).le
  have hδeq : δ * (1 + Real.exp M) = ε := by
    dsimp [δ]; field_simp
  refine ⟨g,?_⟩
  unfold entropyScore
  have h1' := (le_abs_self _).trans (h1.trans hμ)
  have h2'' := (negabs _).trans' (neg_le_neg (h2.trans h2'))
  nlinarith

/-- Relative entropy is the supremum of the actual bounded continuous
variational tests, for changing laws on a common space. -/
theorem klDiv_eq_iSup_boundedContinuous (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [(μ + ν).WeaklyRegular] [NormalSpace α] [BorelSpace α] :
    klDiv μ ν = ⨆ g : α →ᵇ ℝ, ENNReal.ofReal (entropyScore μ ν g) := by
  refine le_antisymm ?_ (iSup_le fun g => score_le_klDiv (boundedContinuous_test g))
  rw [klDiv_eq_iSup_measurable]
  apply iSup_le
  intro f
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun ε : ℝ => entropyScore μ ν f - ε) (𝓝[>] (0 : ℝ)) (𝓝 (entropyScore μ ν f)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := entropyScore μ ν f)).sub hid
  apply le_of_tendsto (ENNReal.tendsto_ofReal hh)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg⟩ := exists_continuous_score_approx μ ν f.2 hε
  exact (ENNReal.ofReal_le_ofReal hg).trans (le_iSup (fun g : α →ᵇ ℝ =>
    ENNReal.ofReal (entropyScore μ ν g)) g)

end KineticRiesz.Impl.LaneH.SlowUltra
