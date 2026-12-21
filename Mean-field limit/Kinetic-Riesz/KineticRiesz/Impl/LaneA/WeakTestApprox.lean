module

public import KineticRiesz.Impl.LaneA.WeakEuler
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Approximate bounded logarithmic tests by compact smooth tests without
increasing their modulus or losing the interval [0,1]. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped Convolution
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {a b : ℝ} {φ : X → ℝ}

def clip (a b R : ℝ) (φ : X → ℝ) (x : X) := min (φ x) (lc a b R (min ‖x‖ R))

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem clip_test (ha : 0 ≤ a) (hb : 0 ≤ b) (R : ℝ) (h : Test (lc a b) φ) :
    Test (lc a b) (clip a b R φ) := by
  refine ⟨fun x => le_min (h.pos _) (lc_pos ha hb _ _),
    fun x => (min_le_left _ _).trans (h.ub x),?_⟩
  intro x y
  have hc := lc_cost (X := ℝ) ha hb
  have h1 : dist (min ‖x‖ R) (min ‖y‖ R) ≤ dist x y := by
    rw [Real.dist_eq]
    apply (abs_min_sub_min_le_max ‖x‖ R ‖y‖ R).trans
    simp only [sub_self, abs_zero]
    exact max_le (by rw [dist_eq_norm_sub]; exact abs_norm_sub_norm_le _ _) dist_nonneg
  have h2 : lc a b (min ‖y‖ R) (min ‖x‖ R) ≤ lc a b x y := by
    rw [hc.symm]
    unfold lc
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h1 hb) _)) ha)
  have h3 := hc.triangle R (min ‖y‖ R) (min ‖x‖ R)
  unfold clip
  by_cases hy : φ y ≤ lc a b R (min ‖y‖ R)
  · rw [min_eq_left hy]
    linarith [min_le_left (φ x) (lc a b R (min ‖x‖ R)),h.diff x y]
  · rw [min_eq_right (not_le.mp hy).le]
    have hu := min_le_right (φ x) (lc a b R (min ‖x‖ R))
    linarith

theorem clip_compact (ha : 0 ≤ a) (hb : 0 ≤ b) (R : ℝ) (h : Test (lc a b) φ) :
    HasCompactSupport (clip a b R φ) := by
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,?_⟩
  intro x hx
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  rw [clip,min_eq_right hx.le,(lc_cost ha hb).refl,min_eq_right (h.pos _)]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem clip_exact (ha : 0 < a) (hb : 0 < b) (R : ℝ) (h : Test (lc a b) φ)
    (x : X) (hx : ‖x‖ ≤ R) : clip a b (R + Real.exp (1/a) / b) φ x = φ x := by
  have hu : ‖x‖ ≤ R + Real.exp (1/a)/b := hx.trans (le_add_of_nonneg_right (by positivity))
  rw [clip,min_eq_left hu]
  apply min_eq_left
  apply le_min (h.ub _)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu)]
  apply (h.ub x).trans
  rw [← div_le_iff₀' ha,← Real.exp_le_exp,Real.exp_log (by positivity)]
  have hR : Real.exp (1/a) = b * (Real.exp (1/a) / b) := by field_simp
  linarith [mul_le_mul_of_nonneg_left hx hb.le]

variable [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem kernel {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : X → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k ∧ HasCompactSupport k ∧
    (∀ x, 0 ≤ k x) ∧ (∫ x, k x) = 1 ∧ ∀ x, k x ≠ 0 → ‖x‖ < δ := by
  obtain ⟨f,hs,hc,hf,hr,h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (0 : X) hδ)
  have hp (x : X) : 0 ≤ f x := (hr (mem_range_self x)).1
  have hi : 0 < ∫ x, f x :=
    hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hp (by rw [h0];norm_num)
  refine ⟨fun x => (∫ x, f x)⁻¹ * f x,contDiff_const.mul hf,
    hc.mul_left (f := fun _ => (∫ x, f x)⁻¹),fun x => mul_nonneg (inv_nonneg.mpr hi.le) (hp x),?_,?_⟩
  · rw [integral_const_mul,inv_mul_cancel₀ hi.ne']
  · intro x hx
    have hh : f x ≠ 0 := right_ne_zero_of_mul hx
    have hr := hs (subset_tsupport f hh)
    simpa using hr

theorem smooth_compact (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hφ : Test (lc a b) φ) (hcomp : HasCompactSupport φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : X → ℝ, Test (lc a b) ψ ∧ HasCompactSupport ψ ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      ∀ x, dist (ψ x) (φ x) ≤ (a*b) * δ := by
  obtain ⟨k,hk,hc,hp,hm,hs⟩ := kernel (X := X) hδ
  have hcon := (lc_test_lip ha hb hφ).continuous
  let ψ : X → ℝ := k ⋆[lsmul ℝ ℝ, volume] φ
  have hkint : Integrable k := integrable_of_integral_eq_one hm
  have hi (x : X) : Integrable (fun t => k t * φ (x-t)) :=
    (hk.continuous.mul (hcon.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun t => φ (x-t)))
  refine ⟨ψ,⟨?_,?_,?_⟩,hc.convolution _ hcomp,
    hc.contDiff_convolution_left _ hk hcon.locallyIntegrable,?_⟩
  · intro x
    exact integral_nonneg (f := fun t => k t * φ (x-t)) fun t => mul_nonneg (hp t) (hφ.pos _)
  · intro x
    rw [← hm]
    exact integral_mono (hi x) hkint fun t => mul_le_of_le_one_right (hp t) (hφ.ub _)
  · intro x y
    change (∫ t, k t * φ (x-t)) - (∫ t, k t * φ (y-t)) ≤ _
    rw [← integral_sub (hi x) (hi y)]
    have H := hkint.mul_const (lc a b x y)
    apply le_trans (integral_mono ((hi x).sub (hi y)) H ?_)
    · rw [integral_mul_const,hm,one_mul]
    · intro t
      change k t * φ (x-t) - k t * φ (y-t) ≤ k t * lc a b x y
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hp t)
      refine (hφ.diff _ _).trans_eq ?_
      unfold lc
      rw [dist_sub_right]
  · intro x
    apply MeasureTheory.dist_convolution_le (R := δ) (by positivity) _ hp hm
      hcon.aestronglyMeasurable
    · intro y hy
      apply ((lc_test_lip ha hb hφ).dist_le_mul y x).trans
      exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le (mul_nonneg ha hb)
    · intro y hy
      rw [Metric.mem_ball,dist_zero_right]
      exact hs y hy

theorem smooth_approx (ha : 0 < a) (hb : 0 < b) (h : Test (lc a b) φ) :
    ∃ ψ : ℕ → X → ℝ, (∀ n, Test (lc a b) (ψ n) ∧ HasCompactSupport (ψ n) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n)) ∧
      ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
  let R (n : ℕ) := (n : ℝ) + Real.exp (1/a) / b
  let δ (n : ℕ) := (1 : ℝ) / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  choose ψ hp hc hd he using fun n => smooth_compact ha.le hb.le (clip_test ha.le hb.le (R n) h)
    (clip_compact ha.le hb.le (R n) h) (hδ n)
  refine ⟨ψ,fun n => ⟨hp n,hc n,hd n⟩,fun x => ?_⟩
  have hq : Tendsto (fun n => (a*b) * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := a*b)).mul
      (show Tendsto δ atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hq.eventually_lt_const hε,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖x‖)] with n hn hl
  have hx := he n x
  rw [show clip a b (R n) φ x = φ x from clip_exact ha hb _ h x hl] at hx
  exact lt_of_le_of_lt hx hn

theorem extend_comparison (ha : 0 < a) (hb : 0 ≤ b) {C : ℝ}
    (μ ν ρ σ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] (F : X → X) (hF : Continuous F)
    (h : ∀ ψ : X → ℝ, Test (lc a b) ψ → HasCompactSupport ψ →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ((∫ x, ψ x ∂μ) - ∫ x, ψ x ∂ν) - ((∫ x, ψ (F x) ∂ρ) - ∫ x, ψ (F x) ∂σ) ≤ C)
    (hφ : Test (lc a b) φ) :
    ((∫ x, φ x ∂μ) - ∫ x, φ x ∂ν) - ((∫ x, φ (F x) ∂ρ) - ∫ x, φ (F x) ∂σ) ≤ C := by
  rcases eq_or_lt_of_le hb with he | hb'
  · subst b
    have hz : Test (lc a 0) (fun _ : X => (0:ℝ)) :=
      ⟨fun _ => le_rfl,fun _ => zero_le_one,fun x y => by simp [lc]⟩
    have ho : 0 ≤ C := by
      simpa using h _ hz
        (exists_compact_iff_hasCompactSupport.mp ⟨∅,isCompact_empty,fun _ _ => rfl⟩) contDiff_const
    have hconst : φ = fun _ => φ 0 := by
      ext x
      have hx := hφ.diff x 0
      have hy := hφ.diff 0 x
      simp only [lc,zero_mul,add_zero,Real.log_one,mul_zero] at hx hy
      linarith [min_le_right (1 : ℝ) 0]
    rw [hconst]
    simpa using ho
  obtain ⟨ψ,hψ,hlim⟩ := smooth_approx ha hb' hφ
  have lim (η : Measure X) [IsProbabilityMeasure η] (U : X → X) (hu : Continuous U) :
      Tendsto (fun n => ∫ x, ψ n (U x) ∂η) atTop (𝓝 (∫ x, φ (U x) ∂η)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hψ n).2.2.continuous.comp hu).aestronglyMeasurable)
      (integrable_const _) ?_ (ae_of_all _ fun x => hlim (U x))
    intro n
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg ((hψ n).1.pos _)]
      exact (hψ n).1.ub _
  apply le_of_tendsto (((lim μ id continuous_id).sub (lim ν id continuous_id)).sub
    ((lim ρ F hF).sub (lim σ F hF)))
  exact Eventually.of_forall fun n => h _ (hψ n).1 (hψ n).2.1 (hψ n).2.2

end KineticRiesz.Impl.LaneA.WeakEnvelope
