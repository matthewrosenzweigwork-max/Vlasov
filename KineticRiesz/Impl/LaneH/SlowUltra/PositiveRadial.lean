module
public import KineticRiesz.Impl.LaneH.Clouds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open scoped ContDiff
variable {d : ℕ}

def expTail (x : ℝ) : ℝ := Real.smoothTransition x * Real.exp ((-1) * x)

theorem expTail_smooth : ContDiff ℝ ∞ expTail := by
  unfold expTail
  fun_prop

/-- A Schwartz extension of the real exponential tail, equal to the exact
unmodified exponential for every argument the positive radial branch uses. -/
def expTailSchwartz : SchwartzMap ℝ ℝ where
  toFun := expTail
  smooth' := expTail_smooth
  decay' := by
    intro k n
    obtain ⟨R,hR⟩ := eventually_atTop.1
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).eventually (Iio_mem_nhds (zero_lt_one' ℝ)))
    let R' := max 1 R
    have hR' : 0 ≤ R' := zero_le_one.trans (le_max_left _ _)
    have hc : Continuous (fun x : ℝ => ‖x‖^k * ‖iteratedFDeriv ℝ n expTail x‖) :=
      (continuous_norm.pow k).mul (expTail_smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR') hc.continuousOn
    refine ⟨max (‖z‖^k * ‖iteratedFDeriv ℝ n expTail z‖) 1,fun x => ?_⟩
    by_cases h₀ : x < 0
    · have he : expTail =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
        filter_upwards [Iio_mem_nhds h₀] with y hy
        change y < 0 at hy
        simp [expTail,Real.smoothTransition.zero_of_nonpos hy.le]
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      simp
    by_cases h₁ : R' < x
    · have h1x : (1:ℝ) < x := (le_max_left _ _).trans_lt h₁
      have he : expTail =ᶠ[𝓝 x] fun y => Real.exp ((-1)*y) := by
        filter_upwards [Ioi_mem_nhds h1x] with y hy
        change 1 < y at hy
        simp [expTail,Real.smoothTransition.one_of_one_le hy.le]
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_exp_const_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, neg_one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs, abs_of_nonneg (not_lt.mp h₀)]
      exact (hR x ((le_max_right _ _).trans h₁.le)).le.trans (le_max_right _ _)
    · exact (hz ⟨not_lt.mp h₀,not_lt.mp h₁⟩).trans (le_max_left _ _)

theorem positiveRadial_raw_schwartz :
    ∃ F : SchwartzMap (Pos d) ℝ, ⇑F = fun x => Real.exp (-Real.sqrt (1+‖x‖^2)) := by
  let j := fun x : Pos d => (1+‖x‖^2)^((1:ℝ)/2)
  have hJ : j.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Pos d) _
  have hJs (x : Pos d) : j x = Real.sqrt (1+‖x‖^2) := (Real.sqrt_eq_rpow _).symm
  have hJ₁ (x : Pos d) : 1 ≤ j x := by
    rw [hJs]
    exact (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
  have hJ₂ (x : Pos d) : ‖x‖ ≤ j x := by
    rw [hJs]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
  have hProper : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C*(1+‖j x‖)^k := by
    refine ⟨1,1,fun x => ?_⟩
    rw [pow_one,one_mul,Real.norm_of_nonneg ((zero_le_one' ℝ).trans (hJ₁ x))]
    linarith [hJ₂ x]
  refine ⟨SchwartzMap.compCLM ℝ hJ hProper expTailSchwartz,?_⟩
  funext x
  change expTail (j x) = _
  rw [expTail,Real.smoothTransition.one_of_one_le (hJ₁ x),one_mul,neg_one_mul,hJs]

/-- The normalization is the exact positive-packet radial density. Its
positivity and Schwartz regularity remain available after normalization. -/
theorem positiveRadial_exists (d : ℕ) :
    ∃ c : Pos d → ℝ, RadialKind true c ∧ (∀ x, 0 < c x) ∧
      ∃ F : SchwartzMap (Pos d) ℝ, ⇑F = c := by
  obtain ⟨F,hF⟩ := positiveRadial_raw_schwartz (d := d)
  have hFpos (x : Pos d) : 0 < F x := by rw [congrFun hF x]; positivity
  have hFi := F.integrable (μ := (volume : Measure (Pos d)))
  have hP : 0 < ∫ x, F x := integral_pos_of_integrable_nonneg_nonzero
    F.continuous hFi (fun x => (hFpos x).le) (x := 0) (hFpos 0).ne'
  let c := fun x => (∫ y, F y)⁻¹ * F x
  have hcpos (x : Pos d) : 0 < c x := mul_pos (inv_pos.mpr hP) (hFpos x)
  refine ⟨c,⟨⟨fun x => (hcpos x).le,hFi.const_mul _,?_⟩,?_,?_,?_⟩,hcpos,
    ⟨(∫ y, F y)⁻¹ • F,rfl⟩⟩
  · rw [integral_const_mul,inv_mul_cancel₀ hP.ne']
  · intro x y hxy
    simp only [c,hF,hxy]
  · simp
  · intro _
    refine ⟨(∫ y, F y)⁻¹,fun x => ?_⟩
    rw [← congrFun hF x]
end KineticRiesz.Impl.LaneH.SlowUltra
