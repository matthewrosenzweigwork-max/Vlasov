import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqLimit
import TerminalFieldCoulomb.Hierarchy.LqIntegrated

/-!
# Scalar `ε → 0` data for `Θ_ε` and a compact-support dominated-convergence lemma
(`hier_smooth_regularity`, the corresponding source passage)

`Θ_ε'(x) → q x^{q-1}`, `Θ_ε''(x) → q(q-1) x^{q-2}`, `Φ_{Θ_ε}(x) → (q-2) x^q`,
`G_{Θ_ε}(x) → (q-1) x^q` for `x ≥ 0`, with bounds uniform in `ε ∈ (0,1]` on `|x| ≤ R`; and the
abstract dominated-convergence step over a compact set `K` used for each integral of `lqEllAt`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory

/-- The four scalar families `(Θ_ε', Θ_ε'', Φ_{Θ_ε}, G_{Θ_ε})` as functions of `(ε, x)`. -/
noncomputable def thP1 (q ε : ℝ) : ℝ → ℝ := deriv (thetaEps q ε)
noncomputable def thP2 (q ε : ℝ) : ℝ → ℝ := deriv (deriv (thetaEps q ε))
noncomputable def thPΦ (q ε : ℝ) : ℝ → ℝ := thPhi (thetaEps q ε)
noncomputable def thPG (q ε : ℝ) : ℝ → ℝ := thG (thetaEps q ε)

theorem continuous_thP1 {q ε : ℝ} (hε : 0 < ε) : Continuous (thP1 q ε) :=
  (contDiff_thetaEps hε 1).continuous_deriv le_rfl

theorem continuous_thP2 {q ε : ℝ} (hε : 0 < ε) : Continuous (thP2 q ε) := by
  have h : ContDiff ℝ (1 + 1) (thetaEps q ε) := by
    norm_num; exact contDiff_thetaEps hε 2
  have h1 : ContDiff ℝ 1 (deriv (thetaEps q ε)) := (contDiff_succ_iff_deriv.1 h).2.2
  exact h1.continuous_deriv le_rfl

theorem continuous_thPΦ {q ε : ℝ} (hε : 0 < ε) : Continuous (thPΦ q ε) :=
  (contDiff_thPhi (contDiff_thetaEps hε 2)).continuous

theorem continuous_thPG {q ε : ℝ} (hε : 0 < ε) : Continuous (thPG q ε) :=
  (contDiff_thG (contDiff_thetaEps hε 2)).continuous

/-- Uniform bounds for the four families on `|x| ≤ R`, `ε ∈ (0,1]`. -/
theorem thetaEps_family_bounds {q : ℝ} (hq : 2 ≤ q) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : ℝ, |x| ≤ R →
      |thP1 q ε x| ≤ C ∧ |thP2 q ε x| ≤ C ∧ |thPΦ q ε x| ≤ C ∧ |thPG q ε x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := thetaEps_bounds (q := q) (R := R) hq
  refine ⟨|R| * C + 2 * C, by positivity, fun ε hε x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hC ε hε x hx
  have hR : |x| ≤ |R| := hx.trans (le_abs_self R)
  have hxC : |x| * |deriv (thetaEps q ε) x| ≤ |R| * C :=
    mul_le_mul hR h1 (abs_nonneg _) (abs_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |deriv (thetaEps q ε) x| ≤ _
    nlinarith [abs_nonneg R]
  · show |deriv (deriv (thetaEps q ε)) x| ≤ _
    nlinarith [abs_nonneg R]
  · show |x * deriv (thetaEps q ε) x - 2 * thetaEps q ε x| ≤ _
    calc _ ≤ |x * deriv (thetaEps q ε) x| + |2 * thetaEps q ε x| := abs_sub _ _
      _ = |x| * |deriv (thetaEps q ε) x| + 2 * |thetaEps q ε x| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ _ := by nlinarith
  · show |x * deriv (thetaEps q ε) x - thetaEps q ε x| ≤ _
    calc _ ≤ |x * deriv (thetaEps q ε) x| + |thetaEps q ε x| := abs_sub _ _
      _ = |x| * |deriv (thetaEps q ε) x| + |thetaEps q ε x| := by rw [abs_mul]
      _ ≤ _ := by nlinarith

theorem rpow_mul_rpow_sub_one {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    x * (q * x ^ (q - 1)) = q * x ^ q := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · rw [Real.rpow_sub_one h.ne']
    field_simp

theorem tendsto_thPΦ {q : ℝ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun ε => thPΦ q ε x) (𝓝[>] 0) (𝓝 ((q - 2) * x ^ q)) := by
  have h1 := tendsto_deriv_thetaEps hq hx
  have h2 := (tendsto_thetaEps (by linarith : 0 < q) hx).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h3 := (h1.const_mul x).sub (h2.const_mul 2)
  have e : x * (q * x ^ (q - 1)) - 2 * x ^ q = (q - 2) * x ^ q := by
    rw [rpow_mul_rpow_sub_one (by linarith) hx]; ring
  rw [e] at h3
  exact h3

theorem tendsto_thPG {q : ℝ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun ε => thPG q ε x) (𝓝[>] 0) (𝓝 ((q - 1) * x ^ q)) := by
  have h1 := tendsto_deriv_thetaEps hq hx
  have h2 := (tendsto_thetaEps (by linarith : 0 < q) hx).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h3 := (h1.const_mul x).sub h2
  have e : x * (q * x ^ (q - 1)) - x ^ q = (q - 1) * x ^ q := by
    rw [rpow_mul_rpow_sub_one (by linarith) hx]; ring
  rw [e] at h3
  exact h3

/-- **Dominated convergence over a compact set** `K`: integrands vanishing off `K`, uniformly
bounded a.e. by `c`, converging pointwise on `K`, with a.e.-strongly measurable members for
`ε ∈ (0,1]`. -/
theorem dct_compact {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] {μ : Measure X}
    [OpensMeasurableSpace X] {K : Set X} (hK : IsCompact K) [IsFiniteMeasureOnCompacts μ]
    {g : ℝ → X → ℝ} {g0 : X → ℝ} {c : ℝ}
    (hm : ∀ ε ∈ Ioc (0 : ℝ) 1, AEStronglyMeasurable (g ε) μ)
    (hz : ∀ ε, ∀ z, z ∉ K → g ε z = 0)
    (hb : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂μ, |g ε z| ≤ c)
    (hl : ∀ z ∈ K, Tendsto (fun ε => g ε z) (𝓝[>] 0) (𝓝 (g0 z)))
    (hz0 : ∀ z, z ∉ K → g0 z = 0) :
    Tendsto (fun ε => ∫ z, g ε z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, g0 z ∂μ)) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, |∫ z, g ε z ∂μ| ≤ |c| * (μ K).toReal := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hfin : Integrable (K.indicator fun _ => |c|) μ :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε using ⟨hε.1, hε.2.le⟩
  have hbd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂μ, ‖g ε z‖ ≤ K.indicator (fun _ => |c|) z := by
    intro ε hε
    filter_upwards [hb ε hε] with z hzz
    by_cases h : z ∈ K
    · rw [indicator_of_mem h, Real.norm_eq_abs]; exact hzz.trans (le_abs_self _)
    · rw [indicator_of_notMem h, hz ε z h]; simp
  refine ⟨?_, fun ε hε => ?_⟩
  · refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => |c|) ?_ ?_ hfin ?_
    · filter_upwards [hev] with ε hε using hm ε hε
    · filter_upwards [hev] with ε hε using hbd ε hε
    · refine Eventually.of_forall fun z => ?_
      by_cases h : z ∈ K
      · exact hl z h
      · simp only [hz _ z h, hz0 z h]; exact tendsto_const_nhds
  · have := norm_integral_le_of_norm_le hfin (hbd ε hε)
    rw [integral_indicator_const _ hKm] at this
    rw [Real.norm_eq_abs] at this
    simpa [Measure.real, mul_comm] using this

end TerminalFieldCoulomb.Hierarchy
