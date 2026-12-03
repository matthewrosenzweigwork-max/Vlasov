import Mathlib

/-!
# The cutoff-exhaustion limit `R → ∞` (`hier_smooth_regularity`, the corresponding source passage, the corresponding source passage)

Abstract form, composing with the fixed-cutoff identity of the analytic layer:

* `exhaustion_limit`: if for every cutoff `χₙ` (`0 ≤ χₙ ≤ 1`, `χₙ → 1`)
  `∫χₙ u(t) − ∫χₙ u(0) = ∫_{(0,t]} ∫ (χₙ a(r) + bₙ(r))` with `∫|a(r)| ≤ K` and
  `∫|bₙ(r)| ≤ cₙ → 0` uniformly in `r ∈ [0, T]` (`a`, `bₙ` jointly measurable), then
  `N(t) = ∫u(t)` is continuous on `[0, T]`, `g(r) = ∫a(r)` is interval integrable and
  `N(t) = N(0) + ∫₀ᵗ g` (the target form `hNc`, `hgi`, `hrep` of `eq_barrier_of_absorbed`).
* `integral_abs_boundary_le`: `|bₙ| ≤ ‖Dχₙ‖ |h|`, `‖Dχₙ‖ ≤ C/(n+1)` give `cₙ = C K'/(n+1)`.
* `exists_cutoff_family`: a `C²_c` family `χ_R(x) = χ(x/R)`, `R = n + 1`, with values in
  `[0, 1]`, `χ_R = 1` on `B̄_R`, `‖Dχ_R‖∞ ≤ C/R`, `χ_R → 1`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology MeasureTheory Function

section Exhaustion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem measurable_integral_param {f : ℝ → X → ℝ} (hf : Measurable (uncurry f)) :
    Measurable fun r => ∫ x, f r x ∂μ :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

omit [SFinite μ] in
/-- `∫ χₙ a(r) → ∫ a(r)` for a dominated `a(r)` (dominated convergence in `x`). -/
theorem tendsto_integral_cut {χ : ℕ → X → ℝ} (hχ0 : ∀ n x, 0 ≤ χ n x) (hχ1 : ∀ n x, χ n x ≤ 1)
    (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) (hχm : ∀ n, Measurable (χ n))
    {f A : X → ℝ} (hfm : AEStronglyMeasurable f μ) (hA : Integrable A μ)
    (hfA : ∀ x, |f x| ≤ A x) :
    Tendsto (fun n => ∫ x, χ n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence A (fun n => (hχm n).aestronglyMeasurable.mul hfm)
    hA (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 n x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 n x)).trans (hfA x)
  · simpa using (hχlim x).mul_const (f x)

/-- **The cutoff-exhaustion limit `R → ∞`** (`hier_smooth_regularity`, the corresponding source passage, the corresponding source passage).
Abstract form: for cutoffs `χₙ ∈ [0, 1]`, `χₙ → 1` pointwise, if for every `n` and `t ∈ [0, T]`
`∫χₙ u(t) − ∫χₙ u(0) = ∫_{(0,t]} ∫ (χₙ a(r) + bₙ(r))`
with a bulk integrand `a(r)` integrable with `∫|a(r)| ≤ K` and a boundary integrand `bₙ(r)` (the
terms carrying `Dχₙ`) integrable with `∫|bₙ(r)| ≤ cₙ`, `cₙ → 0` (`cₙ = O(1/R)` from
`‖Dχ_R‖∞ = O(1/R)` and a uniform weighted bound), uniformly for `r ∈ [0, T]`, then with
`N(t) = ∫ u(t)` and `g(r) = ∫ a(r)`: `g` is interval integrable on `[0, T]`, `N` is continuous on
`[0, T]`, and `N(t) = N(0) + ∫₀ᵗ g`. -/
theorem exhaustion_limit {T : ℝ} (hT : 0 ≤ T) {χ : ℕ → X → ℝ} (hχ0 : ∀ n x, 0 ≤ χ n x)
    (hχ1 : ∀ n x, χ n x ≤ 1) (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hχm : ∀ n, Measurable (χ n)) {u : ℝ → X → ℝ} (hu : ∀ t ∈ Icc 0 T, Integrable (u t) μ)
    {a : ℝ → X → ℝ} (ham : Measurable (uncurry a)) {bd : ℕ → ℝ → X → ℝ}
    (hbm : ∀ n, Measurable (uncurry (bd n))) {K : ℝ}
    (hai : ∀ r ∈ Icc 0 T, Integrable (a r) μ) (haK : ∀ r ∈ Icc 0 T, ∫ x, |a r x| ∂μ ≤ K)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hbi : ∀ n, ∀ r ∈ Icc 0 T, Integrable (bd n r) μ)
    (hbK : ∀ n, ∀ r ∈ Icc 0 T, ∫ x, |bd n r x| ∂μ ≤ c n)
    (hid : ∀ n, ∀ t ∈ Icc 0 T, ∫ x, χ n x * u t x ∂μ - ∫ x, χ n x * u 0 x ∂μ =
      ∫ r in Ioc 0 t, ∫ x, (χ n x * a r x + bd n r x) ∂μ) :
    IntervalIntegrable (fun r => ∫ x, a r x ∂μ) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, u t x ∂μ) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, u t x ∂μ = ∫ x, u 0 x ∂μ + ∫ r in (0 : ℝ)..t, ∫ x, a r x ∂μ := by
  set g : ℝ → ℝ := fun r => ∫ x, a r x ∂μ with hgdef
  have hgm : Measurable g := measurable_integral_param ham
  have hslice : ∀ r, Measurable (a r) := fun r => ham.comp measurable_prodMk_left
  have hgb : ∀ r ∈ Icc 0 T, ‖g r‖ ≤ K := fun r hr =>
    (norm_integral_le_integral_norm _).trans (by simpa [Real.norm_eq_abs] using haK r hr)
  have hgI : ∀ t ∈ Icc 0 T, IntegrableOn g (Icc 0 t) := fun t ht =>
    Measure.integrableOn_of_bounded (M := K) (by simp)
      hgm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr =>
        hgb r ⟨hr.1, hr.2.trans ht.2⟩))
  have hcut : ∀ n, ∀ r ∈ Icc 0 T, Integrable (fun x => χ n x * a r x) μ := fun n r hr =>
    (hai r hr).bdd_mul (hχm n).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 n x)]; exact hχ1 n x)
  -- the limit identity on `(0, t]`
  have hlim : ∀ t ∈ Icc 0 T, ∫ x, u t x ∂μ - ∫ x, u 0 x ∂μ = ∫ r in Ioc 0 t, g r := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have hL : Tendsto (fun n => ∫ x, χ n x * u t x ∂μ - ∫ x, χ n x * u 0 x ∂μ) atTop
        (𝓝 (∫ x, u t x ∂μ - ∫ x, u 0 x ∂μ)) :=
      (tendsto_integral_cut hχ0 hχ1 hχlim hχm (hu t ht).1 (hu t ht).abs (fun x => le_rfl)).sub
        (tendsto_integral_cut hχ0 hχ1 hχlim hχm (hu 0 h0).1 (hu 0 h0).abs (fun x => le_rfl))
    have hR : Tendsto (fun n => ∫ r in Ioc 0 t, ∫ x, (χ n x * a r x + bd n r x) ∂μ) atTop
        (𝓝 (∫ r in Ioc 0 t, g r)) := by
      have hev : ∀ᶠ n in atTop, c n ≤ 1 := hc.eventually (gt_mem_nhds one_pos) |>.mono
        fun n h => h.le
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ => K + 1) (Eventually.of_forall fun n =>
          (measurable_integral_param (((hχm n).comp measurable_snd).mul ham |>.add
            (hbm n))).aestronglyMeasurable) ?_ (by simp) ?_
      · filter_upwards [hev] with n hn
        refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
        have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
        rw [integral_add (hcut n r hr') (hbi n r hr')]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_integral_le_integral_norm _).trans ((integral_mono (hcut n r hr').norm
            (hai r hr').abs fun x => ?_).trans (haK r hr'))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 n x)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 n x)
        · refine (norm_integral_le_integral_norm _).trans ?_
          simpa [Real.norm_eq_abs] using (hbK n r hr').trans hn
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
        have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
        have hsplit : ∀ n, ∫ x, (χ n x * a r x + bd n r x) ∂μ =
            ∫ x, χ n x * a r x ∂μ + ∫ x, bd n r x ∂μ := fun n =>
          integral_add (hcut n r hr') (hbi n r hr')
        simp_rw [hsplit]
        have h1 := tendsto_integral_cut hχ0 hχ1 hχlim hχm (hslice r).aestronglyMeasurable
          (hai r hr').abs (fun x => le_rfl)
        have h2 : Tendsto (fun n => ∫ x, bd n r x ∂μ) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun n => ?_) hc
          refine (norm_integral_le_integral_norm _).trans ?_
          simpa [Real.norm_eq_abs] using hbK n r hr'
        simpa using h1.add h2
    have he : (fun n => ∫ x, χ n x * u t x ∂μ - ∫ x, χ n x * u 0 x ∂μ) =
        fun n => ∫ r in Ioc 0 t, ∫ x, (χ n x * a r x + bd n r x) ∂μ :=
      funext fun n => hid n t ht
    rw [he] at hL
    exact tendsto_nhds_unique hL hR
  have hrep : ∀ t ∈ Icc 0 T, ∫ x, u t x ∂μ = ∫ x, u 0 x ∂μ + ∫ r in (0 : ℝ)..t, g r := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, ← hlim t ht]; ring
  have hTI : IntegrableOn g (Icc 0 T) := hgI T ⟨hT, le_rfl⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hTI, ?_, hrep⟩
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
    (μ := volume) (f := g) (by rw [uIcc_of_le hT]; exact hTI)
  rw [uIcc_of_le hT] at hprim
  exact (continuousOn_const.add hprim).congr fun t ht => hrep t ht

end Exhaustion


section Boundary

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Boundary-term bound** for `exhaustion_limit`: if `|bₙ(r)| ≤ ‖Dχₙ‖ h(r)` with
`‖Dχₙ‖ ≤ C/(n+1)` and `∫|h(r)| ≤ K'`, then `∫|bₙ(r)| ≤ (C/(n+1)) K'`. -/
theorem integral_abs_boundary_le {b h : X → ℝ} {d : X → ℝ} {C K' : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hh : Integrable h μ) (hbm : AEStronglyMeasurable b μ)
    (hd : ∀ x, d x ≤ C / ((n : ℝ) + 1)) (hb : ∀ x, |b x| ≤ d x * |h x|)
    (hK : ∫ x, |h x| ∂μ ≤ K') :
    Integrable b μ ∧ ∫ x, |b x| ∂μ ≤ C / ((n : ℝ) + 1) * K' := by
  have hc0 : 0 ≤ C / ((n : ℝ) + 1) := by positivity
  have hle : ∀ x, |b x| ≤ C / ((n : ℝ) + 1) * |h x| := fun x =>
    (hb x).trans (mul_le_mul_of_nonneg_right (hd x) (abs_nonneg _))
  have hbi : Integrable b μ := (hh.abs.const_mul _).mono' hbm
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hle x)
  refine ⟨hbi, (integral_mono hbi.abs (hh.abs.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hK hc0

end Boundary

section Cutoff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **A smooth exhaustion family** `χ_R(x) = χ(x/R)`, `R = n + 1`: smooth, compactly supported,
values in `[0, 1]`, `χ_R = 1` on the closed ball of radius `R`, `‖Dχ_R‖∞ ≤ C/R`, and
`χ_R → 1` pointwise. -/
theorem exists_cutoff_family : ∃ (χ : ℕ → X → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ n, ContDiff ℝ 2 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
    (∀ (n : ℕ) x, 0 ≤ χ n x) ∧ (∀ (n : ℕ) x, χ n x ≤ 1) ∧
    (∀ (n : ℕ) x, ‖x‖ ≤ (n : ℝ) + 1 → χ n x = 1) ∧
    (∀ (n : ℕ) x, ‖fderiv ℝ (χ n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
    (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) := by
  let f : ContDiffBump (0 : X) := ⟨1, 2, one_pos, one_lt_two⟩
  have hfc : ContDiff ℝ 2 f := f.contDiff
  have hDc : Continuous (fderiv ℝ f) := hfc.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hDc.bounded_above_of_compact_support (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hcdef
  have hcpos : ∀ n, 0 < c n := fun n => by positivity
  refine ⟨fun n x => f (c n • x), C, hC0, fun n => hfc.comp (contDiff_const_smul _),
    fun n => ?_, fun n x => f.nonneg, fun n x => f.le_one, fun n x hx => ?_, fun n x => ?_,
    fun x => ?_⟩
  · exact f.hasCompactSupport.comp_smul (hcpos n).ne'
  · refine f.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hcpos n).le]
    calc c n * ‖x‖ ≤ c n * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hx (hcpos n).le
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ = f.rIn := rfl
  · have hd : HasFDerivAt (fun x => f (c n • x))
        ((fderiv ℝ f (c n • x)).comp (c n • ContinuousLinearMap.id ℝ X)) x :=
      ((hfc.differentiable (by norm_num)) (c n • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (c n))
    rw [hd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hcpos n).le]
    calc ‖fderiv ℝ f (c n • x)‖ * (c n * ‖ContinuousLinearMap.id ℝ X‖) ≤ C * (c n * 1) :=
          mul_le_mul (hC _) (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
            (hcpos n).le) (by positivity) hC0
      _ = C / ((n : ℝ) + 1) := by rw [hcdef]; ring
  · refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊) fun n hn => ?_
    refine f.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hcpos n).le]
    have : ‖x‖ ≤ (n : ℝ) + 1 :=
      (Nat.le_ceil _).trans ((Nat.cast_le.2 hn).trans (le_add_of_nonneg_right zero_le_one))
    calc c n * ‖x‖ ≤ c n * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left this (hcpos n).le
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ = f.rIn := rfl

/-- `C/(n+1) → 0`. -/
theorem tendsto_const_div_succ (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1) |>.congr
    fun n => by simp

end Cutoff


end TerminalFieldCoulomb.Hierarchy
