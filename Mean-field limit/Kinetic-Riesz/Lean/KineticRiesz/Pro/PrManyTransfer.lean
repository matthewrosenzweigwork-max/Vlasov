module
public import KineticRiesz.Frozen.LaneF.ThClass
public import KineticRiesz.Impl.LaneA.ThClassEntropy
public import KineticRiesz.Impl.LaneA.ThClassProb
public import KineticRiesz.Impl.LaneE.CriterionTV

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Filter Topology Set InformationTheory
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal

/-- The exact row's KL bound implies th:class's normalized KL premise, even when the
grid occupation numbers are not monotone. Values at sizes with log n = 0 do not affect the limit. -/
theorem kl_ratio_of_le {d : ℕ} {μ : Phase d → ℝ} {nG : ℕ → ℕ}
    (Rsel : (N : ℕ) → Measure (Config d (nG N))) (b : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hbn : Tendsto (fun n => b n / Real.log n) atTop (𝓝 0))
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hk : ∀ N, klDiv (Rsel N) (prodLaw μ (nG N)) ≤ ENNReal.ofReal (b (nG N))) :
    Tendsto (fun N => klDiv (Rsel N) (prodLaw μ (nG N)) / ENNReal.ofReal (Real.log (nG N))) atTop (𝓝 0) := by
  have hnat : Tendsto nG atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hn.eventually_ge_atTop (a:ℝ)] with N hN
    exact_mod_cast hN
  have hb' := (ENNReal.continuous_ofReal.tendsto 0).comp (hbn.comp hnat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hb')
    (Eventually.of_forall fun _ => zero_le) ?_
  have hl := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1
  filter_upwards [hl] with N hN
  change klDiv (Rsel N) (prodLaw μ (nG N)) / ENNReal.ofReal (Real.log (nG N)) ≤
    ENNReal.ofReal (b (nG N) / Real.log (nG N))
  change 1 ≤ Real.log (nG N) at hN
  rw [ENNReal.ofReal_div_of_pos (lt_of_lt_of_le zero_lt_one hN)]
  gcongr <;> exact hk N

theorem normalize_mass {α : Type*} [MeasurableSpace α] {R : Measure α}
    (hm : 0 < R univ) (hM : R univ ≤ 1) :
    IsProbabilityMeasure ((R univ)⁻¹ • R) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hm.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hM)]

/-- Exact TV estimate for the retained representative law. It is uniform in the original law
and can be applied to the projection of retained array data without adding a density premise. -/
theorem tv_retained {α : Type*} [MeasurableSpace α] {P R : Measure α} [IsProbabilityMeasure P]
    (hR : R ≤ P) (hr : 0 < R univ) :
    etvDist ((R univ)⁻¹ • R) P ≤ 2 * (1 - R univ) := by
  have hM : R univ ≤ 1 := (hR _).trans_eq measure_univ
  have := normalize_mass hr hM
  refine etvDist_le_two_mul fun U hU => ?_
  have hdom : R ≤ (1 : ℝ≥0∞) • ((R univ)⁻¹ • R) := by
    rw [one_smul]
    intro V
    rw [Measure.smul_apply, smul_eq_mul]
    calc R V = 1 * R V := by rw [one_mul]
      _ ≤ (R univ)⁻¹ * R V := by gcongr <;> exact ENNReal.one_le_inv.mpr hM
  simpa only [measure_univ,one_mul,add_comm] using measure_le_sublaw hR hdom hU

theorem tv_retained_limit {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (P R : (n : ℕ) → Measure (α n)) [∀ n, IsProbabilityMeasure (P n)]
    (hR : ∀ n, R n ≤ P n) (hm : Tendsto (fun n => R n univ) atTop (𝓝 1)) :
    Tendsto (fun n => etvDist (((R n) univ)⁻¹ • R n) (P n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => 1 - R n univ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hm (Or.inl ENNReal.one_ne_top)
  have h2 : Tendsto (fun n => 2 * (1 - R n univ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2) hd (Or.inr (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm.eventually (lt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1))] with n h
  exact tv_retained (hR n) h

/-- Completing the retained law with vanishing defect preserves empirical path convergence.
The premise is a common submeasure on the actual configurations, not closeness of their
one-particle marginals. -/
theorem paths_of_high_mass_common {d : ℕ} (s T : ℝ) (hs0 : 0 ≤ s) {μ : Measure (Phase d)}
    {γ : Phase d → C(Icc (0:ℝ) T, Phase d)} {P Q D : (N : ℕ) → Measure (Config d N)}
    [∀ n, IsProbabilityMeasure (Q n)] (hp : ∀ N, D N ≤ P N) (hq : ∀ N, D N ≤ Q N)
    (hm : Tendsto (fun N => D N univ) atTop (𝓝 1))
    (h : EqPaths id (fun _ => odeField s 1) T P μ γ) :
    EqPaths id (fun _ => odeField s 1) T Q μ γ := by
  intro φ ε hε
  let E (N : ℕ) : Set (Config d N) :=
    {Z | ε < |(N : ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T Z i) - ∫ z, φ (γ z) ∂μ|}
  have hd : Tendsto (fun n => 1 - D n univ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hm (Or.inl ENNReal.one_ne_top)
  have hP : Tendsto (fun n => P n (E n)) atTop (𝓝 0) := h φ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hd.add hP) (fun _ => zero_le) (fun N => ?_)
  have hE : MeasurableSet (E N) := by
    have hm (i : Fin N) : Measurable (fun Z : Config d N => φ (pathOf (odeField s 1) T Z i)) :=
      φ.continuous.measurable.comp (KineticRiesz.Pro.ThMain.trace_meas hs0 T i)
    exact measurableSet_lt measurable_const (((measurable_const.mul
      (Finset.measurable_fun_sum _ fun i _ => hm i)).sub measurable_const).abs)
  change Q N (E N) ≤ (1 - D N univ) + P N (E N)
  simpa only [measure_univ, one_mul] using
    measure_le_sublaw (R := Q N) (R' := D N) (ν := P N) (w := 1) (E := E N)
      (hq N) (by simpa only [one_smul] using hp N) hE

end KineticRiesz.Pro.PrMany
