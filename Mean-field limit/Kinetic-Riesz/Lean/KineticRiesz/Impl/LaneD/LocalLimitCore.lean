module

public import KineticRiesz.Impl.LaneD.LocalLimitExists
public import KineticRiesz.Impl.LaneD.LocalLimitFieldConv
public import KineticRiesz.Impl.LaneD.LocalLimitSmooth
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# lem:local, node L5 (ε → 0), part F: the limit solves the equation (lane F)

Source: proof of lem:local, l.9776-9804 (passing to the limit `ε → 0` in the regularized problem:
convergence of the fields, the limit equation, the frozen solution properties of the limit).

`limit_core`. Let `fe n` solve the regularized equation
`∂_t fe n = -D(fe n t)·(v, κ F[χ_n ⋆ fe n t])` with `fe n 0 = g`, where the mollifiers `χ_n` are
probability densities with supports shrinking to `0`. Suppose the weighted bounds and the field
bounds hold on `[a, b] ∋ 0`, uniformly in `n`. Then some `f` is an `IsSmoothRieszSol s κ g a b f`,
and every bound `‖D^j F[χ_n ⋆ fe n t]‖ ≤ C` that holds uniformly in `n` passes to `F[f t]`.

The limit equation is obtained in integrated form, `f t z = g z + ∫_0^t Q`, by dominated
convergence; joint smoothness comes from `contDiffOn_of_transport`.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology Metric MeasureTheory KineticRiesz KineticRiesz.LaneA
  KineticRiesz.LaneA.LocalFlow KineticRiesz.Impl.LaneH.MollKernel
  KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.FieldPackage
  KineticRiesz.Impl.LaneD.SpatialDecay
open scoped ContDiff Interval

variable {d : ℕ}

/-- The transport term is bounded by the derivative bound and the field bound. -/
theorem norm_transport_le {A : Phase d →L[ℝ] ℝ} {z : Phase d} {κ : ℝ} {e : Pos d} {C1 CE : ℝ}
    (hA : ‖A‖ ≤ C1) (he : ‖e‖ ≤ CE) : ‖-(A (z.2, κ • e))‖ ≤ C1 * (‖z‖ + |κ| * CE) := by
  rw [norm_neg]
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans hA
  have hv : ‖((z.2, κ • e) : Phase d)‖ ≤ ‖z‖ + |κ| * CE := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := mul_nonneg (abs_nonneg κ) ((norm_nonneg e).trans he)
      linarith [norm_snd_le z]
    · rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left he (abs_nonneg κ)
      linarith [norm_nonneg z]
  exact (A.le_opNorm _).trans (mul_le_mul hA hv (norm_nonneg _) hC1)

theorem fderiv_eq_curry (h : Phase d → ℝ) (z : Phase d) :
    fderiv ℝ h z = continuousMultilinearCurryFin1 ℝ (Phase d) ℝ (iteratedFDeriv ℝ 1 h z) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [iteratedFDeriv_one_apply]

/-- The ε → 0 limit of the regularized solutions. -/
theorem limit_core {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {g : Phase d → ℝ}
    {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {χ : ℕ → Pos d → ℝ}
    (hχ : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχ0 : ∀ n x, 0 ≤ χ n x) (hχ1 : ∀ n, ∫ x, χ n x = 1) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hχs : ∀ n, tsupport (χ n) ⊆ closedBall 0 (r n))
    {fe : ℕ → ℝ → Phase d → ℝ} (h0 : ∀ n, fe n 0 = g)
    (hsm : ∀ n t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe n t))
    (hpde : ∀ n t z, HasDerivAt (fun u => fe n u z)
      (-(fderiv ℝ (fe n t) z (z.2, κ • rieszFieldSmooth s (mollPhase (χ n) (fe n t)) z.1))) t)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe n t) z‖ ≤ C)
    (hF : ∀ j : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ x,
      ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ n) (fe n t))) x‖ ≤ C) :
    ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ g a b f ∧
      ∀ (j : ℕ) (C : ℝ), (∀ n, ∀ t ∈ Icc a b, ∀ x,
        ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ n) (fe n t))) x‖ ≤ C) →
        ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ C := by
  have hab : a ≤ b := ha.trans hb
  have h0m : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  set E : ℕ → ℝ → Pos d → Pos d := fun n t => rieszFieldSmooth s (mollPhase (χ n) (fe n t))
    with hEdef
  obtain ⟨CE, hCE⟩ := hF 0
  have hE : ∀ n, ∀ t ∈ Icc a b, ∀ x, ‖E n t x‖ ≤ CE := fun n t ht x => by
    simpa [norm_iteratedFDeriv_zero] using hCE n t ht x
  obtain ⟨C1, hC1⟩ := hdec 1 0
  have hb1 : ∀ n, ∀ t ∈ Icc a b, ∀ z, ‖fderiv ℝ (fe n t) z‖ ≤ C1 := fun n t ht z => by
    simpa [norm_iteratedFDeriv_one] using hC1 n t ht z
  obtain ⟨φ, hφ, f, hJ, hdf, hval, hsl⟩ := exists_limit hab hsm hpde hdec hE
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- convergence of the fields
  have hfc : ∀ t ∈ Icc a b, ∀ (j : ℕ) (x : Pos d),
      Tendsto (fun n => iteratedFDeriv ℝ j (E (φ n) t) x) atTop
        (𝓝 (iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x)) := by
    intro t ht j x
    have hdn : ∀ k L : ℕ, ∃ C : ℝ, ∀ n z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe (φ n) t) z‖ ≤ C := fun k L => by
      obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun n z => hC (φ n) t ht z⟩
    have hdt : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C :=
      fun k L => by obtain ⟨C, hC⟩ := hdf k L; exact ⟨C, hC t⟩
    exact tendsto_field hs (fun n => hχ (φ n)) (fun n => hχc (φ n)) (fun n => hχ0 (φ n))
      (fun n => hχ1 (φ n)) (hr.comp hφt) (fun n => hχs (φ n)) (fun n => hsm (φ n) t) (hJ.1 t)
      hdn hdt (hsl t ht) j x
  have hfc0 : ∀ t ∈ Icc a b, ∀ x : Pos d,
      Tendsto (fun n => E (φ n) t x) atTop (𝓝 (rieszFieldSmooth s (f t) x)) := by
    intro t ht x
    have := ((continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).continuous.tendsto _).comp
      (hfc t ht 0 x)
    simpa [Function.comp_def] using this
  have hbound : ∀ (j : ℕ) (C : ℝ), (∀ n, ∀ t ∈ Icc a b, ∀ x,
      ‖iteratedFDeriv ℝ j (E n t) x‖ ≤ C) →
      ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ C :=
    fun j C hC t ht x => le_of_tendsto' ((hfc t ht j x).norm) fun n => hC (φ n) t ht x
  -- the limit transport term is continuous in time
  have hFc : Continuous (fun p : ℝ × Pos d => rieszFieldSmooth s (f p.1) p.2) :=
    continuous_rieszFieldSmooth_family hs hJ.1 hdf hJ.2
  have hDc : Continuous (fun p : ℝ × Phase d => fderiv ℝ (f p.1) p.2) := (isJC_fderiv hJ).continuous
  have hQc : ∀ z : Phase d,
      Continuous (fun u => -(fderiv ℝ (f u) z (z.2, κ • rieszFieldSmooth s (f u) z.1))) :=
    fun z => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Phase d) (F := ℝ)).continuous.comp
      ((hDc.comp (continuous_id.prodMk continuous_const)).prodMk
      (continuous_const.prodMk ((hFc.comp (continuous_id.prodMk continuous_const)).const_smul κ)))
      |>.neg
  -- the regularized equation in integrated form
  have hPmeas : ∀ n (z : Phase d),
      Measurable (fun u => -(fderiv ℝ (fe n u) z (z.2, κ • E n u z.1))) := by
    intro n z
    have e : (fun u => -(fderiv ℝ (fe n u) z (z.2, κ • E n u z.1))) =
        deriv (fun u => fe n u z) := funext fun u => (hpde n u z).deriv.symm
    rw [e]
    exact measurable_deriv _
  have hsub : ∀ t ∈ Icc a b, Ι (0 : ℝ) t ⊆ Icc a b := fun t ht =>
    uIoc_subset_uIcc.trans (uIcc_subset_Icc h0m ht)
  have hbd : ∀ n (z : Phase d), ∀ t ∈ Icc a b, ∀ u ∈ Ι (0 : ℝ) t,
      ‖-(fderiv ℝ (fe n u) z (z.2, κ • E n u z.1))‖ ≤ C1 * (‖z‖ + |κ| * CE) :=
    fun n z t ht u hu => norm_transport_le (hb1 n u (hsub t ht hu) z) (hE n u (hsub t ht hu) z.1)
  have hftc : ∀ n, ∀ t ∈ Icc a b, ∀ z : Phase d,
      fe n t z - g z = ∫ u in (0 : ℝ)..t, -(fderiv ℝ (fe n u) z (z.2, κ • E n u z.1)) := by
    intro n t ht z
    have hII : IntervalIntegrable (fun u => -(fderiv ℝ (fe n u) z (z.2, κ • E n u z.1)))
        volume 0 t :=
      (intervalIntegrable_const : IntervalIntegrable (fun _ => C1 * (‖z‖ + |κ| * CE))
        volume 0 t).mono_fun' (hPmeas n z).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun u hu => hbd n z t ht u hu))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hpde n u z) hII, h0 n]
  -- passing to the limit
  have hlim : ∀ t ∈ Icc a b, ∀ z : Phase d, f t z - g z =
      ∫ u in (0 : ℝ)..t, -(fderiv ℝ (f u) z (z.2, κ • rieszFieldSmooth s (f u) z.1)) := by
    intro t ht z
    have hL := (hval t ht z).sub_const (g z)
    have hR : Tendsto (fun n => ∫ u in (0 : ℝ)..t,
        -(fderiv ℝ (fe (φ n) u) z (z.2, κ • E (φ n) u z.1))) atTop
        (𝓝 (∫ u in (0 : ℝ)..t, -(fderiv ℝ (f u) z (z.2, κ • rieszFieldSmooth s (f u) z.1)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => C1 * (‖z‖ + |κ| * CE))
        (Eventually.of_forall fun n => (hPmeas (φ n) z).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun u hu => hbd (φ n) z t ht u hu)
        intervalIntegrable_const (ae_of_all _ fun u hu => ?_)
      have hu' : u ∈ Icc a b := hsub t ht hu
      have h1 : Tendsto (fun n => fderiv ℝ (fe (φ n) u) z) atTop (𝓝 (fderiv ℝ (f u) z)) := by
        have := ((continuousMultilinearCurryFin1 ℝ (Phase d) ℝ).continuous.tendsto _).comp
          ((hsl u hu' 1 ‖z‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl))
        simpa only [Function.comp_def, ← fderiv_eq_curry] using this
      have h3 : Tendsto (fun n => fderiv ℝ (fe (φ n) u) z (z.2, κ • E (φ n) u z.1)) atTop
          (𝓝 (fderiv ℝ (f u) z (z.2, κ • rieszFieldSmooth s (f u) z.1))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Phase d) (F := ℝ)).continuous.tendsto
          (fderiv ℝ (f u) z, ((z.2, κ • rieszFieldSmooth s (f u) z.1) : Phase d))).comp
          (h1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ((hfc0 u hu' z.1).const_smul κ)))
      exact h3.neg
    have hR' : Tendsto (fun n => fe (φ n) t z - g z) atTop
        (𝓝 (∫ u in (0 : ℝ)..t, -(fderiv ℝ (f u) z (z.2, κ • rieszFieldSmooth s (f u) z.1)))) :=
      hR.congr fun n => (hftc (φ n) t ht z).symm
    exact tendsto_nhds_unique hL hR'
  have hDt : Dt a b f (fun t z => -(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1))) := by
    intro t ht z
    have hI : HasDerivAt (fun u => g z + ∫ v in (0 : ℝ)..u,
        -(fderiv ℝ (f v) z (z.2, κ • rieszFieldSmooth s (f v) z.1)))
        (-(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1))) t :=
      ((hQc z).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (g z)
    refine hI.hasDerivWithinAt.congr_of_mem (fun u hu => ?_) ht
    have := hlim u hu z
    linarith
  -- the frozen properties
  have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ) := by
    rcases hab.lt_or_eq with hlt | heq
    · exact contDiffOn_of_transport hs hlt κ hJ (gr_of_decay hdf) hDt
    · subst heq
      refine ((hJ.1 a).comp contDiff_snd).contDiffOn.congr fun p hp => ?_
      have : p.1 = a := le_antisymm hp.1.2 hp.1.1
      simp [Function.uncurry, this]
  have hinit : f 0 = g := by
    funext z
    refine tendsto_nhds_unique (hval 0 h0m z) ?_
    simp only [h0]
    exact tendsto_const_nhds
  have hdecF : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C := by
    intro k L
    choose Cf hCf using fun j => hdf j L
    refine ⟨∑ j ∈ Finset.range (k + 1), Cf j, fun t _ z j hj => ?_⟩
    have hnn : ∀ i ∈ Finset.range (k + 1), 0 ≤ Cf i := fun i _ =>
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans (hCf i t z)
    exact (hCf j t z).trans (Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  obtain ⟨β, c, hβ, hc, hgk⟩ := abs_rieszPotential_le_kernel hs
  have hG := decayAll_gradient_spatialDensity hJ.1 hdf (d + 2)
  have hN : (d : ℝ) + 1 < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  refine ⟨f, ?_, hbound⟩
  show IsSmoothRieszSolExt s κ (fun _ _ => 0) g a b f
  exact
    { smooth := hsmooth
      initial := hinit
      decay := hdecF
      density_integrable := fun t _ x => integrable_section (phaseDecay_of_decay hJ.1 hdf 0) t x
      force_integrable := fun t _ x => by
        obtain ⟨C, hC⟩ := (hG.single t).bound
        exact integrable_conv_integrand (one_le_d hs) (measurable_rieszPotential s) hβ hc hgk hN
          (hG.single t).continuous hC x
      equation := fun t ht z => by
        simp only [add_zero]
        exact hDt t ht z }

end KineticRiesz.Impl.LaneD.LocalLimit
