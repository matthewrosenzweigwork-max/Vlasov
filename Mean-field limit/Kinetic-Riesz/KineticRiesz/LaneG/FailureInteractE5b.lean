module

public import KineticRiesz.LaneG.FailureUStatExch
public import KineticRiesz.LaneG.FailureScaleEnergy
public import KineticRiesz.Frozen.LaneG.StepH

/-!
# th:failure, sub-chain (v), node Fv5e, steps E5b and E5e: truncation of the interaction

Source l.6403-6418: split `g_s = G_ε + (g_s - G_ε)` with `G_ε` bounded on the common compact
support; the bounded part converges by the exchangeable U-statistic bound (Fv3) once the relative
entropies of the two- and four-particle marginals are small, the near-field part `g_s - G_ε` is
handled separately (E5c/E5d), and `∫ G_ε d(f°⊗f°) → ∫ g_s d(f°⊗f°)` as `ε → 0` (E5e, dominated
convergence: `g_s` is `f°⊗f°`-integrable since the interaction energy of `f°` is finite).

* `gRad`, `potTr`: radial profile of `g_s` and the kernel with distance clamped to `[r, L]`.
* `abs_potTr_le`: `|G| ≤ |g(r)| + |g(L)|`.
* `abs_pairSum_sub_le`: pointwise split of the interaction mean.
* `interaction_mean_le_of_klDiv` (E5b): `L¹` bound = Fv3 rate + constant error + near-field term.
* `tendsto_integral_potTr`, `exists_potTr_close` (E5e).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory ProbabilityTheory Filter Topology Set KineticRiesz.Impl.LaneF
open KineticRiesz.LaneG (stepH)
open scoped ENNReal

variable {d : ℕ}

/-- Radial profile of `g_s` (eq:potential). -/
@[expose] def gRad (s t : ℝ) : ℝ := if s = 0 then -Real.log t else t ^ (-s) / s

theorem rieszPotential_eq_gRad (s : ℝ) (x : Pos d) : rieszPotential s x = gRad s ‖x‖ := rfl

theorem measurable_gRad (s : ℝ) : Measurable (gRad s) := by
  by_cases h : s = 0
  · have he : gRad s = fun t => -Real.log t := by funext t; simp [gRad, h]
    rw [he]
    exact Real.measurable_log.neg
  · have he : gRad s = fun t => t ^ (-s) / s := by funext t; simp [gRad, h]
    rw [he]
    exact (measurable_id.pow_const _).div_const _

theorem gRad_anti {s : ℝ} (hs : 0 ≤ s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    gRad s b ≤ gRad s a := by
  by_cases h0 : s = 0
  · simp only [gRad, h0, ite_true]
    exact neg_le_neg (Real.log_le_log ha hab)
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
    simp only [gRad, h0, ite_false]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha hab (by linarith)) hs'.le

/-- The interaction kernel with the distance clamped to `[r, L]`. -/
@[expose] def potTr (s r L : ℝ) (p : Phase d × Phase d) : ℝ :=
  gRad s (min (max ‖p.1.1 - p.2.1‖ r) L)

theorem measurable_potTr (s r L : ℝ) : Measurable (potTr (d := d) s r L) :=
  (measurable_gRad s).comp
    ((((continuous_fst.fst.sub continuous_snd.fst).norm.max continuous_const).min
      continuous_const).measurable)

theorem abs_potTr_le {s r L : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hrL : r ≤ L) (p : Phase d × Phase d) :
    |potTr s r L p| ≤ |gRad s r| + |gRad s L| := by
  have h1 : r ≤ min (max ‖p.1.1 - p.2.1‖ r) L := le_min (le_max_right _ _) hrL
  have h2 : min (max ‖p.1.1 - p.2.1‖ r) L ≤ L := min_le_right _ _
  have hu := gRad_anti hs hr h1
  have hl := gRad_anti hs (hr.trans_le h1) h2
  unfold potTr
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (gRad s r), abs_nonneg (gRad s L), le_abs_self (gRad s r),
    neg_abs_le (gRad s L)]

/-- Pointwise split of the interaction mean into the truncated mean, the near-field sum and the
constant error. -/
theorem abs_pairSum_sub_le {N : ℕ} (g G : Phase d × Phase d → ℝ) (Z : Config d N) (c c' : ℝ) :
    |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        g (Z p.1, Z p.2) - c / 2| ≤
      |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        G (Z p.1, Z p.2) - c' / 2| +
      ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        |g (Z p.1, Z p.2) - G (Z p.1, Z p.2)| + |c - c'| / 2 := by
  have hsplit : ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p => p.1 < p.2), g (Z p.1, Z p.2) - c / 2 =
      (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        G (Z p.1, Z p.2) - c' / 2) +
      ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        (g (Z p.1, Z p.2) - G (Z p.1, Z p.2)) + (c' - c) / 2 := by
    rw [Finset.sum_sub_distrib]; ring
  have h1 : |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p => p.1 < p.2), (g (Z p.1, Z p.2) - G (Z p.1, Z p.2))| ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        |g (Z p.1, Z p.2) - G (Z p.1, Z p.2)| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |(c' - c) / 2| = |c - c'| / 2 := by
    rw [abs_div, abs_sub_comm]; norm_num
  rw [hsplit]
  exact (abs_add_three _ _ _).trans (by rw [h2]; linarith [h1])

/-- E5b: the interaction mean is within the Fv3 rate (for the bounded kernel `potTr s r L`), the
constant error and the near-field sum of its limit. -/
theorem interaction_mean_le_of_klDiv {N : ℕ} (hN : 4 ≤ N) {P : Measure (Config d N)}
    [IsProbabilityMeasure P] (hP : IsSymmetric P) (f : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas f)] {s r L : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hrL : r ≤ L)
    {η : ℝ} (hη : 0 ≤ η)
    (h2KL : InformationTheory.klDiv (margLE 2 (le_trans (by norm_num) hN) P) (prodLaw f 2) ≤
      ENNReal.ofReal η)
    (h4KL : InformationTheory.klDiv (margLE 4 hN P) (prodLaw f 4) ≤ ENNReal.ofReal η) (c : ℝ) :
    ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) - c / 2| ∂P ≤
      ENNReal.ofReal (Real.sqrt (6 * (|gRad s r| + |gRad s L|) ^ 2 * Real.sqrt (2 * η) +
          9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2 / N)) +
        ENNReal.ofReal (|c - ∫ x, potTr s r L x ∂((densMeas f).prod (densMeas f))| / 2) +
        ∫⁻ Z, ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|) ∂P := by
  set M : ℝ := |gRad s r| + |gRad s L| with hMdef
  set c' : ℝ := ∫ x, potTr s r L x ∂((densMeas f).prod (densMeas f)) with hc'
  have hGm := measurable_potTr (d := d) s r L
  have hGM : ∀ x, |potTr s r L x| ≤ M := abs_potTr_le (d := d) hs hr hrL
  have hfv3 := integral_abs_pairSum_exch_le_of_klDiv hN hP f hGm hGM hη h2KL h4KL
  have hterm : ∀ p : Fin N × Fin N,
      Integrable (fun Z : Config d N => potTr s r L (Z p.1, Z p.2)) P := fun p =>
    Integrable.of_bound ((hGm.comp ((measurable_pi_apply p.1).prodMk
      (measurable_pi_apply p.2))).aestronglyMeasurable) M
      (Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact hGM _)
  have hint : Integrable (fun Z : Config d N => |((N : ℝ) ^ 2)⁻¹ *
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        potTr s r L (Z p.1, Z p.2) - c' / 2|) P :=
    (((integrable_finsetSum _ fun p _ => hterm p).const_mul _).sub (integrable_const _)).abs
  have hB : ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        potTr s r L (Z p.1, Z p.2) - c' / 2| ∂P ≤
      ENNReal.ofReal (Real.sqrt (6 * M ^ 2 * Real.sqrt (2 * η) + 9 * (2 * M + 1) ^ 2 / N)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hfv3
  have hBm : Measurable fun Z : Config d N => ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        potTr s r L (Z p.1, Z p.2) - c' / 2| := by
    refine (continuous_abs.measurable.comp ((Measurable.const_mul ?_ _).sub_const _)).ennreal_ofReal
    exact Finset.measurable_sum _ fun p _ =>
      hGm.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
  calc _ ≤ ∫⁻ Z, (ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            potTr s r L (Z p.1, Z p.2) - c' / 2| + ENNReal.ofReal (|c - c'| / 2)) +
          ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|) ∂P := by
        refine lintegral_mono fun Z => ?_
        have hpt := abs_pairSum_sub_le (fun q : Phase d × Phase d => rieszPotential s (q.1.1 - q.2.1))
          (potTr s r L) Z c c'
        refine (ENNReal.ofReal_le_ofReal hpt).trans ?_
        refine (ENNReal.ofReal_add_le).trans ?_
        rw [add_right_comm]
        gcongr
        exact ENNReal.ofReal_add_le
    _ = ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            potTr s r L (Z p.1, Z p.2) - c' / 2| ∂P + ENNReal.ofReal (|c - c'| / 2) +
          ∫⁻ Z, ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|) ∂P := by
        rw [lintegral_add_left (hBm.add_const _), lintegral_add_left hBm, lintegral_const,
          measure_univ, mul_one]
    _ ≤ _ := by gcongr

/-- Positions under `densMeas f` lie in the closed ball where `f` lives. -/
theorem ae_densMeas_pos_le (f : Phase d → ℝ) {R : ℝ} (hR : ∀ z : Phase d, R < ‖z.1‖ → f z = 0) :
    ∀ᵐ z ∂(densMeas f), ‖z.1‖ ≤ R := by
  have hS : MeasurableSet {z : Phase d | R < ‖z.1‖} :=
    measurableSet_lt measurable_const continuous_fst.norm.measurable
  rw [ae_iff]
  simp only [not_le]
  rw [densMeas, withDensity_apply _ hS,
    setLIntegral_congr_fun hS (g := fun _ => (0 : ℝ≥0∞)) (fun z hz => by
      simp only [hR z hz, ENNReal.ofReal_zero]), lintegral_zero]

theorem ae_prod_pos_le (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)] {R : ℝ}
    (hR : ∀ z : Phase d, R < ‖z.1‖ → f z = 0) :
    ∀ᵐ p ∂((densMeas f).prod (densMeas f)), ‖p.1.1‖ ≤ R ∧ ‖p.2.1‖ ≤ R := by
  have h0 := ae_densMeas_pos_le f hR
  have : SFinite (densMeas f) := by unfold densMeas; infer_instance
  have h1 : ∀ᵐ p ∂((densMeas f).prod (densMeas f)), ‖p.1.1‖ ≤ R :=
    (Measure.quasiMeasurePreserving_fst).ae h0
  have h2 : ∀ᵐ p ∂((densMeas f).prod (densMeas f)), ‖p.2.1‖ ≤ R :=
    (Measure.quasiMeasurePreserving_snd).ae h0
  filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩

/-- E5e: `∫ G_r d(f⊗f) → ∫ g_s d(f⊗f)` as `r → 0⁺`, for `f` with positions in the ball of radius
`R`, `2R ≤ L`, and `g_s` integrable against `f ⊗ f`. -/
theorem tendsto_integral_potTr (hd : 1 ≤ d) (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)]
    {s R L : ℝ} (hs : 0 ≤ s) (hR : ∀ z : Phase d, R < ‖z.1‖ → f z = 0) (hRL : 2 * R ≤ L)
    (hL : 0 < L)
    (hint : Integrable (fun p : Phase d × Phase d => rieszPotential s (p.1.1 - p.2.1))
      ((densMeas f).prod (densMeas f))) :
    Tendsto (fun r => ∫ p, potTr s r L p ∂((densMeas f).prod (densMeas f))) (𝓝[>] 0)
      (𝓝 (∫ p, rieszPotential s (p.1.1 - p.2.1) ∂((densMeas f).prod (densMeas f)))) := by
  have hpos := ae_prod_pos_le f hR
  have hdiag := ae_ne_diag hd (f := f)
  have hdist : ∀ p : Phase d × Phase d, ‖p.1.1‖ ≤ R → ‖p.2.1‖ ≤ R → ‖p.1.1 - p.2.1‖ ≤ L :=
    fun p h1 h2 => (norm_sub_le _ _).trans (by linarith)
  have hrL : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ L := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hL)] with r hr hrL
    exact ⟨hr, hrL.le⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => |rieszPotential s (p.1.1 - p.2.1)| + |gRad s L|)
    (Eventually.of_forall fun r => (measurable_potTr s r L).aestronglyMeasurable) ?_
    (hint.abs.add (integrable_const _)) ?_
  · filter_upwards [hrL] with r hr
    filter_upwards [hpos, hdiag] with p hp hp0
    have ht0 : 0 < ‖p.1.1 - p.2.1‖ := norm_pos_iff.2 hp0
    have htL := hdist p hp.1 hp.2
    rw [Real.norm_eq_abs, rieszPotential_eq_gRad]
    unfold potTr
    rcases le_total r ‖p.1.1 - p.2.1‖ with h | h
    · rw [max_eq_left h, min_eq_left htL]
      linarith [abs_nonneg (gRad s L)]
    · rw [max_eq_right h, min_eq_left hr.2]
      have hu := gRad_anti hs ht0 h
      have hl := gRad_anti hs hr.1 hr.2
      rw [abs_le]
      constructor <;> linarith [le_abs_self (gRad s ‖p.1.1 - p.2.1‖), neg_abs_le (gRad s L),
        abs_nonneg (gRad s ‖p.1.1 - p.2.1‖), abs_nonneg (gRad s L)]
  · filter_upwards [hpos, hdiag] with p hp hp0
    have ht0 : 0 < ‖p.1.1 - p.2.1‖ := norm_pos_iff.2 hp0
    have htL := hdist p hp.1 hp.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht0)] with r _ hr
    unfold potTr
    rw [max_eq_left hr.le, min_eq_left htL, rieszPotential_eq_gRad]

/-- E5e, quantitative form with the interaction constant of I5-E. -/
theorem exists_potTr_close (hd : 1 ≤ d) (f : Phase d → ℝ) (hfm : Measurable f)
    [IsProbabilityMeasure (densMeas f)] {s R L : ℝ} (hs : 0 ≤ s)
    (hR : ∀ z : Phase d, R < ‖z.1‖ → f z = 0) (hRL : 2 * R ≤ L) (hL : 0 < L)
    (hPos : interactionPos s f ≠ ⊤) (hNeg : interactionNeg s f ≠ ⊤) {θ : ℝ} (hθ : 0 < θ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      |((interactionPos s f).toReal - (interactionNeg s f).toReal) -
        ∫ x, potTr s r L x ∂((densMeas f).prod (densMeas f))| ≤ θ := by
  obtain ⟨hPl, hNl⟩ := interaction_eq_lintegral hfm s
  have hint : Integrable (fun p : Phase d × Phase d => rieszPotential s (p.1.1 - p.2.1))
      ((densMeas f).prod (densMeas f)) :=
    integrable_of_lintegral_pos_neg (measurable_rieszPotential_diff s).aestronglyMeasurable
      (hPl ▸ hPos) (hNl ▸ hNeg)
  have hc : (interactionPos s f).toReal - (interactionNeg s f).toReal =
      ∫ p, rieszPotential s (p.1.1 - p.2.1) ∂((densMeas f).prod (densMeas f)) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hPl, hNl]
  have ht := tendsto_integral_potTr hd f hs hR hRL hL hint
  rw [← hc] at ht
  have hev := (Metric.tendsto_nhds.1 ht) θ hθ
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨r₀ / 2, by positivity, fun r hr hrr => ?_⟩
  have hd' : dist r 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]; linarith
  have := hball hd' hr
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

/-- E5c rate: the within-group near field. A group contributes `O(1)` pairs at mutual distance
`≥ c h`, so `N` groups contribute `N⁻² · O(N) · |g_s(c h)| = O(N⁻¹ |g_s(c N^{-H})|)`, which tends to
`0` because `s H < 1` (`s > 0`) or the logarithm is `o(N)` (`s = 0`). -/
theorem tendsto_inv_mul_gRad_stepH {s H c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hHs : s * H < 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * |gRad s (c * stepH H N)|) atTop (𝓝 0) := by
  have hN1 : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  by_cases h0 : s = 0
  · subst h0
    have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' (Eventually.of_forall fun N => ?_)
      simp
    have hbound : Tendsto (fun N : ℕ => |H| * (Real.log (N : ℝ) / (N : ℝ)) +
        |Real.log c| * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (hlog.const_mul |H|).add (h2.const_mul |Real.log c|)
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hbound
    filter_upwards [hN1] with N hN
    have hval : gRad 0 (c * stepH H N) = H * Real.log N - Real.log c := by
      have e : gRad 0 (c * stepH H N) = -Real.log (c * stepH H N) := by simp [gRad]
      rw [e, stepH, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN]
      ring
    rw [hval]
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by exact_mod_cast hN)
      exact this)
    have habs : |H * Real.log N - Real.log c| ≤ |H| * Real.log N + |Real.log c| := by
      calc |H * Real.log N - Real.log c| ≤ |H * Real.log N| + |Real.log c| := abs_sub _ _
        _ = |H| * Real.log N + |Real.log c| := by rw [abs_mul, abs_of_nonneg hl0]
    calc (N : ℝ)⁻¹ * |H * Real.log N - Real.log c| ≤ (N : ℝ)⁻¹ * (|H| * Real.log N + |Real.log c|) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = |H| * (Real.log (N : ℝ) / (N : ℝ)) + |Real.log c| * (N : ℝ)⁻¹ := by ring
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
    have hlim : Tendsto (fun N : ℕ => c ^ (-s) / s * (N : ℝ) ^ (-(1 - s * H))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - s * H)).comp
        tendsto_natCast_atTop_atTop).const_mul (c ^ (-s) / s)
      simpa using this
    refine hlim.congr' ?_
    filter_upwards [hN1] with N hN
    have hpos : 0 < c * stepH H N := mul_pos hc (Real.rpow_pos_of_pos hN _)
    have hg : gRad s (c * stepH H N) = c ^ (-s) / s * (N : ℝ) ^ (s * H) := by
      have e : gRad s (c * stepH H N) = (c * stepH H N) ^ (-s) / s := by simp [gRad, h0]
      rw [e, stepH, Real.mul_rpow hc.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
      ring_nf
    have hgpos : 0 ≤ gRad s (c * stepH H N) := by
      rw [hg]; positivity
    rw [abs_of_nonneg hgpos, hg]
    rw [show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) from (Real.rpow_neg_one _).symm]
    rw [show -(1 - s * H) = -1 + s * H by ring, Real.rpow_add hN]
    ring

end KineticRiesz.Impl.LaneG.Failure
