module

public import KineticRiesz.Frozen.LaneH.RestrictDensity
public import KineticRiesz.Frozen.LaneH.RestrictRadius
public import KineticRiesz.Frozen.LaneH.IsProbDens
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import KineticRiesz.Frozen.LaneH.FCirc
public import KineticRiesz.Frozen.LaneH.SwapFirstTwo
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.densMeas
public import Mathlib.MeasureTheory.Group.Integral

/-! # Lane H checked helpers: lem:gavg chain, node G1 (restricted radial densities, l.7671-7672, l.7906-7907)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
For `c, p` of either kind (exact `hcp` clause of lem_gavg): the restricted densities `c_η` are probability
densities for every `0 < η < 1`, the normalizer tends to `1` as `η ↓ 0`, eventually `c_η ≤ 2c`, and
`c_η → c` pointwise ("`c_η ≤ 2c` for small `η` and `c_η → c` almost everywhere", l.7906-7907). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology Set KineticRiesz KineticRiesz.LaneH
open scoped ENNReal NNReal ContDiff

/-- The normalizer `∫_{|y| ≤ r} c` of `restrictDensity r c`. -/
@[expose] noncomputable def restrictNorm {d : ℕ} (r : ℝ) (c : Pos d → ℝ) : ℝ :=
  ∫ y, (Metric.closedBall (0 : Pos d) r).indicator c y

theorem ite_le_eq_indicator {d : ℕ} (r : ℝ) (c : Pos d → ℝ) (x : Pos d)
    {inst : Decidable (‖x‖ ≤ r)} :
    (@ite _ (‖x‖ ≤ r) inst (c x) 0) = (Metric.closedBall (0 : Pos d) r).indicator c x := by
  by_cases h : ‖x‖ ≤ r
  · have hm : x ∈ Metric.closedBall (0 : Pos d) r := by rw [mem_closedBall_zero_iff]; exact h
    simp only [h, ↓reduceIte, indicator_of_mem hm]
  · have hm : x ∉ Metric.closedBall (0 : Pos d) r := by rw [mem_closedBall_zero_iff]; exact h
    simp only [h, ↓reduceIte, indicator_of_notMem hm]

theorem restrictDensity_eq {d : ℕ} (r : ℝ) (c : Pos d → ℝ) (x : Pos d) :
    restrictDensity r c x =
      (Metric.closedBall (0 : Pos d) r).indicator c x / restrictNorm r c := by
  unfold restrictDensity restrictNorm
  rw [ite_le_eq_indicator]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y => ite_le_eq_indicator r c y)

theorem isProbDens_restrictDensity {d : ℕ} {r : ℝ} {c : Pos d → ℝ} (hc : IsProbDens c)
    (hZ : 0 < restrictNorm r c) : IsProbDens (restrictDensity r c) := by
  have hI : Integrable ((Metric.closedBall (0 : Pos d) r).indicator c) :=
    hc.2.1.indicator measurableSet_closedBall
  have he : restrictDensity r c =
      fun x => (Metric.closedBall (0 : Pos d) r).indicator c x / restrictNorm r c :=
    funext (restrictDensity_eq r c)
  rw [he]
  refine ⟨fun x => div_nonneg (indicator_nonneg (fun y _ => hc.1 y) x) hZ.le, hI.div_const _, ?_⟩
  rw [integral_div]
  exact div_self hZ.ne'

theorem restrictNorm_pos {d : ℕ} {r : ℝ} {c : Pos d → ℝ} (hc : IsProbDens c) (hr : 0 < r)
    (hpos : ∀ x : Pos d, ‖x‖ < r → 0 < c x) : 0 < restrictNorm r c := by
  have hI : Integrable ((Metric.closedBall (0 : Pos d) r).indicator c) :=
    hc.2.1.indicator measurableSet_closedBall
  unfold restrictNorm
  rw [integral_pos_iff_support_of_nonneg (fun x => indicator_nonneg (fun y _ => hc.1 y) x) hI]
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Pos d) hr) (measure_mono fun x hx => ?_)
  rw [mem_ball_zero_iff] at hx
  rw [Function.mem_support, indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact hx.le)]
  exact (hpos x hx).ne'

/-- Dominated convergence for the normalizer along any countably generated filter. -/
theorem tendsto_restrictNorm {d : ℕ} {c : Pos d → ℝ} (hc : IsProbDens c) {ι : Type*}
    {F : Filter ι} [F.IsCountablyGenerated] {r : ι → ℝ}
    (hr : ∀ y, c y ≠ 0 → ∀ᶠ i in F, ‖y‖ ≤ r i) :
    Tendsto (fun i => restrictNorm (r i) c) F (𝓝 1) := by
  rw [← hc.2.2]
  unfold restrictNorm
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖c y‖) ?_ ?_ hc.2.1.norm ?_
  · exact Eventually.of_forall fun i =>
      (hc.2.1.indicator measurableSet_closedBall).aestronglyMeasurable
  · exact Eventually.of_forall fun i => ae_of_all _ fun y => norm_indicator_le_norm_self c y
  · refine ae_of_all _ fun y => ?_
    by_cases hy : c y = 0
    · have h : ∀ i, (Metric.closedBall (0 : Pos d) (r i)).indicator c y = c y := fun i =>
        (indicator_apply_eq_zero.mpr fun _ => hy).trans hy.symm
      simp only [h]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr y hy] with i hi
      rw [indicator_of_mem (by rwa [mem_closedBall_zero_iff])]

/-- The source's support clause makes every point of positivity eventually inside the radius. -/
theorem eventually_le_restrictRadius {d : ℕ} (positiveKind : Bool) {c : Pos d → ℝ}
    (hsupp : positiveKind = false → ∀ x, 1 ≤ ‖x‖ → c x = 0) (y : Pos d) (hy : c y ≠ 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖y‖ ≤ restrictRadius positiveKind η := by
  cases positiveKind with
  | true =>
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop ‖y‖)] with η hη
    simpa [restrictRadius] using hη
  | false =>
    have h1 : ‖y‖ < 1 := lt_of_not_ge fun h => hy (hsupp rfl y h)
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 - ‖y‖ :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    filter_upwards [h2] with η hη
    simp only [restrictRadius, Bool.false_eq_true, ↓reduceIte]
    linarith

section Kind

variable {d : ℕ} {positiveKind : Bool} {q : Pos d → ℝ}

/-- The exact per-density clause of lem_gavg's `hcp` (l.7659-7660). -/
abbrev RadialKind (positiveKind : Bool) (q : Pos d → ℝ) : Prop :=
  IsProbDens q ∧ (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
    (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
        ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
    (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))

theorem RadialKind.supp (hq : RadialKind positiveKind q) :
    positiveKind = false → ∀ x, 1 ≤ ‖x‖ → q x = 0 := fun h => (hq.2.2.1 h).2.2

/-- Positivity on the restriction ball, for every `0 < η < 1`. -/
theorem RadialKind.pos_of_lt (hq : RadialKind positiveKind q) {η : ℝ} (hη0 : 0 < η) :
    ∀ x : Pos d, ‖x‖ < restrictRadius positiveKind η → 0 < q x := by
  cases positiveKind with
  | false =>
    intro x hx
    simp only [restrictRadius, Bool.false_eq_true, ↓reduceIte] at hx
    exact (hq.2.2.1 rfl).2.1 x (by linarith)
  | true =>
    intro x _
    obtain ⟨κ, hκ⟩ := hq.2.2.2 rfl
    have hκpos : 0 < κ := by
      by_contra hneg
      have hz : ∀ y, q y = 0 := fun y => le_antisymm (by
        rw [hκ y]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (Real.exp_pos _).le) (hq.1.1 y)
      have h1 := hq.1.2.2
      simp only [hz, integral_zero] at h1
      exact zero_ne_one h1
    rw [hκ x]
    exact mul_pos hκpos (Real.exp_pos _)

theorem RadialKind.restrictRadius_pos (_hq : RadialKind positiveKind q) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) : 0 < restrictRadius positiveKind η := by
  cases positiveKind with
  | false => simp only [restrictRadius, Bool.false_eq_true, ↓reduceIte]; linarith
  | true => simp only [restrictRadius, ↓reduceIte]; exact inv_pos.mpr hη0

/-- `c_η` is a probability density for every `0 < η < 1` (so `paramLaw` is built from probability laws). -/
theorem RadialKind.isProbDens_restrict (hq : RadialKind positiveKind q) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) : IsProbDens (restrictDensity (restrictRadius positiveKind η) q) :=
  isProbDens_restrictDensity hq.1
    (restrictNorm_pos hq.1 (hq.restrictRadius_pos hη0 hη1) (hq.pos_of_lt hη0))

theorem RadialKind.tendsto_norm (hq : RadialKind positiveKind q) :
    Tendsto (fun η => restrictNorm (restrictRadius positiveKind η) q) (𝓝[>] 0) (𝓝 1) :=
  tendsto_restrictNorm hq.1 fun y hy => eventually_le_restrictRadius positiveKind hq.supp y hy

/-- `c_η ≤ 2c` for small `η` (l.7906). -/
theorem RadialKind.eventually_restrict_le (hq : RadialKind positiveKind q) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, restrictDensity (restrictRadius positiveKind η) q x ≤ 2 * q x := by
  filter_upwards [hq.tendsto_norm.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with η hη x
  rw [restrictDensity_eq, div_le_iff₀ (by linarith)]
  have h1 := Set.indicator_le_self' (s := Metric.closedBall (0 : Pos d) (restrictRadius positiveKind η))
    (fun y _ => hq.1.1 y) x
  nlinarith [hq.1.1 x]

/-- `c_η → c` pointwise as `η ↓ 0` (l.7907). -/
theorem RadialKind.tendsto_restrict (hq : RadialKind positiveKind q) (x : Pos d) :
    Tendsto (fun η => restrictDensity (restrictRadius positiveKind η) q x) (𝓝[>] 0) (𝓝 (q x)) := by
  simp_rw [restrictDensity_eq]
  by_cases hx : q x = 0
  · have h : ∀ η, (Metric.closedBall (0 : Pos d) (restrictRadius positiveKind η)).indicator q x = 0 :=
      fun η => indicator_apply_eq_zero.mpr fun _ => hx
    simp only [h, zero_div, hx]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun η =>
        (Metric.closedBall (0 : Pos d) (restrictRadius positiveKind η)).indicator q x)
        (𝓝[>] 0) (𝓝 (q x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_restrictRadius positiveKind hq.supp x hx] with η hη
      rw [indicator_of_mem (by rwa [mem_closedBall_zero_iff])]
    have h2 := h1.div hq.tendsto_norm one_ne_zero
    rw [div_one] at h2
    exact h2

end Kind

end KineticRiesz.Impl.LaneH

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology Set KineticRiesz KineticRiesz.LaneH
open scoped ENNReal NNReal ContDiff

/-! ## Node G2: `f° = law(C, P + U₋)` (eq:targetslow, l.7660; l.7786-7790, l.7828-7829) -/

section Kind2

variable {d : ℕ} {positiveKind : Bool} {q : Pos d → ℝ}

theorem RadialKind.continuous (hq : RadialKind positiveKind q) : Continuous q := by
  cases positiveKind with
  | false => exact (hq.2.2.1 rfl).1.continuous
  | true =>
    obtain ⟨κ, hκ⟩ := hq.2.2.2 rfl
    rw [show q = fun x => κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)) from funext hκ]
    exact continuous_const.mul (Real.continuous_exp.comp
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).neg)

theorem RadialKind.bdd (hq : RadialKind positiveKind q) : ∃ C : ℝ, ∀ y, q y ≤ C := by
  cases positiveKind with
  | false =>
    have hcs : HasCompactSupport q := HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 1)
      fun x hx => hq.supp rfl x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)
    obtain ⟨C, hC⟩ := hq.continuous.bounded_above_of_compact_support hcs
    exact ⟨C, fun y => (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hC y)⟩
  | true =>
    obtain ⟨κ, hκ⟩ := hq.2.2.2 rfl
    refine ⟨|κ|, fun y => ?_⟩
    rw [hκ y]
    have h1 : Real.exp (-Real.sqrt (1 + ‖y‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have h2 := Real.exp_pos (-Real.sqrt (1 + ‖y‖ ^ 2))
    calc κ * Real.exp (-Real.sqrt (1 + ‖y‖ ^ 2)) ≤ |κ| * Real.exp (-Real.sqrt (1 + ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self κ) h2.le
      _ ≤ |κ| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)
      _ = |κ| := mul_one _

end Kind2

section Swap

theorem swapFirstTwo_isometry {d : ℕ} (hd : 2 ≤ d) :
    (∀ v : Pos d, ‖swapFirstTwo hd v‖ = ‖v‖) ∧
    (∀ a b : Pos d, swapFirstTwo hd (a - b) = swapFirstTwo hd a - swapFirstTwo hd b) ∧
    (∀ v : Pos d, swapFirstTwo hd (swapFirstTwo hd v) = v) ∧ Continuous (swapFirstTwo hd) := by
  have hn : ∀ v : Pos d, ‖swapFirstTwo hd v‖ = ‖v‖ := fun v => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [swapFirstTwo, PiLp.toLp_apply]
    exact Equiv.sum_comp _ (fun j => ‖v j‖ ^ 2)
  have hs : ∀ a b : Pos d, swapFirstTwo hd (a - b) = swapFirstTwo hd a - swapFirstTwo hd b :=
    fun a b => by
      ext j
      simp [swapFirstTwo]
  refine ⟨hn, hs, fun v => ?_, ?_⟩
  · ext j
    simp [swapFirstTwo]
  · refine (Isometry.of_dist_eq fun a b => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← hs, hn]

end Swap

section FCirc

variable {d : ℕ} {c p : Pos d → ℝ} {G0 : Phase d → ℝ} {Um : Phase d → Pos d}

/-- `f°(x,v) = c(x) E p(v - U₋)`, with `E` over `law(U₋) = (U₋)_# G₀`. -/
theorem fCirc_eq (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) (hp : Continuous p) (z : Phase d) :
    fCirc c p G0 Um z = c z.1 * ∫ u, p (z.2 - u) ∂((densMeas G0).map Um) := by
  unfold fCirc
  congr 1
  rw [integral_map (f := fun u => p (z.2 - u)) hU
      (hp.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, densMeas,
    integral_withDensity_eq_integral_toReal_smul hG0m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [ENNReal.toReal_ofReal (hG0nn w), smul_eq_mul, mul_comm]

theorem fCirc_nonneg (hc : ∀ x, 0 ≤ c x) (hp : ∀ x, 0 ≤ p x) (hG0nn : ∀ z, 0 ≤ G0 z) (z : Phase d) :
    0 ≤ fCirc c p G0 Um z :=
  mul_nonneg (hc _) (integral_nonneg fun w => mul_nonneg (hp _) (hG0nn w))

/-- `(v,u) ↦ p(v-u)` is integrable on `dv ⊗ law(U₋)`, with `∫ v, ∫ u, p(v-u) = 1`. -/
theorem integrable_conv_prod (μ : Measure (Pos d)) [IsProbabilityMeasure μ] (hp : IsProbDens p)
    (hpc : Continuous p) :
    Integrable (fun vu : Pos d × Pos d => p (vu.1 - vu.2)) ((volume : Measure (Pos d)).prod μ) ∧
      ∫ v, ∫ u, p (v - u) ∂μ = 1 := by
  have hm : StronglyMeasurable fun vu : Pos d × Pos d => p (vu.1 - vu.2) :=
    (hpc.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  have hsub : ∀ u : Pos d, ∫ v, p (v - u) = 1 := fun u => by
    rw [integral_sub_right_eq_self (fun y => p y) u]
    exact hp.2.2
  have hint : Integrable (fun vu : Pos d × Pos d => p (vu.1 - vu.2))
      ((volume : Measure (Pos d)).prod μ) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u => (hp.2.1 : Integrable p).comp_sub_right u, ?_⟩
    have h : ∀ u : Pos d, ∫ v, ‖p (v - u)‖ = 1 := fun u => by
      rw [← hsub u]
      exact integral_congr_ae (ae_of_all _ fun v => by
        simp only [Real.norm_eq_abs, abs_of_nonneg (hp.1 _)])
    simp only [h]
    exact integrable_const _
  refine ⟨hint, ?_⟩
  have hswap := integral_integral_swap (f := fun v u => p (v - u)) hint
  rw [hswap]
  simp only [hsub, integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem spatialDensity_fCirc (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsProbabilityMeasure ((densMeas G0).map Um)]
    (hp : IsProbDens p) (hpc : Continuous p) (x : Pos d) :
    spatialDensity (fCirc c p G0 Um) x = c x := by
  unfold spatialDensity
  simp only [fCirc_eq hG0m hG0nn hU hpc]
  rw [integral_const_mul, (integrable_conv_prod _ hp hpc).2, mul_one]

/-- `f°` is a probability density on phase space. -/
theorem isProbDensity_fCirc (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsProbabilityMeasure ((densMeas G0).map Um)]
    (hc : IsProbDens c) (hp : IsProbDens p) (hpc : Continuous p) :
    IsProbDensity (fCirc c p G0 Um) := by
  set μ := (densMeas G0).map Um
  obtain ⟨hint, -⟩ := integrable_conv_prod μ hp hpc
  set g : Pos d → ℝ := fun v => ∫ u, p (v - u) ∂μ with hg
  have hgi : Integrable g := hint.integral_prod_left
  have hgm : StronglyMeasurable g :=
    ((hpc.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable).integral_prod_right'
  have he : fCirc c p G0 Um = fun z => c z.1 * g z.2 := funext (fCirc_eq hG0m hG0nn hU hpc)
  have hnn : ∀ z, 0 ≤ fCirc c p G0 Um z := fCirc_nonneg hc.1 hp.1 hG0nn
  have hint2 : Integrable (fun z : Phase d => c z.1 * g z.2)
      ((volume : Measure (Pos d)).prod volume) := hc.2.1.mul_prod hgi
  refine ⟨hnn, ?_, ?_⟩
  · rw [he]
    exact hint2
  · have hsd : ∀ x, ∫ v, fCirc c p G0 Um (x, v) = c x := fun x =>
      spatialDensity_fCirc hG0m hG0nn hU hp hpc x
    have h2 : Integrable (fCirc c p G0 Um) ((volume : Measure (Pos d)).prod volume) := by
      rw [he]
      exact hint2
    calc ∫ z, fCirc c p G0 Um z = ∫ x, ∫ v, fCirc c p G0 Um (x, v) := integral_prod _ h2
      _ = 1 := by simp only [hsd]; exact hc.2.2

/-- Positivity of `f°` where `c(x) > 0` and `law(U₋)` charges the unit ball around `v`
(compact kind: `p > 0` on the open unit ball, l.7786-7790). -/
theorem fCirc_pos (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsFiniteMeasure ((densMeas G0).map Um)]
    (hpc : Continuous p) (hpnn : ∀ y, 0 ≤ p y) (hpb : ∃ C, ∀ y, p y ≤ C)
    (hpp : ∀ y, ‖y‖ < 1 → 0 < p y) {x v : Pos d} (hcx : 0 < c x)
    (hμ : 0 < (densMeas G0).map Um (Metric.ball v 1)) :
    0 < fCirc c p G0 Um (x, v) := by
  rw [fCirc_eq hG0m hG0nn hU hpc]
  refine mul_pos hcx ?_
  obtain ⟨C, hC⟩ := hpb
  have hm : Continuous fun u => p (v - u) := hpc.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun u => p (v - u)) ((densMeas G0).map Um) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpnn _)]
      exact hC _)
  rw [integral_pos_iff_support_of_nonneg (fun u => hpnn _) hi]
  refine lt_of_lt_of_le hμ (measure_mono fun u hu => ?_)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hu
  exact (hpp _ hu).ne'

/-- Positive kind: `f° > 0` everywhere. -/
theorem fCirc_pos_of_forall (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsProbabilityMeasure ((densMeas G0).map Um)]
    (hpc : Continuous p) (hpb : ∃ C, ∀ y, p y ≤ C) (hcpos : ∀ x, 0 < c x) (hppos : ∀ y, 0 < p y)
    (z : Phase d) : 0 < fCirc c p G0 Um z := by
  rw [fCirc_eq hG0m hG0nn hU hpc]
  refine mul_pos (hcpos z.1) ?_
  obtain ⟨C, hC⟩ := hpb
  have hm : Continuous fun u => p (z.2 - u) := hpc.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun u => p (z.2 - u)) ((densMeas G0).map Um) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hppos _).le]
      exact hC _)
  rw [integral_pos_iff_support_of_nonneg (fun u => (hppos _).le) hi]
  have hs : Function.support (fun u => p (z.2 - u)) = Set.univ :=
    Set.eq_univ_of_forall fun u => (hppos _).ne'
  rw [hs, measure_univ]
  exact one_pos

/-- The reflected branch (l.7828-7829): `c(Sx) E p(Sv - U₊) = f°(x,v)`, by radial symmetry and
eq:anis's law identity `law(U₋) = law(S U₊)`. -/
theorem fCirc_swap (hd : 2 ≤ d) (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    {Up : Phase d → Pos d} (hU : AEMeasurable Um (densMeas G0)) (hUp : AEMeasurable Up (densMeas G0))
    (hlaw : (densMeas G0).map Um = (densMeas G0).map (fun z => swapFirstTwo hd (Up z)))
    (hcr : ∀ x y : Pos d, ‖x‖ = ‖y‖ → c x = c y) (hpr : ∀ x y : Pos d, ‖x‖ = ‖y‖ → p x = p y)
    (hpc : Continuous p) (x v : Pos d) :
    c (swapFirstTwo hd x) * ∫ w, p (swapFirstTwo hd v - Up w) * G0 w = fCirc c p G0 Um (x, v) := by
  have hS := swapFirstTwo_isometry hd
  rw [fCirc_eq hG0m hG0nn hU hpc, hlaw, hcr _ _ (hS.1 x)]
  congr 1
  dsimp only
  have hSm : Measurable (swapFirstTwo hd) := hS.2.2.2.measurable
  rw [integral_map (f := fun u => p (v - u)) (φ := fun z => swapFirstTwo hd (Up z))
      (hSm.comp_aemeasurable hUp)
      (hpc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, densMeas,
    integral_withDensity_eq_integral_toReal_smul hG0m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [ENNReal.toReal_ofReal (hG0nn w), smul_eq_mul]
  have hn : ‖swapFirstTwo hd v - Up w‖ = ‖v - swapFirstTwo hd (Up w)‖ := by
    rw [← hS.1 (swapFirstTwo hd v - Up w), hS.2.1, hS.2.2.1]
  rw [hpr _ _ hn]
  ring

end FCirc

end KineticRiesz.Impl.LaneH
