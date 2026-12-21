module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.shearWeight

/-!
# sec:vacuum, node thm:main#weight-cubes (source l.843-854), proofs by lane D (reviewer: lane B)

* `envelope` (eq:envelope, l.846);
* `shearWeight_tendsto_zero` (l.848: `w_t → 0` uniformly at infinity, uniformly in `t ∈ [0,T]`);
* `shearWeight_comparable` (l.852-854: weights comparable along bounded-acceleration characteristics).

* `weight_bounded`, `envelope_L1_Linfty`: bridge for lem:pair#occint (l.1386-1387), the envelope
  `m ∈ L¹ ∩ L^∞` dominating every sheared weight.

The Harnack lemma is re-proved here (same proof as in lane D's ForceC1.lean, which is not importable
from staging); no definitions are introduced.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.Vacuum

variable {d : ℕ}

/-- `|∇w| ≤ C w` with `w > 0` gives `w(z + h) ≤ e^{C |h|} w(z)`. -/
theorem harnack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → ℝ}
    (hpos : ∀ z, 0 < w z) (hdiff : Differentiable ℝ w) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ w z‖ ≤ C * w z) (z h : E) :
    w (z + h) ≤ Real.exp (C * ‖h‖) * w z := by
  have hder : ∀ x ∈ (univ : Set E), HasFDerivWithinAt (fun y => Real.log (w y))
      ((w x)⁻¹ • fderiv ℝ w x) univ x := fun x _ =>
    ((hdiff x).hasFDerivAt.log (hpos x).ne').hasFDerivWithinAt
  have hbd : ∀ x ∈ (univ : Set E), ‖(w x)⁻¹ • fderiv ℝ w x‖ ≤ C := fun x _ => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos x).le), inv_mul_le_iff₀ (hpos x),
      mul_comm]
    exact hC x
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd (mem_univ z)
    (mem_univ (z + h))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  have hlog : Real.log (w (z + h)) ≤ C * ‖h‖ + Real.log (w z) := by
    linarith [le_abs_self (Real.log (w (z + h)) - Real.log (w z))]
  calc w (z + h) = Real.exp (Real.log (w (z + h))) := (Real.exp_log (hpos _)).symm
    _ ≤ Real.exp (C * ‖h‖ + Real.log (w z)) := Real.exp_le_exp.2 hlog
    _ = Real.exp (C * ‖h‖) * w z := by rw [Real.exp_add, Real.exp_log (hpos z)]

theorem weight_harnack {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ z h : Phase d, w (z + h) ≤ Real.exp (Cw * ‖h‖) * w z := by
  obtain ⟨hpos, hC2, ⟨C, hC⟩, -⟩ := hw
  refine ⟨max C 0, le_max_right _ _, fun z h => harnack hpos (hC2.differentiable (by norm_num))
    (fun z => ?_) z h⟩
  exact (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC z)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos z).le)

/-- Local comparison (l.849-850): `w(z) |B_1| ≤ e^{C} ∫_{B(z,1)} w`. -/
theorem weight_le_ball_average {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ z : Phase d,
      ENNReal.ofReal (w z) * volume (ball (0 : Phase d) 1) ≤
        c * ∫⁻ z' in ball z 1, ENNReal.ofReal (w z') := by
  obtain ⟨Cw, hCw0, hH⟩ := weight_harnack hw
  have hpos := hw.1
  have hwm : Measurable fun p : Phase d => ENNReal.ofReal (w p) :=
    ENNReal.measurable_ofReal.comp hw.2.1.continuous.measurable
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨ENNReal.ofReal (Real.exp Cw), ENNReal.ofReal_ne_top, fun z => ?_⟩
  rw [← Measure.addHaar_ball_center volume z 1, ← setLIntegral_const, ← lintegral_const_mul _ hwm]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2
    (Filter.Eventually.of_forall fun z' hz' => ?_))
  have h1 := hH z' (z - z')
  rw [add_sub_cancel] at h1
  have hn : ‖z - z'‖ ≤ 1 := by rw [mem_ball, dist_comm, dist_eq_norm] at hz'; exact hz'.le
  have h2 : Real.exp (Cw * ‖z - z'‖) ≤ Real.exp Cw := by
    apply Real.exp_le_exp.2
    nlinarith [norm_nonneg (z - z')]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right h2 (hpos _).le))

theorem weight_integrable {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) : Integrable w := by
  refine hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (hw.1 z).le]
  nlinarith [hw.1 z, sq_nonneg ‖z.2‖]

/-- eq:envelope (l.846): `∫ sup_{x, |v' - v| ≤ P} w(x, v') dv ≤ C (1 + P)^d` for every `P ≥ 0`. -/
theorem envelope {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C : ℝ, ∀ P : ℝ, 0 ≤ P →
      ∫⁻ v : Pos d, ⨆ (x : Pos d) (v' : Pos d) (_ : ‖v' - v‖ ≤ P), ENNReal.ofReal (w (x, v')) ≤
        ENNReal.ofReal (C * (1 + P) ^ d) := by
  obtain ⟨c, hc, hav⟩ := weight_le_ball_average hw
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hwm : Measurable fun p : Phase d => ENNReal.ofReal (w p) :=
    ENNReal.measurable_ofReal.comp hw.2.1.continuous.measurable
  set Bp : ℝ≥0∞ := volume (ball (0 : Phase d) 1) with hBp
  have hBp0 : Bp ≠ 0 := (measure_ball_pos volume (0 : Phase d) one_pos).ne'
  set m : Pos d → ℝ≥0∞ := fun v'' => ∫⁻ x, ENNReal.ofReal (w (x, v'')) with hm
  have hmm : Measurable m := hwm.lintegral_prod_left'
  set Wint : ℝ≥0∞ := ∫⁻ p : Phase d, ENNReal.ofReal (w p) with hWdef
  have hWint : Wint < ∞ := (weight_integrable hw).lintegral_lt_top
  have hmint : ∫⁻ v'', m v'' = Wint := by
    rw [hWdef, Measure.volume_eq_prod, lintegral_prod_symm _ hwm.aemeasurable]
  -- pointwise bound on the supremum
  have hpt : ∀ (R : ℝ) (v x v' : Pos d), ‖v' - v‖ < R - 1 →
      ENNReal.ofReal (w (x, v')) ≤ c * Bp⁻¹ * ∫⁻ v'' in ball v R, m v'' := by
    intro R v x v' hv
    have hsub : ball ((x, v') : Phase d) 1 ⊆ (univ : Set (Pos d)) ×ˢ ball v R := by
      intro z' hz'
      refine ⟨mem_univ _, ?_⟩
      rw [mem_ball, dist_eq_norm] at hz' ⊢
      have h2 : ‖z'.2 - v'‖ ≤ ‖z' - ((x, v') : Phase d)‖ := by
        have := norm_snd_le (z' - ((x, v') : Phase d)); simpa using this
      calc ‖z'.2 - v‖ ≤ ‖z'.2 - v'‖ + ‖v' - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < R := by linarith
    have h2 : ∫⁻ z' in ball ((x, v') : Phase d) 1, ENNReal.ofReal (w z') ≤
        ∫⁻ v'' in ball v R, m v'' := by
      calc ∫⁻ z' in ball ((x, v') : Phase d) 1, ENNReal.ofReal (w z')
          ≤ ∫⁻ z' in (univ : Set (Pos d)) ×ˢ ball v R, ENNReal.ofReal (w z') :=
            lintegral_mono_set hsub
        _ = ∫⁻ v'' in ball v R, m v'' := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
              lintegral_prod_symm _ hwm.aemeasurable, Measure.restrict_univ]
    have h1 := (hav (x, v')).trans (mul_le_mul_of_nonneg_left h2 bot_le)
    rw [mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hBp0) (Or.inl measure_ball_lt_top.ne)]
    exact h1
  -- integrate in `v`
  have hswap : ∀ R : ℝ, 0 < R → ∫⁻ v, ∫⁻ v'' in ball v R, m v'' =
      Wint * (ENNReal.ofReal (R ^ d) * volume (ball (0 : Pos d) 1)) := by
    intro R hR
    have e1 : ∀ v : Pos d, ∫⁻ v'' in ball v R, m v'' = ∫⁻ v'', (ball v R).indicator m v'' :=
      fun v => (lintegral_indicator measurableSet_ball _).symm
    simp only [e1]
    have hmeas : Measurable (Function.uncurry fun (v v'' : Pos d) => (ball v R).indicator m v'') := by
      have e : (Function.uncurry fun (v v'' : Pos d) => (ball v R).indicator m v'') =
          {p : Pos d × Pos d | dist p.2 p.1 < R}.indicator (fun p => m p.2) := by
        funext p; simp [Function.uncurry, indicator, mem_ball]
      rw [e]
      exact (hmm.comp measurable_snd).indicator (measurableSet_lt (by fun_prop) measurable_const)
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have e2 : ∀ v'' : Pos d, ∫⁻ v, (ball v R).indicator m v'' =
        m v'' * (ENNReal.ofReal (R ^ d) * volume (ball (0 : Pos d) 1)) := by
      intro v''
      have e3 : (fun v : Pos d => (ball v R).indicator m v'') =
          (ball v'' R).indicator (fun _ => m v'') := by
        funext v; simp [indicator, mem_ball, dist_comm]
      rw [e3, lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball_of_pos _ _ hR,
        finrank_euclideanSpace_fin]
    simp only [e2]
    rw [lintegral_mul_const _ hmm, hmint]
  set K₀ : ℝ≥0∞ := c * Bp⁻¹ * (Wint * volume (ball (0 : Pos d) 1)) with hK₀
  have hK₀t : K₀ ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.2 hBp0))
      (ENNReal.mul_ne_top hWint.ne measure_ball_lt_top.ne)
  refine ⟨K₀.toReal * 2 ^ d, fun P hP => ?_⟩
  have hR : (0 : ℝ) < 1 + P := by linarith
  calc ∫⁻ v : Pos d, ⨆ (x : Pos d) (v' : Pos d) (_ : ‖v' - v‖ ≤ P), ENNReal.ofReal (w (x, v'))
      ≤ ∫⁻ v : Pos d, c * Bp⁻¹ * ∫⁻ v'' in ball v (1 + P + 1), m v'' :=
        lintegral_mono fun v => iSup_le fun x => iSup_le fun v' => iSup_le fun hv =>
          hpt (1 + P + 1) v x v' (by linarith)
    _ = c * Bp⁻¹ * ∫⁻ v : Pos d, ∫⁻ v'' in ball v (1 + P + 1), m v'' :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.2 hBp0))
    _ = c * Bp⁻¹ * (Wint * (ENNReal.ofReal ((1 + P + 1) ^ d) * volume (ball (0 : Pos d) 1))) := by
        rw [hswap _ (by linarith)]
    _ ≤ K₀ * ENNReal.ofReal ((2 * (1 + P)) ^ d) := by
        rw [hK₀]
        have hle : ENNReal.ofReal ((1 + P + 1) ^ d) ≤ ENNReal.ofReal ((2 * (1 + P)) ^ d) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) d)
        calc c * Bp⁻¹ * (Wint * (ENNReal.ofReal ((1 + P + 1) ^ d) * volume (ball (0 : Pos d) 1)))
            = c * Bp⁻¹ * (Wint * volume (ball (0 : Pos d) 1)) * ENNReal.ofReal ((1 + P + 1) ^ d) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hle bot_le
    _ = ENNReal.ofReal (K₀.toReal * 2 ^ d * (1 + P) ^ d) := by
        rw [mul_assoc (K₀.toReal), ← mul_pow, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hK₀t]

/-- `w` tends to zero uniformly at infinity (l.848). -/
theorem weight_tendsto_zero {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∀ ε > 0, ∃ R : ℝ, ∀ z : Phase d, R ≤ ‖z‖ → w z ≤ ε := by
  intro ε hε
  obtain ⟨c, hc, hav⟩ := weight_le_ball_average hw
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hwm : Measurable fun p : Phase d => ENNReal.ofReal (w p) :=
    ENNReal.measurable_ofReal.comp hw.2.1.continuous.measurable
  set μw : Measure (Phase d) := volume.withDensity (fun z => ENNReal.ofReal (w z)) with hμw
  have hfin : μw univ ≠ ∞ := by
    rw [hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (weight_integrable hw).lintegral_lt_top.ne
  set s : ℕ → Set (Phase d) := fun n => (closedBall 0 n)ᶜ with hs
  have hanti : Antitone s := fun n k hnk =>
    compl_subset_compl.2 (closedBall_subset_closedBall (by exact_mod_cast hnk))
  have hinter : ⋂ n, s n = ∅ := by
    ext z
    simp only [hs, mem_iInter, mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
      mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iInter_atTop (μ := μw)
    (fun n => isClosed_closedBall.isOpen_compl.measurableSet.nullMeasurableSet) hanti
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
  rw [hinter, measure_empty] at ht
  set Bp : ℝ≥0∞ := volume (ball (0 : Phase d) 1) with hBp
  have hBp0 : Bp ≠ 0 := (measure_ball_pos volume (0 : Phase d) one_pos).ne'
  have ht2 : Tendsto (fun n => c * Bp⁻¹ * μw (s n)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.2 hBp0)))
    simpa using this
  obtain ⟨n, hn⟩ := (ht2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨n + 1, fun z hz => ?_⟩
  have hsub : ball z 1 ⊆ s n := by
    intro z' hz'
    simp only [hs, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    rw [mem_ball, dist_eq_norm] at hz'
    have := norm_sub_norm_le z z'
    rw [norm_sub_rev] at hz'
    have h2 : ‖z‖ - ‖z'‖ ≤ ‖z - z'‖ := norm_sub_norm_le z z'
    rw [norm_sub_rev] at h2
    linarith
  have h1 := hav z
  have h2 : ∫⁻ z' in ball z 1, ENNReal.ofReal (w z') ≤ μw (s n) := by
    rw [hμw, withDensity_apply _ isClosed_closedBall.isOpen_compl.measurableSet]
    exact lintegral_mono_set hsub
  have h3 : ENNReal.ofReal (w z) ≤ c * Bp⁻¹ * μw (s n) := by
    rw [mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hBp0) (Or.inl measure_ball_lt_top.ne)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).1 (h3.trans_lt hn)).le

/-- l.848: `w_t → 0` uniformly at infinity, uniformly for `t ∈ [0,T]`. -/
theorem shearWeight_tendsto_zero {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (T : ℝ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Phase d, R ≤ ‖z‖ → shearWeight w t z ≤ ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := weight_tendsto_zero hw ε hε
  set R0 := max R 0
  set T0 := max T 0
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hT0 : 0 ≤ T0 := le_max_right _ _
  refine ⟨R0 * (1 + T0), fun t ht z hz => hR _ ?_⟩
  refine le_trans (le_max_left R 0) ?_
  have ht0 : t ≤ T0 := ht.2.trans (le_max_left _ _)
  rw [Prod.norm_def] at hz ⊢
  simp only
  rcases le_or_gt R0 ‖z.2‖ with h2 | h2
  · exact h2.trans (le_max_right _ _)
  · have h1 : R0 * (1 + T0) ≤ ‖z.1‖ := by
      rcases le_total ‖z.1‖ ‖z.2‖ with h | h
      · rw [max_eq_right h] at hz; nlinarith
      · rwa [max_eq_left h] at hz
    refine le_trans ?_ (le_max_left _ _)
    have h3 : ‖t • z.2‖ ≤ T0 * R0 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_mul ht0 h2.le (norm_nonneg _) hT0
    have h4 : ‖z.1‖ - ‖t • z.2‖ ≤ ‖z.1 - t • z.2‖ := norm_sub_norm_le _ _
    nlinarith

/-- l.852-854: along any characteristic of bounded acceleration the weights `w_t` at two times are
comparable (`d/dt (x - t v, v) = (-t v̇, v̇)`). -/
theorem shearWeight_comparable {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (T A : ℝ) :
    ∃ C : ℝ, ∀ γ : ℝ → Phase d, (∀ t ∈ Icc (0 : ℝ) T, ∃ acc : Pos d, ‖acc‖ ≤ A ∧
        HasDerivWithinAt γ ((γ t).2, acc) (Icc 0 T) t) →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        shearWeight w t (γ t) ≤ C * shearWeight w s (γ s) := by
  obtain ⟨Cw, hCw0, hH⟩ := weight_harnack hw
  set T0 := max T 0
  set A0 := max A 0
  have hT0 : 0 ≤ T0 := le_max_right _ _
  have hA0 : 0 ≤ A0 := le_max_right _ _
  refine ⟨Real.exp (Cw * ((1 + T0) * A0 * T0)), fun γ hγ s hs t ht => ?_⟩
  choose! acc hacc hder using hγ
  set p : ℝ → Phase d := fun r => ((γ r).1 - r • (γ r).2, (γ r).2) with hpdef
  have hp : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt p ((-(r • acc r), acc r) : Phase d) (Icc 0 T) r := by
    intro r hr
    have h1 := hder r hr
    have hfst : HasDerivWithinAt (fun r => (γ r).1) (γ r).2 (Icc 0 T) r := h1.fst
    have hsnd : HasDerivWithinAt (fun r => (γ r).2) (acc r) (Icc 0 T) r := h1.snd
    have hmul := (hasDerivWithinAt_id r (Icc 0 T)).smul hsnd
    have h : HasDerivWithinAt p (((γ r).2 - (r • acc r + (1 : ℝ) • (γ r).2), acc r) : Phase d)
        (Icc 0 T) r := (hfst.sub hmul).prodMk hsnd
    have e : (((γ r).2 - (r • acc r + (1 : ℝ) • (γ r).2), acc r) : Phase d) =
        ((-(r • acc r), acc r) : Phase d) := by
      rw [one_smul, Prod.mk.injEq]; exact ⟨by abel, rfl⟩
    rwa [e] at h
  have hbound : ∀ r ∈ Icc (0 : ℝ) T, ‖((-(r • acc r), acc r) : Phase d)‖ ≤ (1 + T0) * A0 := by
    intro r hr
    have ha : ‖acc r‖ ≤ A0 := (hacc r hr).trans (le_max_left _ _)
    have hr0 : r ≤ T0 := hr.2.trans (le_max_left _ _)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.1]
      nlinarith [norm_nonneg (acc r)]
    · nlinarith
  have hmv := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hp hbound hs ht
  have hts : ‖t - s‖ ≤ T0 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, le_max_left T 0]
  have hdist : ‖p t - p s‖ ≤ (1 + T0) * A0 * T0 :=
    hmv.trans (mul_le_mul_of_nonneg_left hts (by positivity))
  have h1 := hH (p s) (p t - p s)
  rw [add_sub_cancel] at h1
  calc shearWeight w t (γ t) = w (p t) := rfl
    _ ≤ Real.exp (Cw * ‖p t - p s‖) * w (p s) := h1
    _ ≤ Real.exp (Cw * ((1 + T0) * A0 * T0)) * w (p s) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdist hCw0))
          (hw.1 _).le
    _ = Real.exp (Cw * ((1 + T0) * A0 * T0)) * shearWeight w s (γ s) := rfl

/-! ### Bridge for lem:pair#occint (l.1386-1387): `m ∈ L¹ ∩ L^∞` -/

/-- An admissible weight is bounded (ball average bound and integrability). -/
theorem weight_bounded {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, w z ≤ M := by
  obtain ⟨c, hc, hav⟩ := weight_le_ball_average hw
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hI : ∫⁻ z, ENNReal.ofReal (w z) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (weight_integrable hw)
      (Filter.Eventually.of_forall fun z => (hw.1 z).le)]
    exact ENNReal.ofReal_ne_top
  have hV0 : volume (ball (0 : Phase d) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (ball (0 : Phase d) 1) ≠ ∞ := measure_ball_lt_top.ne
  set B := c * (∫⁻ z, ENNReal.ofReal (w z)) / volume (ball (0 : Phase d) 1) with hB
  have hBt : B ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top hc hI) hV0
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun z => ?_⟩
  have h1 : ENNReal.ofReal (w z) ≤ B := by
    rw [hB, ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt)]
    exact (hav z).trans (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le)
  have h2 := ENNReal.toReal_mono hBt h1
  rwa [ENNReal.toReal_ofReal (hw.1 z).le] at h2

/-- lem:pair#occint consumption of eq:envelope (l.1386-1387): for every `P ≥ 0` the velocity envelope
`m(v) = sup_{x, |v' - v| ≤ P} w(x, v')` is (realised by) a measurable function in `L¹ ∩ L^∞`, with
`‖m‖_∞ ≤ M` and `‖m‖₁ ≤ C(1+P)^d` uniformly in `P`, dominating every sheared weight
`w_t(x, v') = w(x - tv', v')` with `|v' - v| ≤ P`, for all `t`. -/
theorem envelope_L1_Linfty {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ P : ℝ, 0 ≤ P → ∃ m : Pos d → ℝ,
      Measurable m ∧ Integrable m ∧ (∀ v, 0 ≤ m v ∧ m v ≤ M) ∧ ∫ v, m v ≤ C * (1 + P) ^ d ∧
      ∀ (t : ℝ) (x v v' : Pos d), ‖v' - v‖ ≤ P → shearWeight w t (x, v') ≤ m v := by
  obtain ⟨C, hC⟩ := envelope hw
  obtain ⟨M, hM0, hM⟩ := weight_bounded hw
  refine ⟨max C 0, M, le_max_right _ _, hM0, fun P hP => ?_⟩
  set E : Pos d → ℝ≥0∞ := fun v =>
    ⨆ (x : Pos d) (u : Pos d) (_ : ‖u‖ ≤ P), ENNReal.ofReal (w (x, v + u)) with hE
  have hEeq : ∀ v, E v =
      ⨆ (x : Pos d) (v' : Pos d) (_ : ‖v' - v‖ ≤ P), ENNReal.ofReal (w (x, v')) := by
    intro v
    refine le_antisymm (iSup_le fun x => iSup_le fun u => iSup_le fun hu => ?_)
      (iSup_le fun x => iSup_le fun v' => iSup_le fun hv' => ?_)
    · refine le_iSup_of_le x (le_iSup_of_le (v + u) (le_iSup_of_le (by simpa using hu) le_rfl))
    · refine le_iSup_of_le x (le_iSup_of_le (v' - v) (le_iSup_of_le hv' ?_))
      rw [add_sub_cancel]
  have hElsc : LowerSemicontinuous E := by
    refine lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun u =>
      lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_ofReal.comp (hw.2.1.continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const)))
  have hEmeas : Measurable E := hElsc.measurable
  have hEM : ∀ v, E v ≤ ENNReal.ofReal M := fun v =>
    iSup_le fun x => iSup_le fun u => iSup_le fun _ => ENNReal.ofReal_le_ofReal (hM _)
  have hEtop : ∀ v, E v ≠ ∞ := fun v => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEM v)
  have hEint : ∫⁻ v, E v ≤ ENNReal.ofReal (max C 0 * (1 + P) ^ d) := by
    simp_rw [hEeq]
    exact (hC P hP).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hEfin : ∫⁻ v, E v ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEint
  refine ⟨fun v => (E v).toReal, ENNReal.measurable_toReal.comp hEmeas,
    integrable_toReal_of_lintegral_ne_top hEmeas.aemeasurable hEfin,
    fun v => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hM0 (hEM v)⟩, ?_, ?_⟩
  · rw [integral_toReal hEmeas.aemeasurable (Filter.Eventually.of_forall fun v => (hEtop v).lt_top)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hEint
  · intro t x v v' hv'
    have h1 : ENNReal.ofReal (shearWeight w t (x, v')) ≤ E v := by
      refine le_iSup_of_le (x - t • v') (le_iSup_of_le (v' - v) (le_iSup_of_le hv' ?_))
      rw [add_sub_cancel]; rfl
    have h2 := ENNReal.toReal_mono (hEtop v) h1
    rwa [ENNReal.toReal_ofReal (show 0 ≤ shearWeight w t (x, v') from (hw.1 _).le)] at h2

end KineticRiesz.Impl.LaneB.Vacuum
