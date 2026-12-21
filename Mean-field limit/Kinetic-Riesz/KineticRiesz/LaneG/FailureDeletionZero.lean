module

public import KineticRiesz.Impl.LaneG.FailEntAllowedZero
public import KineticRiesz.Impl.Deletion
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# th:failure, sub-chain (v), node Fv2 (s = 0): two-centre deletion for the logarithmic near field

Source l.6402-6404: for `s = 0` the expected contribution below distance `ε` is at most
`C ∫_0^{2ε} (1 + |log r|) r^{d-1} dr ≤ C ε^d (1 + |log ε|)` by deletion of two centres.

* `lintegral_ball_one_sub_log`: `∫_{|z|<R} (1 - log|z|) dz = V R^d (1 - log R + 1/d)` (`0 < R ≤ 1`),
  by polar coordinates (`integral_fun_norm_addHaar`) and the antiderivative
  `y^d (1 - log y)/d + y^d/d²`.
* `lintegral_pi_pair`: two distinct coordinates of an i.i.d. product are independent with law `ν ⊗ ν`.
* `lintegral_cond_sum_pairs_le`: conditioning on an event of probability `≥ 1/2` costs a factor 2
  (the deletion step: at `s = 0` the allowed event has probability → 1, `allowed_zero_tendsto`).
* `centre_log_deletion_zero`: the bound for the conditioned centre law of th:failure at `s = 0`,
  `E[Σ_i Σ_{l≠i} 1_{|C_i - C_l| < 2ε} (1 - log|C_i - C_l|)] ≤ K n² ε^d (1 + |log ε|)`,
  eventually in `n`, uniformly in `0 < ε ≤ 1/2` and in the internal law.

UNCONDITIONAL. Consumer: Fv5e (I5-E, truncation of the logarithmic energy, l.6403-6418).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.LaneG
open scoped ENNReal


/-- Antiderivative of `y^k (1 - log y)`. -/
theorem hasDerivAt_logPrim (k : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y ^ (k + 1) * (1 - Real.log y) / (k + 1) + y ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
      (y ^ k * (1 - Real.log y)) y := by
  have h1 := ((hasDerivAt_pow (k + 1) y).mul ((hasDerivAt_const y (1 : ℝ)).sub
    (Real.hasDerivAt_log hy.ne'))).div_const ((k : ℝ) + 1)
  have h2 := (hasDerivAt_pow (k + 1) y).div_const (((k : ℝ) + 1) ^ 2)
  convert h1.add h2 using 1
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Pi.sub_apply, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

theorem continuous_logPrim (k : ℕ) :
    Continuous (fun y : ℝ => y ^ (k + 1) * (1 - Real.log y) / (k + 1) + y ^ (k + 1) / ((k : ℝ) + 1) ^ 2) := by
  have : (fun y : ℝ => y ^ (k + 1) * (1 - Real.log y) / (k + 1) + y ^ (k + 1) / ((k : ℝ) + 1) ^ 2) =
      fun y => y ^ k * (y - y * Real.log y) / (k + 1) + y ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
    funext y; ring
  rw [this]
  have := Real.continuous_mul_log
  fun_prop

theorem intervalIntegrable_pow_one_sub_log (k : ℕ) (R : ℝ) :
    IntervalIntegrable (fun y : ℝ => y ^ k * (1 - Real.log y)) volume 0 R :=
  (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').continuousOn_mul
    (continuous_pow k).continuousOn

theorem integral_pow_one_sub_log (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in (0 : ℝ)..R, y ^ k * (1 - Real.log y) =
      R ^ (k + 1) * (1 - Real.log R) / (k + 1) + R ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR (continuous_logPrim k).continuousOn
    (fun y hy => hasDerivAt_logPrim k hy.1) (intervalIntegrable_pow_one_sub_log k R)]
  simp

theorem integrableOn_ioi_pow_indicator (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun y : ℝ => y ^ k • (Iio R).indicator (fun y => 1 - Real.log y) y) (Ioi 0) := by
  have hI : IntegrableOn (fun y : ℝ => y ^ k * (1 - Real.log y)) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 (intervalIntegrable_pow_one_sub_log k R)
  have hsub : Ioi (0 : ℝ) ⊆ Ioo 0 R ∪ Ici R := by
    intro y hy
    rcases lt_or_ge y R with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · refine (hI.mono_set Ioo_subset_Ioc_self).congr_fun (fun y hy => ?_) measurableSet_Ioo
    simp [indicator_of_mem (show y ∈ Iio R from hy.2), smul_eq_mul]
  · refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ici R)).congr_fun
      (fun y hy => ?_) measurableSet_Ici
    have hy' : y ∉ Iio R := fun h => absurd (mem_Ici.1 hy) (not_le.2 h)
    simp [indicator_of_notMem hy']

theorem setIntegral_ioi_pow_indicator (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in Ioi (0 : ℝ), y ^ k • (Iio R).indicator (fun y => 1 - Real.log y) y =
      R ^ (k + 1) * (1 - Real.log R) / (k + 1) + R ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioo_subset_Ioi_self : Ioo (0 : ℝ) R ⊆ Ioi 0) (fun y hy => ?_),
    setIntegral_congr_fun measurableSet_Ioo (g := fun y : ℝ => y ^ k * (1 - Real.log y))
      (fun y hy => by simp [indicator_of_mem (show y ∈ Iio R from hy.2), smul_eq_mul]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    integral_pow_one_sub_log k hR]
  have : y ∉ Iio R := fun h => hy.2 ⟨hy.1, h⟩
  simp [indicator_of_notMem this]

/-- `∫_{|z|<R} (1 - log|z|) dz = V R^{k+1} (1 - log R + 1/(k+1))` in dimension `k+1`, `0 < R ≤ 1`. -/
theorem lintegral_ball_one_sub_log (k : ℕ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R, ENNReal.ofReal (1 - Real.log ‖z‖) =
      ENNReal.ofReal ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1) *
        R ^ (k + 1) * (1 - Real.log R + 1 / ((k : ℝ) + 1))) := by
  set f : ℝ → ℝ := (Iio R).indicator (fun y => 1 - Real.log y) with hfdef
  have h1 : ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R,
      ENNReal.ofReal (1 - Real.log ‖z‖) = ∫⁻ z : EuclideanSpace ℝ (Fin (k + 1)), ENNReal.ofReal (f ‖z‖) := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    congr 1; funext z
    by_cases hz : ‖z‖ < R
    · simp [hfdef, indicator_of_mem (show ‖z‖ ∈ Iio R from hz),
        indicator_of_mem (show z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R by simpa using hz)]
    · simp [hfdef, indicator_of_notMem (show ‖z‖ ∉ Iio R from hz),
        indicator_of_notMem (show z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R by simpa using hz)]
  have hf0 : ∀ z : EuclideanSpace ℝ (Fin (k + 1)), 0 ≤ f ‖z‖ := by
    intro z
    by_cases hz : ‖z‖ < R
    · rw [hfdef, indicator_of_mem (show ‖z‖ ∈ Iio R from hz)]
      have := Real.log_nonpos (norm_nonneg z) (hz.le.trans hR1)
      linarith
    · rw [hfdef, indicator_of_notMem (show ‖z‖ ∉ Iio R from hz)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1 := finrank_euclideanSpace_fin
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin (k + 1)) => f ‖z‖) := by
    rw [integrable_fun_norm_addHaar volume, hdim, Nat.add_sub_cancel]
    exact integrableOn_ioi_pow_indicator k hR.le
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0),
    integral_fun_norm_addHaar volume f, hdim, Nat.add_sub_cancel, setIntegral_ioi_pow_indicator k hR.le]
  congr 1
  rw [nsmul_eq_mul, smul_eq_mul]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp


variable {d : ℕ}

/-- Near-field logarithmic weight `1_{|z| < R} (1 - log |z|)`. -/
@[expose] def nearLog (R : ℝ) (z : Pos d) : ℝ :=
  (Metric.ball (0 : Pos d) R).indicator (fun z => 1 - Real.log ‖z‖) z

theorem measurable_nearLog (R : ℝ) : Measurable (nearLog (d := d) R) :=
  (measurable_const.sub (Real.measurable_log.comp measurable_norm)).indicator
    Metric.isOpen_ball.measurableSet

/-- Translated near-field integral, `0 < R ≤ 1`, `1 ≤ d`. -/
theorem lintegral_nearLog_sub_le (hd : 1 ≤ d) (c : Pos d) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ c', ENNReal.ofReal (nearLog R (c - c')) ≤
      ENNReal.ofReal ((volume : Measure (Pos d)).real (Metric.ball 0 1) * R ^ d * (2 - Real.log R)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (nearLog R z)) c]
  have h1 : (fun z : Pos (k + 1) => ENNReal.ofReal (nearLog R z)) =
      (Metric.ball (0 : Pos (k + 1)) R).indicator fun z => ENNReal.ofReal (1 - Real.log ‖z‖) := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Pos (k + 1)) R
    · simp [nearLog, indicator_of_mem hz]
    · simp [nearLog, indicator_of_notMem hz]
  rw [h1, lintegral_indicator Metric.isOpen_ball.measurableSet]
  refine (lintegral_ball_one_sub_log k hR hR1).le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hV : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1) :=
    measureReal_nonneg
  have hk : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hRp : 0 ≤ R ^ (k + 1) := by positivity
  gcongr
  linarith

/-- Two distinct coordinates of an i.i.d. product have joint law `ν ⊗ ν`. -/
theorem lintegral_pi_pair {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {n : ℕ} {i l : Fin n} (hil : i ≠ l) {F : X → X → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (ω i) (ω l) ∂Measure.pi (fun _ : Fin n => ν) = ∫⁻ x, ∫⁻ y, F x y ∂ν ∂ν := by
  have hind : IndepFun (fun ω : Fin n → X => ω i) (fun ω => ω l) (Measure.pi fun _ : Fin n => ν) :=
    (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ (x : X) => x)
      (fun _ => aemeasurable_id)).indepFun hil
  have he : ∀ j : Fin n, (Measure.pi fun _ : Fin n => ν).map (fun ω => ω j) = ν := fun j =>
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply l).aemeasurable).1 hind
  rw [he i, he l] at hmap
  have hm : Measurable fun ω : Fin n → X => (ω i, ω l) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply l)
  calc ∫⁻ ω, F (ω i) (ω l) ∂Measure.pi (fun _ : Fin n => ν)
      = ∫⁻ p, Function.uncurry F p ∂((Measure.pi fun _ : Fin n => ν).map fun ω => (ω i, ω l)) :=
        (lintegral_map hF hm).symm
    _ = ∫⁻ p, Function.uncurry F p ∂(ν.prod ν) := by rw [hmap]
    _ = _ := lintegral_prod _ hF.aemeasurable

/-- Deletion step: conditioning on an event of probability at least `1/2`. -/
theorem lintegral_cond_sum_pairs_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {n : ℕ} (A : Set (Fin n → X))
    (hA : 2⁻¹ ≤ Measure.pi (fun _ : Fin n => ν) A) {F : X → X → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {b : ℝ≥0∞} (hb : ∀ x, ∫⁻ y, F x y ∂ν ≤ b) :
    ∫⁻ ω, ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), F (ω i) (ω l)
        ∂(Measure.pi (fun _ : Fin n => ν))[|A] ≤ 2 * ((n : ℝ≥0∞) ^ 2 * b) := by
  have hm : ∀ i l : Fin n, Measurable fun ω : Fin n → X => F (ω i) (ω l) := fun i l => by
    have hp : Measurable fun ω : Fin n → X => (ω i, ω l) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply l)
    exact hF.comp hp
  have hterm : ∀ i l : Fin n, i ≠ l → ∫⁻ ω, F (ω i) (ω l) ∂Measure.pi (fun _ : Fin n => ν) ≤ b := by
    intro i l hil
    rw [lintegral_pi_pair ν hil hF]
    calc ∫⁻ x, ∫⁻ y, F x y ∂ν ∂ν ≤ ∫⁻ _, b ∂ν := lintegral_mono fun x => hb x
      _ = b := by simp
  have hfull : ∫⁻ ω, ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), F (ω i) (ω l)
      ∂Measure.pi (fun _ : Fin n => ν) ≤ (n : ℝ≥0∞) ^ 2 * b := by
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun l _ => hm i l]
    calc ∑ i, ∫⁻ ω, ∑ l ∈ Finset.univ.filter (· ≠ i), F (ω i) (ω l) ∂Measure.pi (fun _ : Fin n => ν)
        = ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
            ∫⁻ ω, F (ω i) (ω l) ∂Measure.pi (fun _ : Fin n => ν) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_finsetSum _ fun l _ => hm i l]
      _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, b := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.sum_le_sum fun l hl => hterm i l (Finset.mem_filter.1 hl).2.symm).trans ?_
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (n : ℝ≥0∞) ^ 2 * b := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hinv : (Measure.pi (fun _ : Fin n => ν) A)⁻¹ ≤ 2 := by
    simpa using ENNReal.inv_le_inv.2 hA
  rw [ProbabilityTheory.cond, lintegral_smul_measure]
  calc (Measure.pi (fun _ : Fin n => ν) A)⁻¹ *
        ∫⁻ ω, ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), F (ω i) (ω l)
          ∂(Measure.pi fun _ : Fin n => ν).restrict A
      ≤ 2 * ∫⁻ ω, ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), F (ω i) (ω l)
          ∂Measure.pi (fun _ : Fin n => ν) := by
        gcongr
        exact Measure.restrict_le_self
    _ ≤ 2 * ((n : ℝ≥0∞) ^ 2 * b) := by gcongr

/-- The centre marginal of `cpLaw δ j ⊗ θ` has a bounded density. -/
theorem cpLaw_fst_lintegral_le {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ) [IsProbabilityMeasure θ]
      (h : Pos d → ℝ≥0∞), Measurable h →
        ∫⁻ y, h y.1.1 ∂((cpLaw δ j).prod θ) ≤ ENNReal.ofReal M * ∫⁻ x, h x := by
  have hδ' := hδ
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, hP1, -⟩ := hδ'
  obtain ⟨hj1, hj2⟩ := FailEnt.restr_factor j
  have hnn : ∀ x : Pos d, 0 ≤ δ.rC ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ δ.ρC with h | h
    · exact (hCpos x h).le
    · exact (hC0 x h).ge
  have hnnP : ∀ x : Pos d, 0 ≤ δ.rP ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ δ.ρP with h | h
    · exact (hPpos x h).le
    · exact (hP0 x h).ge
  have hcs : HasCompactSupport fun x : Pos d => δ.rC ‖x‖ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) δ.ρC) fun x hx => by
      apply hC0
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
  obtain ⟨Mc, hMc⟩ := hCs.continuous.bddAbove_range_of_hasCompactSupport hcs
  have hMcx : ∀ x : Pos d, δ.rC ‖x‖ ≤ Mc := fun x => hMc ⟨x, rfl⟩
  have hMc0 : 0 ≤ Mc := (hnn 0).trans (hMcx 0)
  set r : ℝ := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC
  have hZ := FailEnt.integral_ball_pos (d := d) δ.rC (r := r) (mul_pos (by linarith) hρC)
    (by nlinarith) hCs.continuous hnn hCpos
  have hZP := FailEnt.integral_ball_pos (d := d) δ.rP (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP)
    (mul_pos (by linarith) hρP) (by nlinarith) hPs.continuous hnnP hPpos
  set Z : ℝ := ∫ x in Metric.closedBall (0 : Pos d) r, δ.rC ‖x‖
  refine ⟨Mc / Z, div_nonneg hMc0 hZ.le, ?_⟩
  intro Θ _ θ _ h hh
  have hcp := FailEnt.cpLaw_eq_densLaw hδ j
  have := Impl.Deletion.isProbabilityMeasure_densLaw (FailEnt.isProbDens_restrDens δ.rP hPs.continuous hnnP hZP)
  have hle : ∀ x : Pos d, FailEnt.restrDens δ.rC r x ≤ Mc / Z := fun x =>
    FailEnt.restrDens_le δ.rC hMcx hMc0 hZ le_rfl x
  have hdens : densLaw (FailEnt.restrDens δ.rC r) ≤ ENNReal.ofReal (Mc / Z) • volume :=
    Measure.le_iff'.2 fun A => by
      simpa [Measure.smul_apply, smul_eq_mul] using Impl.Deletion.densLaw_le _ hle A
  calc ∫⁻ y, h y.1.1 ∂((cpLaw δ j).prod θ)
      = ∫⁻ x, ∫⁻ _t, h x.1 ∂θ ∂(cpLaw δ j) :=
        lintegral_prod _ (hh.comp (measurable_fst.comp measurable_fst)).aemeasurable
    _ = ∫⁻ x, h x.1 ∂(cpLaw δ j) := by
        congr 1; funext x; rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ _v, h x ∂densLaw (FailEnt.restrDens δ.rP ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP))
          ∂densLaw (FailEnt.restrDens δ.rC r) := by
        rw [hcp]; exact lintegral_prod _ (hh.comp measurable_fst).aemeasurable
    _ = ∫⁻ x, h x ∂densLaw (FailEnt.restrDens δ.rC r) := by
        congr 1; funext x; rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, h x ∂(ENNReal.ofReal (Mc / Z) • volume) := lintegral_mono' hdens le_rfl
    _ = ENNReal.ofReal (Mc / Z) * ∫⁻ x, h x := lintegral_smul_measure _ _

/-- Fv2 (`s = 0`, two-centre deletion, l.6402-6404). For the conditioned centre law of th:failure,
eventually in `n`, uniformly in the internal law `θ` and in `0 < ε ≤ 1/2`,
`E[Σ_i Σ_{l ≠ i} 1_{|C_i - C_l| < 2ε} (1 - log |C_i - C_l|)] ≤ K n² ε^d (1 + |log ε|)`. -/
theorem centre_log_deletion_zero (hd : 2 ≤ d) {δ : FailData d} (hδ : IsFailData d 0 δ) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ)
      [IsProbabilityMeasure θ], ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∫⁻ ω, ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
            ENNReal.ofReal (nearLog (2 * ε) ((ω i).1.1 - (ω l).1.1))
          ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod θ)[|{ω |
            IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
              (fun i => (ω i).1.1) (fun i => (ω i).1.2)}] ≤
          ENNReal.ofReal (K * n ^ 2 * (ε ^ d * (1 + |Real.log ε|))) := by
  obtain ⟨M, hM0, hM⟩ := cpLaw_fst_lintegral_le hδ j
  have := isProbabilityMeasure_cpLaw hδ j
  set V := (volume : Measure (Pos d)).real (Metric.ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨4 * M * V * 2 ^ d, by positivity, ?_⟩
  have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  filter_upwards [(FailEnt.allowed_zero_tendsto hd hδ j).eventually (lt_mem_nhds hlt)] with n hn
  intro Θ _ θ _ ε hε hε2
  have hA := FailEnt.allowed_zero_prod_eq δ j n θ
  have hR : 0 < 2 * ε := by linarith
  have hR1 : 2 * ε ≤ 1 := by linarith
  set b : ℝ := M * (V * (2 * ε) ^ d * (2 - Real.log (2 * ε))) with hbdef
  have hF : Measurable (Function.uncurry fun (x y : (Pos d × Pos d) × Θ) =>
      ENNReal.ofReal (nearLog (2 * ε) (x.1.1 - y.1.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearLog _).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
        (measurable_fst.comp (measurable_fst.comp measurable_snd))))
  have hb : ∀ x : (Pos d × Pos d) × Θ,
      ∫⁻ y, ENNReal.ofReal (nearLog (2 * ε) (x.1.1 - y.1.1)) ∂((cpLaw δ j).prod θ) ≤
        ENNReal.ofReal b := by
    intro x
    refine (hM θ (fun c' => ENNReal.ofReal (nearLog (2 * ε) (x.1.1 - c')))
      (ENNReal.measurable_ofReal.comp ((measurable_nearLog _).comp
        (measurable_const.sub measurable_id)))).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr
    exact lintegral_nearLog_sub_le (by omega) x.1.1 hR hR1
  clear_value b
  have hmain := lintegral_cond_sum_pairs_le ((cpLaw δ j).prod θ)
    {ω : Fin n → (Pos d × Pos d) × Θ | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄
      (grpSize d) n (fun i => (ω i).1.1) (fun i => (ω i).1.2)}
    (by rw [hA]; exact hn.le) hF hb
  refine hmain.trans (le_of_eq_of_le (b := ENNReal.ofReal (2 * ((n : ℝ) ^ 2 * b))) ?_
    (ENNReal.ofReal_le_ofReal ?_))
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  · -- `(2ε)^d (2 - log 2ε) ≤ 2^d ε^d · 2 (1 + |log ε|)`
    have hlog : Real.log (2 * ε) = Real.log 2 + Real.log ε := Real.log_mul two_ne_zero hε.ne'
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hle : 2 - Real.log (2 * ε) ≤ 2 * (1 + |Real.log ε|) := by
      rw [hlog]; linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log ε)]
    have hpow : (2 * ε) ^ d = 2 ^ d * ε ^ d := mul_pow _ _ _
    have hεd : 0 ≤ ε ^ d := by positivity
    calc 2 * ((n : ℝ) ^ 2 * b)
        = 2 * (n : ℝ) ^ 2 * M * V * (2 ^ d * ε ^ d) * (2 - Real.log (2 * ε)) := by
          rw [hbdef, ← hpow]; ring
      _ ≤ 2 * (n : ℝ) ^ 2 * M * V * (2 ^ d * ε ^ d) * (2 * (1 + |Real.log ε|)) := by gcongr
      _ = 4 * M * V * 2 ^ d * n ^ 2 * (ε ^ d * (1 + |Real.log ε|)) := by ring

end KineticRiesz.Impl.LaneG.Failure
