module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Basic

/-!
# th:class TC-20 probability core, author A (l.4868-4907)

* `measure_le_sublaw`: if `R' ≤ R` and `R' ≤ w • ν`, then `R E ≤ (R univ - R' univ) + w ν E`.
  This is the source's `R_n(E) ≤ 1 - R'_n(univ) + n^δ ν_0(E)` (l.4900).
* `tendsto_measure_of_sublaw`: the sequence version. If `R' j univ → 1` and `w j ν j (E j) → 0`, then `R j (E j) → 0`.
* `pi_chebyshev`: Chebyshev for `∑ ω_i g_i(Z_i)` under an i.i.d. product law with `|g_i| ≤ 1`. The
  variance is `≤ ∑ ω_i²` (l.4892-4894).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

theorem measure_le_sublaw {X : Type*} [MeasurableSpace X] {R R' ν : Measure X} [IsFiniteMeasure R]
    {w : ℝ≥0∞} (hR : R' ≤ R) (hw : R' ≤ w • ν) {E : Set X} (hE : MeasurableSet E) :
    R E ≤ (R Set.univ - R' Set.univ) + w * ν E := by
  have hfin : R' Set.univ ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top R _) (hR _)
  have key : R E + R' Set.univ ≤ R' E + R Set.univ := by
    rw [← measure_add_measure_compl (μ := R') hE, ← measure_add_measure_compl (μ := R) hE]
    calc R E + (R' E + R' Eᶜ) = R' E + (R E + R' Eᶜ) := by ring
      _ ≤ R' E + (R E + R Eᶜ) := by gcongr
  have hle : R' Set.univ ≤ R Set.univ := hR _
  have h1 : R E ≤ R' E + (R Set.univ - R' Set.univ) := by
    calc R E = R E + R' Set.univ - R' Set.univ :=
          ((ENNReal.cancel_of_ne hfin).add_tsub_cancel_right).symm
      _ ≤ R' E + R Set.univ - R' Set.univ := tsub_le_tsub key le_rfl
      _ = R' E + (R Set.univ - R' Set.univ) := (ENNReal.cancel_of_ne hfin).add_tsub_assoc_of_le hle _
  have h2 : R' E ≤ w * ν E := by
    have := hw E
    simpa [Measure.smul_apply, smul_eq_mul] using this
  calc R E ≤ R' E + (R Set.univ - R' Set.univ) := h1
    _ ≤ w * ν E + (R Set.univ - R' Set.univ) := by gcongr
    _ = (R Set.univ - R' Set.univ) + w * ν E := add_comm _ _

theorem tendsto_measure_of_sublaw {X : ℕ → Type*} [∀ j, MeasurableSpace (X j)]
    (R R' ν : (j : ℕ) → Measure (X j)) [∀ j, IsProbabilityMeasure (R j)] (w : ℕ → ℝ≥0∞)
    (hR : ∀ j, R' j ≤ R j) (hw : ∀ j, R' j ≤ w j • ν j)
    (hmass : Tendsto (fun j => R' j Set.univ) atTop (𝓝 1))
    (E : (j : ℕ) → Set (X j)) (hE : ∀ j, MeasurableSet (E j))
    (hsmall : Tendsto (fun j => w j * ν j (E j)) atTop (𝓝 0)) :
    Tendsto (fun j => R j (E j)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun j => (1 : ℝ≥0∞) - R' j Set.univ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hmass
      (Or.inl ENNReal.one_ne_top)
    simpa using this
  have hup : Tendsto (fun j => ((1 : ℝ≥0∞) - R' j Set.univ) + w j * ν j (E j)) atTop (𝓝 0) := by
    simpa using hsub.add hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun j => bot_le)
    (fun j => ?_)
  have := measure_le_sublaw (hR j) (hw j) (hE j)
  simpa [measure_univ] using this

theorem pi_chebyshev {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : ι → Ω → ℝ) (hgm : ∀ i, Measurable (g i))
    (hgb : ∀ i x, |g i x| ≤ 1) (ω : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : ι => μ)
        {Z | ε ≤ |∑ i, ω i * g i (Z i) - ∑ i, ω i * ∫ x, g i x ∂μ|} ≤
      ENNReal.ofReal ((∑ i, ω i ^ 2) / ε ^ 2) := by
  set Xf : ι → Ω → ℝ := fun i x => ω i * g i x with hXf
  have hXm : ∀ i, MemLp (Xf i) 2 μ := fun i =>
    MemLp.of_bound ((hgm i).const_mul (ω i)).aestronglyMeasurable (|ω i|)
      (Filter.Eventually.of_forall fun x => by
        simp only [hXf, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hgb i x))
  set S : (ι → Ω) → ℝ := ∑ i, fun Z => Xf i (Z i) with hS
  have hSapp : ∀ Z, S Z = ∑ i, ω i * g i (Z i) := fun Z => by simp [hS, hXf, Finset.sum_apply]
  have hSm : MemLp S 2 (Measure.pi fun _ : ι => μ) := by
    refine memLp_finsetSum' _ fun i _ => ?_
    exact (hXm i).comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i)
  have hmean : (Measure.pi fun _ : ι => μ)[S] = ∑ i, ω i * ∫ x, g i x ∂μ := by
    simp only [hS, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_comp_eval (μ := fun _ : ι => μ) (f := Xf i)
        ((hgm i).const_mul (ω i)).aestronglyMeasurable, hXf, integral_const_mul]
    · exact ((hXm i).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι => μ) i)).integrable one_le_two
  have hvar : variance S (Measure.pi fun _ : ι => μ) ≤ ∑ i, ω i ^ 2 := by
    rw [hS, variance_sum_pi hXm]
    refine Finset.sum_le_sum fun i _ => ?_
    show variance (fun x => ω i * g i x) μ ≤ ω i ^ 2
    rw [variance_const_mul]
    have hb : variance (g i) μ ≤ ((1 - (-1)) / 2) ^ 2 :=
      variance_le_sq_of_bounded (Filter.Eventually.of_forall fun x => abs_le.1 (hgb i x))
        (hgm i).aemeasurable
    norm_num at hb
    nlinarith [sq_nonneg (ω i)]
  have hcheb := meas_ge_le_variance_div_sq hSm hε
  rw [hmean] at hcheb
  have hset : {Z : ι → Ω | ε ≤ |∑ i, ω i * g i (Z i) - ∑ i, ω i * ∫ x, g i x ∂μ|} =
      {Z | ε ≤ |S Z - ∑ i, ω i * ∫ x, g i x ∂μ|} := by
    ext Z; simp only [Set.mem_ofPred_eq, hSapp]
  rw [hset]
  exact hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg ε)))

end KineticRiesz.Impl.LaneA.ThClass
