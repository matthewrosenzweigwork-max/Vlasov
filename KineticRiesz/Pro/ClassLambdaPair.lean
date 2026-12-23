module

public import KineticRiesz.Pro.ClassMean

public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Impl.LaneB.LemStatsD1

/-! TC-16. For p=2 we take r=1 and b just below 2. For p≥3 we
take b=a+1 and r strictly below p/b. The same conditional estimate
therefore covers the two regimes. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF
variable {d q n : ℕ} {hq : 2 * q ≤ d}

def invDist (hq : 2 * q ≤ d) (b : ℝ) (z y : Phase d) : ℝ :=
  gridDist q hq z.1 y.1 ^ (-b)

lemma invDist_meas (hq : 2 * q ≤ d) (b : ℝ) :
    Measurable (Function.uncurry (invDist hq b)) :=
  ((continuous_gridDist q hq).measurable.comp
    (show Measurable (fun p : Phase d × Phase d => (p.1.1, p.2.1)) by fun_prop)).pow_const (-b)

lemma invDist_nn (hq : 2 * q ≤ d) (b : ℝ) (z y : Phase d) : 0 ≤ invDist hq b z y :=
  Real.rpow_nonneg (gridDist_nonneg _ _ _ _) _

lemma invDist_moment (hq : 2 * q ≤ d) {b r Rr R M : ℝ} (hRr : 0 ≤ Rr)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hr : 1 ≤ r) (hbr : b * r < ((d - q : ℕ) : ℝ)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ z : Phase d, (∀ k, planeRadius q hq k z.1 ≤ Rr) →
      ∀ f : Phase d → ℝ, Measurable f → IsProbabilityMeasure (densMeas f) →
      (∀ y, f y ≤ M) → (∀ y, f y ≠ 0 → ‖y.2‖ ≤ R) →
      ∫⁻ y, ‖invDist hq b z y‖ₑ ^ r ∂densMeas f ≤ B := by
  refine ⟨1 + ENNReal.ofReal
        (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
            (volume (Metric.closedBall (0 : Pos d) R)).toReal * 2 ^ (b * r) /
          (1 - (2 : ℝ) ^ (b * r - ((d - q : ℕ) : ℝ)))),
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩, ?_⟩
  intro z hz f hf hp hfm hfr
  have hr0 : 0 ≤ r := by linarith
  have ht := lintegral_gridDist_rpow_neg_le q hq z.1 hRr hz hM hf hfm hfr (mul_nonneg hb hr0) hbr
  rw [measure_univ] at ht
  refine le_of_eq_of_le (lintegral_congr fun y => ?_) ht
  rw [← ofReal_rpow_norm _ hr0, Real.norm_of_nonneg (invDist_nn _ _ _ _), invDist,
      ← Real.rpow_mul (gridDist_nonneg _ _ _ _), neg_mul]

lemma scalar_centered_moment {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin n)
    (g : E → ℝ) (hm : Measurable g) {B C : ℝ≥0∞} (hB : B ≠ ⊤)
    (h1 : ∀ j, ∫⁻ y, ‖g y‖ₑ ∂μ j ≤ B)
    {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2) (hrm : ∀ j, ∫⁻ y, ‖g y‖ₑ ^ r ∂μ j ≤ C) :
    ∫⁻ Z, ‖∑ j ∈ Finset.univ.erase i, (g (Z j) - ∫ y, g y ∂μ j)‖ₑ ^ r ∂Measure.pi μ ≤
      (n : ℝ≥0∞) * (2 ^ r * (2 ^ (r - 1) * (C + B ^ r))) := by
  let F (j : Fin n) (y : E) := g y - ∫ y, g y ∂μ j
  have hFm (j) : Measurable (F j) := hm.sub measurable_const
  have hgi (j) : Integrable g (μ j) := ⟨hm.aestronglyMeasurable, (h1 j).trans_lt hB.lt_top⟩
  have h := Impl.LaneB.LemStats.cond_singlemoment μ (Finset.univ.erase i)
    (fun j Z => F j (Z j)) r hr hr'
    (fun j _ => ((hFm j).comp (measurable_pi_apply j)).aestronglyMeasurable)
    (fun j _ z z' he _ => by rw [he])
    (fun j _ => Eventually.of_forall fun Z => by
      simp only [Function.update_self, F]
      refine ⟨(hgi j).sub (integrable_const _), ?_⟩
      rw [integral_sub (hgi j) (integrable_const _)]
      simp)
  let K := (2 : ℝ≥0∞) ^ (r - 1) * (C + B ^ r)
  have hF (j : Fin n) : ∫⁻ Z, ‖F j (Z j)‖ₑ ^ r ∂Measure.pi μ ≤ K := by
    have hpush : ∫⁻ Z, ‖F j (Z j)‖ₑ ^ r ∂Measure.pi μ = ∫⁻ y, ‖F j y‖ₑ ^ r ∂μ j := by
      rw [← (measurePreserving_eval μ j).map_eq,
        lintegral_map ((hFm j).enorm.pow_const r) (measurable_pi_apply j)]
    rw [hpush]
    have hc := lintegral_centered_rpow_le (μ j) g 1 hr
    simp only [one_smul, enorm_one, ENNReal.one_rpow, one_mul, measure_univ] at hc
    exact hc.trans (mul_le_mul_right (add_le_add (hrm j)
      (ENNReal.rpow_le_rpow (h1 j) (by linarith))) _)
  refine h.trans ?_
  calc
    _ ≤ (2 : ℝ≥0∞) ^ r * ∑ _j ∈ Finset.univ.erase i, K :=
      mul_le_mul_right (Finset.sum_le_sum fun j _ => hF j) _
    _ ≤ (2 : ℝ≥0∞) ^ r * ∑ _j : Fin n, K :=
      mul_le_mul_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)) _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm]


def centeredRow (hq : 2 * q ≤ d) (b : ℝ) (μ : Fin n → Measure (Phase d))
    (i : Fin n) (z : Phase d) (Z : Fin n → Phase d) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (invDist hq b z (Z j) - ∫ y, invDist hq b z y ∂μ j)

lemma centeredRow_meas (hq : 2 * q ≤ d) (b : ℝ)
    (μ : Fin n → Measure (Phase d)) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin n) :
    Measurable (fun Z => centeredRow hq b μ i (Z i) Z) := by
  unfold centeredRow
  exact Finset.measurable_fun_sum _ fun j _ => centered_measurable (invDist_meas hq b) (μ j) i j

lemma centeredRow_update (hq : 2 * q ≤ d) (b : ℝ) (μ : Fin n → Measure (Phase d)) (i : Fin n)
    (z : Phase d) (Z : Fin n → Phase d) :
    centeredRow hq b μ i z (Function.update Z i z) = centeredRow hq b μ i z Z := by
  unfold centeredRow
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end KineticRiesz.Pro.Class
