module
public import KineticRiesz.Pro.PrManyOwnTail
public import KineticRiesz.Pro.PrManySeparationWeight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import KineticRiesz.Impl.LaneA.ThClassEntropy

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- Combine the actual clipped variance and unclipped correction. A deterministic
same-grid modulus may tend to zero at any speed. Taking the window at least
the stochastic scale avoids imposing an additional rate assumption on it. -/
theorem physical_deviation_event {X : Type*} [MeasurableSpace X] (P : Measure X)
    {H Y R : X → ℝ} (hm : Measurable R) (hr0 : ∀ x, 0 ≤ R x)
    {v E B r : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hphys : ∀ᵐ x ∂P, |H x-Y x| ≤ B+R x)
    (hb : |v-E| ≤ r) :
    P {x | 3*r+B < |H x-E|} ≤
      P {x | r ≤ |Y x-v|} +
        (∫⁻ x, ENNReal.ofReal (R x) ∂P) / ENNReal.ofReal r := by
  have hrm : MeasurableSet {x | r ≤ R x} := measurableSet_le measurable_const hm
  have hmark :
      P {x | r ≤ R x} ≤ (∫⁻ x, ENNReal.ofReal (R x) ∂P) / ENNReal.ofReal r := by
    have h := meas_ge_le_lintegral_div (μ := P) hm.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
    have he : {x | ENNReal.ofReal r ≤ ENNReal.ofReal (R x)} = {x | r ≤ R x} := by
      ext x
      exact ENNReal.ofReal_le_ofReal_iff (hr0 x)
    rwa [he] at h
  calc
    _ ≤ P ({x | r ≤ |Y x-v|} ∪ {x | r ≤ R x}) := by
      apply measure_mono_ae
      filter_upwards [hphys] with x hx
      intro h
      by_contra! hn
      have h₁ := abs_sub_le (H x) (Y x) E
      have h₂ := abs_sub_le (Y x) v E
      have hn₁ : |Y x-v| < r := lt_of_not_ge fun h' => hn (Or.inl h')
      have hn₂ : R x < r := lt_of_not_ge fun h' => hn (Or.inr h')
      exact (not_lt_of_ge (show |H x-E| ≤ 3*r+B by linarith only [h₁,h₂,hb,hx,hn₁,hn₂])) h
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl hmark)

/-- Conditional bound passes through the true, possibly correlated gauge-noise law. -/
theorem conditional_event_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (P : Measure X) (ν : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {B : Set (X × U)} (hB : MeasurableSet B) {C : ℝ≥0∞}
    (he : ∀ᵐ u ∂ν, P {z | (z,u) ∈ B} ≤ C) :
    (P.prod ν) B ≤ C := by
  rw [Measure.prod_apply_symm hB]
  exact (lintegral_mono_ae he).trans_eq (by simp)

/-- Nonempty polynomial margin for the stochastic energy window. The three
exponents are, respectively, the clipped variance, physical clipping tail and
the correction cost of undoing the representative trimming. -/
theorem energy_scales {p : ℝ} (hp : 1 < p) (hp' : p ≤ 3/2) :
    ∃ a b γ : ℝ, 0 < a ∧ 0 < b ∧ 0 < γ ∧
      2*a + 2*b + γ < 1 ∧ b+γ < a*(p-1) ∧ γ < 1 ∧
      a+b < 1 := by
  refine ⟨1/8,(p-1)/32,(p-1)/32,by norm_num,
    by positivity,by positivity,?_,?_,?_,?_⟩ <;> linarith

/-- Concrete log/KL likelihood accounting in the representative dimension n.
The noise law is kept unchanged. The event need not split by either factor. -/
theorem physical_rare_transfer {X U : ℕ → Type*} [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSpace (U j)] (P Q : (j : ℕ) → Measure (X j))
    (ν : (j : ℕ) → Measure (U j)) [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (Q j)] [∀ j, IsProbabilityMeasure (ν j)]
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk : Tendsto (fun j => InformationTheory.klDiv (P j) (Q j) /
      ENNReal.ofReal (Real.log (n j))) atTop (𝓝 0))
    {B : (j : ℕ) → Set (X j × U j)} (hB : ∀ j, MeasurableSet (B j))
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (hrare : ∀ᶠ j in atTop, ((Q j).prod (ν j)) (B j) ≤
      ENNReal.ofReal (C*(n j:ℝ)^(-γ))) :
    Tendsto (fun j => ((P j).prod (ν j)) (B j)) atTop (𝓝 0) := by
  obtain ⟨D,hDP,hDQ,hDt⟩ :=
    KineticRiesz.Impl.LaneA.ThClass.exists_sublaw_of_klDiv P Q n (tendsto_natCast_atTop_atTop.comp hn) hk (δ := γ/2) (by positivity)
  have hpw : Tendsto (fun j => C*(n j:ℝ)^(-(γ/2))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by positivity : 0 < γ/2)).comp
      (tendsto_natCast_atTop_atTop.comp hn)).const_mul C
    simpa only [Function.comp_apply,mul_zero] using h
  have hpw' := ENNReal.tendsto_ofReal hpw
  rw [ENNReal.ofReal_zero] at hpw'
  refine likelihood_with_noise P Q D ν (fun j => (n j:ℝ≥0∞)^(γ/2)) hDP hDQ hDt B hB ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hpw' (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hrare,hn.eventually (eventually_gt_atTop 0)] with j hj hnj
  have hx : (0:ℝ) < n j := by exact_mod_cast hnj
  refine (mul_le_mul' le_rfl hj).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hx.le (by positivity : 0 ≤ γ/2),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
    show (n j:ℝ)^(γ/2) * (C*(n j:ℝ)^(-γ)) = C*(n j:ℝ)^(-(γ/2)) by
      rw [mul_left_comm,←Real.rpow_add hx]; ring_nf]

end KineticRiesz.Pro.PrMany
