import Mathlib
import TerminalFieldCoulomb.Frozen.Wasserstein
import TerminalFieldCoulomb.Frozen.PathSpace

/-!
# Elementary API for the frozen `wasserstein`

(a) coupling upper bound, (b) Lipschitz pushforward, (c) `W₁ ≤ W₂` on probability measures,
(e) time evaluation on path space is `1`-Lipschitz.
-/

namespace TerminalFieldCoulomb.Transport

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section General

variable {X : Type*} [MeasurableSpace X] [EDist X]

/-- (a) Every coupling bounds the Wasserstein distance from above. -/
theorem wasserstein_le_eLpNorm {p : ℝ≥0∞} {π : Measure (X × X)} {μ ν : Measure X}
    (h : IsCoupling π μ ν) :
    wasserstein p μ ν ≤ eLpNorm (fun z : X × X => edist z.1 z.2) p π :=
  iInf₂_le π h

/-- A bound valid on every coupling bounds `wasserstein` from below. -/
theorem le_wasserstein {p a : ℝ≥0∞} {μ ν : Measure X}
    (h : ∀ π, IsCoupling π μ ν → a ≤ eLpNorm (fun z : X × X => edist z.1 z.2) p π) :
    a ≤ wasserstein p μ ν :=
  le_iInf₂ h

end General

section Pushforward

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A coupling pushed forward by `F × F` couples the pushforwards. -/
theorem isCoupling_map {F : X → Y} (hF : Measurable F) {π : Measure (X × X)} {μ ν : Measure X}
    (h : IsCoupling π μ ν) :
    IsCoupling (π.map (Prod.map F F)) (μ.map F) (ν.map F) := by
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    simp only [Measure.fst]
    rw [Measure.map_map measurable_fst (hF.prodMap hF), Measure.map_map hF measurable_fst]
    rfl
  · rw [← h.2]
    simp only [Measure.snd]
    rw [Measure.map_map measurable_snd (hF.prodMap hF), Measure.map_map hF measurable_snd]
    rfl

end Pushforward

section Lipschitz

variable {X Y : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableSpace Y]
  [PseudoEMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- (b) Pushforward by an `L`-Lipschitz measurable map (`L ≠ 0`) multiplies `wasserstein` by at
most `L`, for every exponent `p`. (`L = 0` is excluded: for measures of different mass the
left side is `⊤` and `0 * ⊤ = 0`.) -/
theorem wasserstein_map_le {F : X → Y} {L : ℝ≥0} (hL0 : L ≠ 0)
    (hF : Measurable F) (hLip : LipschitzWith L F) (p : ℝ≥0∞) (μ ν : Measure X) :
    wasserstein p (μ.map F) (ν.map F) ≤ L * wasserstein p μ ν := by
  have hmul : (L : ℝ≥0∞) * wasserstein p μ ν = ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
      (L : ℝ≥0∞) * eLpNorm (fun z : X × X => edist z.1 z.2) p π := by
    unfold wasserstein
    rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hL0) ENNReal.coe_ne_top]
    refine iInf_congr fun π => ?_
    rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hL0) ENNReal.coe_ne_top]
  rw [hmul]
  refine le_iInf₂ fun π hπ => ?_
  refine (wasserstein_le_eLpNorm (isCoupling_map hF hπ)).trans ?_
  have hmeas : AEStronglyMeasurable (fun z : Y × Y => edist z.1 z.2)
      (π.map (Prod.map F F)) :=
    (measurable_edist).aestronglyMeasurable
  rw [eLpNorm_map_measure hmeas (hF.prodMap hF).aemeasurable]
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := L)
    (f := (fun z : Y × Y => edist z.1 z.2) ∘ Prod.map F F)
    (g := fun z : X × X => edist z.1 z.2) (μ := π)
    (hmeas.comp_aemeasurable (hF.prodMap hF).aemeasurable)
    (Filter.Eventually.of_forall fun z => by
      simpa using hLip.edist_le_mul z.1 z.2) p
  simpa [ENNReal.smul_def] using h

end Lipschitz

section Exponent

variable {X : Type*} [MeasurableSpace X] [EDist X]

omit [EDist X] in
/-- A coupling of a probability measure with any measure is a probability measure. -/
theorem isProbabilityMeasure_of_isCoupling {π : Measure (X × X)} {μ ν : Measure X}
    [IsProbabilityMeasure μ] (h : IsCoupling π μ ν) : IsProbabilityMeasure π := by
  refine ⟨?_⟩
  have h1 : π.fst Set.univ = π Set.univ := by
    rw [Measure.fst_apply MeasurableSet.univ]; rfl
  rw [← h1, h.1]
  exact measure_univ

/-- Monotonicity in the exponent for a probability first marginal. -/
theorem wasserstein_mono {p q : ℝ≥0∞} (hpq : p ≤ q) (μ ν : Measure X) [IsProbabilityMeasure μ] :
    wasserstein p μ ν ≤ wasserstein q μ ν := by
  refine le_iInf₂ fun π hπ => ?_
  have := isProbabilityMeasure_of_isCoupling hπ
  exact (wasserstein_le_eLpNorm hπ).trans (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- (c) `W₁ ≤ W₂` for probability measures. -/
theorem wasserstein_one_le_two (μ ν : Measure X) [IsProbabilityMeasure μ] :
    wasserstein 1 μ ν ≤ wasserstein 2 μ ν :=
  wasserstein_mono (by norm_num) μ ν

end Exponent

section PathEval

/-- (e) Evaluation at time `t`, `e_t : C([0,T]; Phase) → Phase`. -/
def evalAt (T : ℝ) (t : Set.Icc (0 : ℝ) T) : PathSpace T → Phase := fun f => f t

/-- (e) Evaluation at a time is `1`-Lipschitz for the supremum distance. -/
theorem evalAt_lipschitz (T : ℝ) (t : Set.Icc (0 : ℝ) T) : LipschitzWith 1 (evalAt T t) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  simpa [evalAt] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) t

/-- Evaluation at a time is continuous, hence measurable for the Borel structure. -/
theorem measurable_evalAt (T : ℝ) (t : Set.Icc (0 : ℝ) T) : Measurable (evalAt T t) :=
  (evalAt_lipschitz T t).continuous.measurable

/-- (e) Evaluation at a time does not increase `wasserstein`, for every exponent `p`. -/
theorem wasserstein_map_evalAt_le (T : ℝ) (t : Set.Icc (0 : ℝ) T) (p : ℝ≥0∞)
    (μ ν : Measure (PathSpace T)) :
    wasserstein p (μ.map (evalAt T t)) (ν.map (evalAt T t)) ≤ wasserstein p μ ν := by
  simpa using wasserstein_map_le (L := 1) one_ne_zero (measurable_evalAt T t)
    (evalAt_lipschitz T t) p μ ν

end PathEval

end TerminalFieldCoulomb.Transport
