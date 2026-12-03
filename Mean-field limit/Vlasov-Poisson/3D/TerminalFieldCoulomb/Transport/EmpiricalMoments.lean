import Mathlib
import TerminalFieldCoulomb.Frozen.EmpiricalMeasure

/-!
# Mass errors of the empirical measure of an i.i.d. sample

For `Z₁,…,Z_N` i.i.d. with law `μ` and a measurable set `A`, the empirical mass
`p(ω) = N⁻¹ ∑ₖ 1_A(Z_k ω)` satisfies `E (p − μ(A))² ≤ μ(A)/N` (binomial variance).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Transport

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Empirical

variable {E : Type*} [MeasurableSpace E] {N : ℕ}

/-- Mass of a measurable set under the empirical measure. -/
theorem empiricalMeasure_apply (z : Fin N → E) {A : Set E} (hA : MeasurableSet A) :
    empiricalMeasure z A = (N : ℝ≥0∞)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ≥0∞)) (z i) := by
  unfold empiricalMeasure
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  simp [Measure.dirac_apply' _ hA]
  rfl

theorem empiricalMeasure_apply_real (hN : 0 < N) (z : Fin N → E) {A : Set E}
    (hA : MeasurableSet A) :
    empiricalMeasure z A =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (z i)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [empiricalMeasure_apply z hA, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
    ENNReal.ofReal_inv_of_pos hNpos]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : z i ∈ A <;> simp [h]

theorem isProbabilityMeasure_empiricalMeasure (hN : 0 < N) (z : Fin N → E) :
    IsProbabilityMeasure (empiricalMeasure z) := by
  refine ⟨?_⟩
  have h := empiricalMeasure_apply z (A := Set.univ) MeasurableSet.univ
  simp only [Set.indicator_univ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [h]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)

end Empirical

section SecondMoment

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]

/-- The `{0,1}`-valued indicator of the event `Z_k ∈ A`. -/
private noncomputable def ind (A : Set E) (Z : Ω → E) : Ω → ℝ :=
  fun ω => A.indicator (fun _ => (1 : ℝ)) (Z ω)

private theorem ind_memLp {A : Set E} (hA : MeasurableSet A) {Z : Ω → E} (hZ : AEMeasurable Z P) :
    MemLp (ind A Z) 2 P := by
  refine MemLp.of_bound ((measurable_const.indicator hA).comp_aemeasurable hZ).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω => ?_)
  by_cases h : Z ω ∈ A <;> simp [ind, h]

private theorem integral_ind {A : Set E} (hA : MeasurableSet A) {Z : Ω → E}
    (hZ : HasLaw Z μ P) : ∫ ω, ind A Z ω ∂P = μ.real A := by
  have : ∫ ω, ind A Z ω ∂P = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂(P.map Z) := by
    rw [integral_map hZ.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable]
    rfl
  rw [this, hZ.map_eq, integral_indicator_const _ hA]
  simp [measureReal_def]

private theorem ind_sq {A : Set E} (Z : Ω → E) : ind A Z ^ 2 = ind A Z := by
  funext ω
  by_cases h : Z ω ∈ A <;> simp [ind, h]

private theorem core (hN : 0 < N) (Z : Fin N → Ω → E)
    (hlaw : ∀ i, HasLaw (Z i) μ P) (hind : iIndepFun Z P) {A : Set E} (hA : MeasurableSet A) :
    Integrable (fun ω => ((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) - μ.real A) ^ 2) P ∧
    ∫ ω, ((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) - μ.real A) ^ 2 ∂P
      ≤ μ.real A / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ i, MemLp (ind A (Z i)) 2 P := fun i => ind_memLp hA (hlaw i).aemeasurable
  have hint : ∀ i, Integrable (ind A (Z i)) P := fun i => (hmem i).integrable (by norm_num)
  set S : Ω → ℝ := ∑ i, ind A (Z i) with hS
  have hSeq : ∀ ω, ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) = S ω := by
    intro ω; simp [hS, ind]
  have hSmeas : AEMeasurable S P := by
    refine Finset.aemeasurable_sum _ fun i _ => ?_
    exact ((measurable_const.indicator hA).comp_aemeasurable (hlaw i).aemeasurable)
  have hES : ∫ ω, S ω ∂P = N * μ.real A := by
    rw [hS]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => hint i]
    simp [integral_ind hA (hlaw _)]
  have hind' : iIndepFun (fun i => ind A (Z i)) P :=
    hind.comp (fun _ => A.indicator (fun _ => (1 : ℝ))) (fun _ => measurable_const.indicator hA)
  have hvarS : variance S P = ∑ i, variance (ind A (Z i)) P := by
    have := IndepFun.variance_sum (μ := P) (s := Finset.univ) (X := fun i => ind A (Z i))
      (fun i _ => hmem i) (fun i _ j _ hij => hind'.indepFun hij)
    simpa [hS] using this
  have hvar1 : ∀ i, variance (ind A (Z i)) P ≤ μ.real A := by
    intro i
    refine (variance_le_expectation_sq ((hmem i).aestronglyMeasurable)).trans ?_
    rw [ind_sq]
    exact (integral_ind hA (hlaw i)).le
  have hvarS' : variance S P ≤ N * μ.real A := by
    rw [hvarS]
    calc ∑ i, variance (ind A (Z i)) P ≤ ∑ _i : Fin N, μ.real A :=
          Finset.sum_le_sum fun i _ => hvar1 i
      _ = N * μ.real A := by simp
  set p : Ω → ℝ := fun ω => (N : ℝ)⁻¹ * S ω with hp
  have hEp : ∫ ω, p ω ∂P = μ.real A := by
    rw [hp, integral_const_mul, hES]
    field_simp
  have hvp : variance p P = (N : ℝ)⁻¹ ^ 2 * variance S P := variance_const_mul _ _ _
  have hvpe : variance p P = ∫ ω, (p ω - μ.real A) ^ 2 ∂P := by
    rw [variance_eq_integral (hSmeas.const_mul _)]
    rw [show P[p] = μ.real A from hEp]
  have hSmem : MemLp S 2 P := by
    rw [hS]; exact memLp_finsetSum' _ fun i _ => hmem i
  have hint2 : Integrable (fun ω => (p ω - μ.real A) ^ 2) P :=
    ((hSmem.const_mul (N : ℝ)⁻¹).sub (memLp_const (μ.real A))).integrable_sq
  refine ⟨by simpa only [hSeq, hp] using hint2, ?_⟩
  calc ∫ ω, ((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) - μ.real A) ^ 2 ∂P
      = ∫ ω, (p ω - μ.real A) ^ 2 ∂P := by simp only [hSeq, hp]
    _ = variance p P := hvpe.symm
    _ = (N : ℝ)⁻¹ ^ 2 * variance S P := hvp
    _ ≤ (N : ℝ)⁻¹ ^ 2 * (N * μ.real A) := by gcongr
    _ = μ.real A / N := by field_simp

/-- **Binomial variance bound.** -/
theorem integral_sq_empirical_mass_sub_le (hN : 0 < N) (Z : Fin N → Ω → E)
    (hlaw : ∀ i, HasLaw (Z i) μ P) (hind : iIndepFun Z P) {A : Set E} (hA : MeasurableSet A) :
    ∫ ω, ((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) - μ.real A) ^ 2 ∂P
      ≤ μ.real A / N :=
  (core hN Z hlaw hind hA).2

/-- Lower-integral form of the binomial variance bound. -/
theorem lintegral_ofReal_sq_empirical_mass_sub_le (hN : 0 < N) (Z : Fin N → Ω → E)
    (hlaw : ∀ i, HasLaw (Z i) μ P) (hind : iIndepFun Z P) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω, ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω)
      - μ.real A) ^ 2) ∂P ≤ ENNReal.ofReal (μ.real A / N) := by
  obtain ⟨hi, hle⟩ := core hN Z hlaw hind hA
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

end SecondMoment



end TerminalFieldCoulomb.Transport
