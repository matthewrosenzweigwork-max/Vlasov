import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsFix
import TerminalFieldCoulomb.Hierarchy.BarrierFixedChi

/-!
# Exhaustion data for the corrected split (`hier_smooth_regularity`; the corresponding source passage; A49(c), A52(3))

* `exists_cutoff_family_fd`: exhaustion cutoffs on any finite-dimensional normed space (the sup
  norm on `Fin k → Phase1` is not Euclidean), `‖Dχₙ‖ ≤ C/(n + 1)`.
* `exhaustionData_of_bounds`: `ExhaustionData` from a pointwise boundary domination
  `|bdₙ(r)| ≤ dₙ |h(r)|`, `dₙ ≤ C/(n + 1)`, and uniform `∫|a(r)| ≤ K`, `∫|h(r)| ≤ K'`.
* `lqBdMajor`, `abs_lqBd'_le`: `|bd′(χ)| ≤ ‖Dχ‖ · lqBdMajor` pointwise.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory

section Cutoff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Exhaustion cutoffs on a finite-dimensional normed space** (e.g. `Fin k → Phase1`, whose
sup norm is not Euclidean): `exists_cutoff_family` transported by `toEuclidean`. Smooth,
compactly supported, values in `[0, 1]`, `‖Dχₙ‖ ≤ C/(n + 1)`, `χₙ → 1` pointwise. -/
theorem exists_cutoff_family_fd : ∃ (χ : ℕ → X → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ n, ContDiff ℝ 2 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
    (∀ (n : ℕ) x, 0 ≤ χ n x) ∧ (∀ (n : ℕ) x, χ n x ≤ 1) ∧
    (∀ (n : ℕ) x, ‖fderiv ℝ (χ n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
    (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) := by
  obtain ⟨χ, C, hC, h2, hc, h0, h1, -, hD, ht⟩ :=
    exists_cutoff_family (X := EuclideanSpace ℝ (Fin (Module.finrank ℝ X)))
  set e : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) := toEuclidean
  refine ⟨fun n x => χ n (e x), C * ‖e.toContinuousLinearMap‖, mul_nonneg hC (norm_nonneg _),
    fun n => (h2 n).comp e.contDiff, fun n => (hc n).comp_homeomorph e.toHomeomorph,
    fun n x => h0 n _, fun n x => h1 n _, fun n x => ?_, fun x => ht _⟩
  have hd : HasFDerivAt (fun x => χ n (e x)) ((fderiv ℝ (χ n) (e x)).comp e.toContinuousLinearMap) x :=
    (((h2 n).differentiable (by norm_num)) (e x)).hasFDerivAt.comp x e.hasFDerivAt
  rw [hd.fderiv]
  calc ‖(fderiv ℝ (χ n) (e x)).comp e.toContinuousLinearMap‖ ≤
        ‖fderiv ℝ (χ n) (e x)‖ * ‖e.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C / ((n : ℝ) + 1) * ‖e.toContinuousLinearMap‖ := by gcongr; exact hD n _
    _ = C * ‖e.toContinuousLinearMap‖ / ((n : ℝ) + 1) := by ring

end Cutoff

section Package

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **`ExhaustionData` from uniform bounds** (A49(c), A52(3)): the boundary integrand is
dominated pointwise by `dₙ · |h(r)|` with `dₙ ≤ C/(n + 1)` (the cutoff-gradient bound) and a
majorant `h(r)` with `∫|h(r)| ≤ K'` uniformly on `[0, T]`; then `cₙ = C K'/(n + 1) → 0`. -/
theorem exhaustionData_of_bounds {T : ℝ} {χ : ℕ → X → ℝ} {u a : ℝ → X → ℝ}
    {bd : ℕ → ℝ → X → ℝ} (h0 : ∀ n x, 0 ≤ χ n x) (h1 : ∀ n x, χ n x ≤ 1)
    (ht : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) (hχm : ∀ n, Measurable (χ n))
    (hu : ∀ t ∈ Icc 0 T, Integrable (u t) μ)
    (hma : Measurable (uncurry a)) (hmbd : ∀ n, Measurable (uncurry (bd n)))
    (hia : ∀ r ∈ Icc 0 T, Integrable (a r) μ) (hKa : ∃ K : ℝ, ∀ r ∈ Icc 0 T, ∫ x, |a r x| ∂μ ≤ K)
    {d : ℕ → X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n x, d n x ≤ C / ((n : ℝ) + 1))
    {h : ℝ → X → ℝ} (hbd : ∀ n, ∀ r ∈ Icc 0 T, ∀ x, |bd n r x| ≤ d n x * |h r x|)
    (hih : ∀ r ∈ Icc 0 T, Integrable (h r) μ) {K' : ℝ}
    (hKh : ∀ r ∈ Icc 0 T, ∫ x, |h r x| ∂μ ≤ K') :
    ExhaustionData μ T χ u a bd := by
  have hslice : ∀ n r, Measurable (bd n r) := fun n r =>
    (hmbd n).comp (measurable_const.prodMk measurable_id)
  have hB := fun n r (hr : r ∈ Icc 0 T) => integral_abs_boundary_le (n := n) hC (hih r hr)
    (hslice n r).aestronglyMeasurable (hd n) (hbd n r hr) (hKh r hr)
  refine ⟨h0, h1, ht, hχm, hu, hma, hmbd, hia, hKa, fun n r hr => (hB n r hr).1,
    ⟨fun n => C / ((n : ℝ) + 1) * K', ?_, fun n r hr => (hB n r hr).2⟩⟩
  have : Tendsto (fun n : ℕ => C * K' * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * K' * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  ring

end Package

section Pointwise

variable {k : ℕ}

/-- The `Dχ`-free majorant of the corrected boundary integrand `lqBd'`. -/
noncomputable def lqBdMajor (ν : ℝ) (φ H : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1) (J C : (Fin k → Phase1) → Fin k → Space)
    (p₁ pΦ pG : ℝ → ℝ) (Z : Fin k → Phase1) : ℝ :=
  |ν| * ∑ i : Fin k, ∑ c : Fin 3, ‖velBasis i c‖ ^ 2 * ‖fderiv ℝ φ Z‖ * |pΦ (expWt φ H Z)| +
    |pG (expWt φ H Z)| * ‖rf Z‖ +
    Real.exp (φ Z) * |p₁ (expWt φ H Z)| * ‖fluxA ν H (rf Z) Z (J Z) (C Z)‖

theorem lqBdMajor_nonneg (ν : ℝ) (φ H : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1) (J C : (Fin k → Phase1) → Fin k → Space)
    (p₁ pΦ pG : ℝ → ℝ) (Z : Fin k → Phase1) : 0 ≤ lqBdMajor ν φ H rf J C p₁ pΦ pG Z := by
  unfold lqBdMajor; positivity

/-- **Pointwise boundary domination**: `|bd′(χ)| ≤ ‖Dχ‖ · lqBdMajor`. -/
theorem abs_lqBd'_le (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1) (J C : (Fin k → Phase1) → Fin k → Space)
    (p₁ pΦ pG : ℝ → ℝ) (Z : Fin k → Phase1) :
    |lqBd' ν φ H χ rf J C p₁ pΦ pG Z| ≤
      ‖fderiv ℝ χ Z‖ * lqBdMajor ν φ H rf J C p₁ pΦ pG Z := by
  unfold lqBd' lqBdMajor
  set Dχ := fderiv ℝ χ Z
  set Dφ := fderiv ℝ φ Z
  set F := expWt φ H Z
  have hab : ∀ v, |Dχ v| ≤ ‖Dχ‖ * ‖v‖ := fun v => by
    rw [← Real.norm_eq_abs]; exact Dχ.le_opNorm v
  have hφb : ∀ v, |Dφ v| ≤ ‖Dφ‖ * ‖v‖ := fun v => by
    rw [← Real.norm_eq_abs]; exact Dφ.le_opNorm v
  have t1 : |∑ i : Fin k, ∑ c : Fin 3, Dχ (velBasis i c) * Dφ (velBasis i c) * pΦ F| ≤
      ‖Dχ‖ * ∑ i : Fin k, ∑ c : Fin 3, ‖velBasis i c‖ ^ 2 * ‖Dφ‖ * |pΦ F| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul (hab (velBasis i c)) (hφb (velBasis i c)) (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right this (abs_nonneg (pΦ F))
    nlinarith [this]
  have t2 : |pG F * Dχ (rf Z)| ≤ ‖Dχ‖ * (|pG F| * ‖rf Z‖) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (hab (rf Z)) (abs_nonneg (pG F))
    linarith
  have t3 : |Real.exp (φ Z) * p₁ F * Dχ (fluxA ν H (rf Z) Z (J Z) (C Z))| ≤
      ‖Dχ‖ * (Real.exp (φ Z) * |p₁ F| * ‖fluxA ν H (rf Z) Z (J Z) (C Z)‖) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left (hab (fluxA ν H (rf Z) Z (J Z) (C Z)))
      (mul_nonneg (Real.exp_pos (φ Z)).le (abs_nonneg (p₁ F)))
    linarith
  have e : |-ν * ∑ i : Fin k, ∑ c : Fin 3, Dχ (velBasis i c) * Dφ (velBasis i c) * pΦ F| ≤
      ‖Dχ‖ * (|ν| * ∑ i : Fin k, ∑ c : Fin 3, ‖velBasis i c‖ ^ 2 * ‖Dφ‖ * |pΦ F|) := by
    rw [abs_mul, abs_neg]
    have := mul_le_mul_of_nonneg_left t1 (abs_nonneg ν)
    linarith
  calc _ ≤ |-ν * ∑ i : Fin k, ∑ c : Fin 3, Dχ (velBasis i c) * Dφ (velBasis i c) * pΦ F| +
        |pG F * Dχ (rf Z)| + |Real.exp (φ Z) * p₁ F * Dχ (fluxA ν H (rf Z) Z (J Z) (C Z))| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub (G := ℝ) _ _
    _ ≤ _ := by nlinarith [e, t2, t3]

end Pointwise

end TerminalFieldCoulomb.Hierarchy
