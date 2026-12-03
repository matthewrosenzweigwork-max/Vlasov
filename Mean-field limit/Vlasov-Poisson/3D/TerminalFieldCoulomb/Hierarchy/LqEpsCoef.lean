import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsScalar
import TerminalFieldCoulomb.Hierarchy.LqEpsSlice

/-!
# Coefficient form of `lqEllAt` and the dominated-convergence step (node `hier_smooth_regularity`)

`lqBulk = lqCb1 · p₁(F) + lqCb2 · p₂(F)` with `ε`-independent coefficients; each integral of
`lqEllAt` is `∫ (coefficient) · p(F)`; pointwise bounds of the coefficients and the DCT lemmas
`dct_one`, `dct_two` (compact support of the coefficients, uniform bounds on `|F| ≤ R`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section DCT

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X}

theorem integrable_coef_p (hK : IsCompact K) {a : X → ℝ} {c : ℝ} (hm : Measurable a)
    (hz : ∀ z, z ∉ K → a z = 0) (hb : ∀ᵐ z ∂μ, |a z| ≤ c) {F : X → ℝ} (hF : Continuous F)
    {R C : ℝ} (hFR : ∀ z ∈ K, |F z| ≤ R) {p : ℝ → ℝ} (hp : Continuous p)
    (hpb : ∀ x, |x| ≤ R → |p x| ≤ C) : Integrable (fun z => a z * p (F z)) μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hfin : Integrable (K.indicator fun _ => c * C) μ :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)
  refine Integrable.mono' hfin (hm.mul (hp.measurable.comp hF.measurable)).aestronglyMeasurable ?_
  filter_upwards [hb] with z h1
  by_cases h : z ∈ K
  · rw [indicator_of_mem h, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 (hpb _ (hFR z h)) (abs_nonneg _) ((abs_nonneg _).trans h1)
  · rw [indicator_of_notMem h, hz z h]; simp

/-- Dominated convergence for a four-term integrand `∑ aⱼ(z) pⱼ(ε, F z)` (compact support,
uniform bounds on `|F| ≤ R`, pointwise convergence for `F ≥ 0`). -/
theorem dct_four (hK : IsCompact K) {a : Fin 4 → X → ℝ} {c : Fin 4 → ℝ}
    (hm : ∀ j, Measurable (a j)) (hz : ∀ j z, z ∉ K → a j z = 0)
    (hb : ∀ j, ∀ᵐ z ∂μ, |a j z| ≤ c j)
    {F : X → ℝ} (hF : Continuous F) {R C : ℝ} (hC : 0 ≤ C) (hFR : ∀ z ∈ K, |F z| ≤ R)
    (hF0 : ∀ z ∈ K, 0 ≤ F z) {p : Fin 4 → ℝ → ℝ → ℝ} {p' : Fin 4 → ℝ → ℝ}
    (hc' : ∀ j, ∀ ε ∈ Ioc (0 : ℝ) 1, Continuous (p j ε))
    (hpb : ∀ j, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x, |x| ≤ R → |p j ε x| ≤ C)
    (hl : ∀ j, ∀ x, 0 ≤ x → Tendsto (fun ε => p j ε x) (𝓝[>] 0) (𝓝 (p' j x))) :
    Tendsto (fun ε => ∫ z, ∑ j, a j z * p j ε (F z) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ z, ∑ j, a j z * p' j (F z) ∂μ)) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, |∫ z, ∑ j, a j z * p j ε (F z) ∂μ| ≤
        |(∑ j, |c j|) * C| * (μ K).toReal := by
  refine dct_compact (μ := μ) hK (g := fun ε z => ∑ j, a j z * p j ε (F z))
    (g0 := fun z => ∑ j, a j z * p' j (F z)) (c := (∑ j, |c j|) * C) ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    exact (Finset.measurable_sum _ fun j _ =>
      (hm j).mul ((hc' j ε hε).measurable.comp hF.measurable)).aestronglyMeasurable
  · intro ε z hz'; simp [hz _ z hz']
  · intro ε hε
    filter_upwards [ae_all_iff.2 hb] with z h1
    by_cases hz' : z ∈ K
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul ((h1 j).trans (le_abs_self _)) (hpb j ε hε _ (hFR z hz')) (abs_nonneg _)
        (abs_nonneg _)
    · simp [hz _ z hz']
      exact mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) hC
  · intro z hz'
    exact tendsto_finsetSum _ fun j _ => (hl j _ (hF0 z hz')).const_mul (a j z)
  · intro z hz'; simp [hz _ z hz']

end DCT

section Coef

variable {k : ℕ}

/-- `ε`-independent coefficient of `p₁(F)` in the bulk integrand. -/
noncomputable def lqCb1 (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ)
    (Z : Fin k → Phase1) : ℝ :=
  χ Z * (ν * expWt φ H Z * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
    expWt φ H Z * fderiv ℝ φ Z (rf Z) +
    Real.exp (φ Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) + Real.exp (φ Z) * B Z)

/-- `ε`-independent coefficient of `p₂(F)` in the bulk integrand. -/
noncomputable def lqCb2 (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (J C : (Fin k → Phase1) → Fin k → Space) (Z : Fin k → Phase1) : ℝ :=
  χ Z * (-ν * ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
    Real.exp (φ Z) * fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)))

/-- Coefficient of `p₁(F)` in the cut-off term. -/
noncomputable def lqCc1 (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (Z : Fin k → Phase1) : ℝ :=
  Real.exp (φ Z) * fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z))

theorem lqBulk_eq (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ : ℝ → ℝ)
    (Z : Fin k → Phase1) :
    lqBulk ν φ H χ rf J C B p₁ p₂ Z = lqCb1 ν φ H χ rf J C B Z * p₁ (expWt φ H Z) +
      lqCb2 ν φ H χ J C Z * p₂ (expWt φ H Z) := by
  unfold lqBulk lqCb1 lqCb2; ring

theorem abs_mul_le_mul' {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) (hA : 0 ≤ A) :
    |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hA

theorem abs_clm_apply_le {g : (Fin k → Phase1) →L[ℝ] ℝ} {v : Fin k → Phase1} {n : ℝ}
    (hv : ‖v‖ ≤ n) : |g v| ≤ ‖g‖ * n := by
  have := g.le_opNorm v
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem abs_lqCb1_le (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (Z : Fin k → Phase1)
    {R nK Mb : ℝ} (hF : |expWt φ H Z| ≤ R)
    (hK : ‖∑ i, vIn i (J Z i + C Z i)‖ ≤ nK) (hB : |B Z| ≤ Mb) :
    |lqCb1 ν φ H χ rf J C B Z| ≤ |χ Z| * (|ν| * R * (∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2) +
      R * |fderiv ℝ φ Z (rf Z)| + Real.exp (φ Z) * (‖fderiv ℝ φ Z‖ * nK) + Real.exp (φ Z) * Mb) := by
  unfold lqCb1
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hR : 0 ≤ R := (abs_nonneg _).trans hF
  have hS : 0 ≤ ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => sq_nonneg _
  have he : 0 < Real.exp (φ Z) := Real.exp_pos _
  have t1 : |ν * expWt φ H Z * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2| ≤
      |ν| * R * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hS, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (abs_nonneg _)) hS
  have t2 : |expWt φ H Z * fderiv ℝ φ Z (rf Z)| ≤ R * |fderiv ℝ φ Z (rf Z)| :=
    by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hF (abs_nonneg _)
  have t3 : |Real.exp (φ Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i))| ≤
      Real.exp (φ Z) * (‖fderiv ℝ φ Z‖ * nK) := by
    rw [abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (abs_clm_apply_le hK) he.le
  have t4 : |Real.exp (φ Z) * B Z| ≤ Real.exp (φ Z) * Mb := by
    rw [abs_mul, abs_of_pos he]; exact mul_le_mul_of_nonneg_left hB he.le
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

theorem abs_lqCb2_le (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (J C : (Fin k → Phase1) → Fin k → Space) (Z : Fin k → Phase1) {nK : ℝ}
    (hK : ‖∑ i, vIn i (J Z i + C Z i)‖ ≤ nK) :
    |lqCb2 ν φ H χ J C Z| ≤ |χ Z| * (|ν| * (∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2) +
      Real.exp (φ Z) * (‖fderiv ℝ (expWt φ H) Z‖ * nK)) := by
  unfold lqCb2
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hS : 0 ≤ ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => sq_nonneg _
  have he : 0 < Real.exp (φ Z) := Real.exp_pos _
  have t1 : |-ν * ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2| ≤
      |ν| * ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hS, abs_neg]
  have t3 : |Real.exp (φ Z) * fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i))| ≤
      Real.exp (φ Z) * (‖fderiv ℝ (expWt φ H) Z‖ * nK) := by
    rw [abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (abs_clm_apply_le hK) he.le
  rw [abs_le] at t1 t3 ⊢
  constructor <;> linarith [t1.1, t1.2, t3.1, t3.2]

/-- `Dχ(A) = H Dχ(rf) − ν ∑ DH(e) Dχ(e) + Dχ(K)` bound. -/
theorem abs_lqCc1_le (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (Z : Fin k → Phase1) {nK : ℝ}
    (hK : ‖∑ i, vIn i (J Z i + C Z i)‖ ≤ nK) :
    |lqCc1 ν φ H χ rf J C Z| ≤ Real.exp (φ Z) * (|H Z| * |fderiv ℝ χ Z (rf Z)| +
      |ν| * (∑ i, ∑ c, |fderiv ℝ H Z (velBasis i c) * fderiv ℝ χ Z (velBasis i c)|) +
      ‖fderiv ℝ χ Z‖ * nK) := by
  unfold lqCc1
  have he : 0 < Real.exp (φ Z) := Real.exp_pos _
  rw [abs_mul, abs_of_pos he]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  rw [apply_fluxA ν H (rf Z) Z (J Z) (C Z) (fderiv ℝ χ Z)]
  have t1 : |H Z * fderiv ℝ χ Z (rf Z)| ≤ |H Z| * |fderiv ℝ χ Z (rf Z)| := (abs_mul _ _).le
  have t2 : |ν * ∑ i, ∑ c, fderiv ℝ H Z (velBasis i c) * fderiv ℝ χ Z (velBasis i c)| ≤
      |ν| * ∑ i, ∑ c, |fderiv ℝ H Z (velBasis i c) * fderiv ℝ χ Z (velBasis i c)| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Finset.abs_sum_le_sum_abs _ _
  have t3 := abs_clm_apply_le (g := fderiv ℝ χ Z) hK
  rw [abs_le] at t1 t2 t3 ⊢
  have := abs_nonneg (H Z * fderiv ℝ χ Z (rf Z))
  constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, abs_nonneg (H Z), abs_nonneg (fderiv ℝ χ Z (rf Z)),
    abs_mul (H Z) (fderiv ℝ χ Z (rf Z))]

end Coef

section Shape

variable {k : ℕ}

/-- **Bulk integrand** `a(r, ·)` of the consumer form `∫ (χ · a + bd)`: the `R`-bracket, with NO
dependence on the cut-off `χ`, with `p₁ = Θ'`, `p₂ = Θ''` (`F = e^φ H`). -/
noncomputable def lqA (ν : ℝ) (φ H : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ : ℝ → ℝ)
    (Z : Fin k → Phase1) : ℝ :=
  -ν * p₂ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
    ν * expWt φ H Z * p₁ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
    p₁ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (rf Z) +
    Real.exp (φ Z) * p₁ (expWt φ H Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) +
    Real.exp (φ Z) * p₂ (expWt φ H Z) * fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)) +
    Real.exp (φ Z) * p₁ (expWt φ H Z) * B Z

/-- **Boundary integrand** `bd(χ; r, ·)`: ALL terms carrying `Dχ` (diffusion integration by parts
`−ν ∑ (Dχ(e)Dφ(e) + χ D²φ(e,e)) Φ(F)`, transport `−G(F) Dχ(rf)`, cut-off `e^φ Θ'(F) Dχ(A)`). -/
noncomputable def lqBd (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (p₁ pΦ pG : ℝ → ℝ) (Z : Fin k → Phase1) : ℝ :=
  -ν * (∑ i, ∑ c, lqDiffC φ χ i c Z * pΦ (expWt φ H Z)) -
    pG (expWt φ H Z) * fderiv ℝ χ Z (rf Z) +
    Real.exp (φ Z) * p₁ (expWt φ H Z) * fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z))

/-- The four `ε`-independent coefficients of `χ a + bd` against `(p₁, p₂, p_Φ, p_G)(F)`. -/
noncomputable def lqCoefs (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) :
    Fin 4 → (Fin k → Phase1) → ℝ :=
  ![fun Z => lqCb1 ν φ H χ rf J C B Z + lqCc1 ν φ H χ rf J C Z,
    fun Z => lqCb2 ν φ H χ J C Z,
    fun Z => -ν * ∑ i, ∑ c, lqDiffC φ χ i c Z,
    fun Z => -fderiv ℝ χ Z (rf Z)]

theorem chi_lqA_add_lqBd_eq (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ pΦ pG : ℝ → ℝ)
    (Z : Fin k → Phase1) :
    χ Z * lqA ν φ H rf J C B p₁ p₂ Z + lqBd ν φ H χ rf J C p₁ pΦ pG Z =
      ∑ j, lqCoefs ν φ H χ rf J C B j Z * ![p₁, p₂, pΦ, pG] j (expWt φ H Z) := by
  simp only [Fin.sum_univ_four, lqCoefs, lqA, lqBd, lqCb1, lqCb2, lqCc1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hA : -ν * (∑ i : Fin k, ∑ c : Fin 3, lqDiffC φ χ i c Z * pΦ (expWt φ H Z)) =
      (-ν * ∑ i : Fin k, ∑ c : Fin 3, lqDiffC φ χ i c Z) * pΦ (expWt φ H Z) := by
    simp only [← Finset.sum_mul]; ring
  rw [hA]
  ring

/-- `lqEllAt` is the `x`-integral of `χ a + bd` (given integrability of the coefficient pieces). -/
theorem lqEllAt_eq_integral (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ pΦ pG : ℝ → ℝ)
    (h1 : Integrable fun Z => lqCb1 ν φ H χ rf J C B Z * p₁ (expWt φ H Z))
    (h2 : Integrable fun Z => lqCb2 ν φ H χ J C Z * p₂ (expWt φ H Z))
    (h3 : ∀ (i : Fin k) (c : Fin 3), Integrable fun Z => lqDiffC φ χ i c Z * pΦ (expWt φ H Z))
    (h4 : Integrable fun Z => fderiv ℝ χ Z (rf Z) * pG (expWt φ H Z))
    (h5 : Integrable fun Z => lqCc1 ν φ H χ rf J C Z * p₁ (expWt φ H Z)) :
    lqEllAt ν φ H χ rf J C B p₁ p₂ pΦ pG =
      ∫ Z, (χ Z * lqA ν φ H rf J C B p₁ p₂ Z + lqBd ν φ H χ rf J C p₁ pΦ pG Z) := by
  have h3' : Integrable fun Z => -ν * ∑ i : Fin k, ∑ c : Fin 3,
      lqDiffC φ χ i c Z * pΦ (expWt φ H Z) :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => h3 i c).const_mul (-ν)
  have hpt : ∀ Z, χ Z * lqA ν φ H rf J C B p₁ p₂ Z + lqBd ν φ H χ rf J C p₁ pΦ pG Z =
      ((lqCb1 ν φ H χ rf J C B Z * p₁ (expWt φ H Z) + lqCb2 ν φ H χ J C Z * p₂ (expWt φ H Z)) +
        (-ν * ∑ i : Fin k, ∑ c : Fin 3, lqDiffC φ χ i c Z * pΦ (expWt φ H Z)) -
        fderiv ℝ χ Z (rf Z) * pG (expWt φ H Z)) +
        lqCc1 ν φ H χ rf J C Z * p₁ (expWt φ H Z) := fun Z => by
    unfold lqA lqBd lqCb1 lqCb2 lqCc1; ring
  simp only [hpt]
  set f1 : (Fin k → Phase1) → ℝ := fun Z => lqCb1 ν φ H χ rf J C B Z * p₁ (expWt φ H Z) with hf1
  set f2 : (Fin k → Phase1) → ℝ := fun Z => lqCb2 ν φ H χ J C Z * p₂ (expWt φ H Z) with hf2
  set f3 : (Fin k → Phase1) → ℝ := fun Z => -ν * ∑ i : Fin k, ∑ c : Fin 3,
    lqDiffC φ χ i c Z * pΦ (expWt φ H Z) with hf3
  set f4 : (Fin k → Phase1) → ℝ := fun Z => fderiv ℝ χ Z (rf Z) * pG (expWt φ H Z) with hf4
  set f5 : (Fin k → Phase1) → ℝ := fun Z => lqCc1 ν φ H χ rf J C Z * p₁ (expWt φ H Z) with hf5
  have i12 : Integrable (fun Z => f1 Z + f2 Z) := h1.add h2
  have i123 : Integrable (fun Z => f1 Z + f2 Z + f3 Z) := i12.add h3'
  have i1234 : Integrable (fun Z => f1 Z + f2 Z + f3 Z - f4 Z) := i123.sub h4
  have hsum : ∫ Z, (f1 Z + f2 Z + f3 Z - f4 Z + f5 Z) =
      (∫ Z, f1 Z) + (∫ Z, f2 Z) + (∫ Z, f3 Z) - (∫ Z, f4 Z) + ∫ Z, f5 Z := by
    rw [integral_add i1234 h5, integral_sub i123 h4, integral_add i12 h3', integral_add h1 h2]
  have hf3i : ∫ Z, f3 Z = -ν * ∑ i : Fin k, ∑ c : Fin 3,
      ∫ Z, lqDiffC φ χ i c Z * pΦ (expWt φ H Z) := by
    simp only [hf3]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun c _ => h3 i c]
    simp only [integral_finsetSum _ fun c _ => h3 _ c]
  rw [hsum, hf3i]
  unfold lqEllAt lqBdry
  have e1 : ∫ Z, lqBulk ν φ H χ rf J C B p₁ p₂ Z = ∫ Z, (lqCb1 ν φ H χ rf J C B Z *
      p₁ (expWt φ H Z) + lqCb2 ν φ H χ J C Z * p₂ (expWt φ H Z)) :=
    integral_congr_ae (Eventually.of_forall fun Z => lqBulk_eq _ _ _ _ _ _ _ _ _ _ _)
  have e2 : ∫ Z, pG (expWt φ H Z) * fderiv ℝ χ Z (rf Z) =
      ∫ Z, fderiv ℝ χ Z (rf Z) * pG (expWt φ H Z) :=
    integral_congr_ae (Eventually.of_forall fun Z => mul_comm _ _)
  have e3 : ∫ Z, Real.exp (φ Z) * p₁ (expWt φ H Z) *
      fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z)) =
      ∫ Z, lqCc1 ν φ H χ rf J C Z * p₁ (expWt φ H Z) :=
    integral_congr_ae (Eventually.of_forall fun Z => by unfold lqCc1; ring)
  rw [e1, e2, e3, integral_add h1 h2]
  ring

end Shape

end TerminalFieldCoulomb.Hierarchy
