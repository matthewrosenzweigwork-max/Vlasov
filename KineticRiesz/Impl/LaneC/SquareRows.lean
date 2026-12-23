module

public import KineticRiesz.Impl.LaneC.EnergyNorm

/-! A uniform row-square bound on a raw pair kernel implies a controlled
two-sided centering. No N-dependent truncation or assumption on velocities. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {A : X → X → ℝ} {r : ℝ}

def pot (μ : Measure X) (A : X → X → ℝ) (x : X) := ∫ y, A x y ∂μ

def avg (μ : Measure X) (A : X → X → ℝ) := ∫ x, pot μ A x ∂μ

def centered (μ : Measure X) (A : X → X → ℝ) := center A (pot μ A) (avg μ A)

structure Rows (μ : Measure X) (A : X → X → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  meas : Measurable (Function.uncurry A)
  symm : ∀ x y, A x y = A y x
  sqInt : ∀ x, Integrable (fun y => A x y ^ 2) μ
  sq : ∀ x, (∫ y, A x y ^ 2 ∂μ) ≤ r ^ 2

theorem Rows.bounded (hr : 0 < r) (hm : Measurable (Function.uncurry A))
    (hs : ∀ x y, A x y = A y x) (hbound : ∀ x y, |A x y| ≤ r) :
    Rows μ A r := by
  have hx (x : X) : Measurable (A x) := hm.comp (measurable_const.prodMk measurable_id)
  have he (x y : X) : A x y ^ 2 ≤ r ^ 2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hbound x y) 2)
  have hi (x : X) : Integrable (fun y => A x y ^ 2) μ :=
    Integrable.of_bound ((hx x).pow_const 2).aestronglyMeasurable _ (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact he x y)
  refine ⟨hr,hm,hs,hi,fun x => ?_⟩
  simpa using integral_mono (hi x) (integrable_const (r^2)) (he x)

omit [IsProbabilityMeasure μ] in
theorem Rows.rowMeas (h : Rows μ A r) (x : X) : Measurable (A x) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

theorem Rows.potMeas (h : Rows μ A r) : Measurable (pot μ A) :=
  (h.meas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem Rows.int (h : Rows μ A r) (x : X) : Integrable (A x) μ := by
  refine ((integrable_const (1 : ℝ)).add (h.sqInt x)).mono'
    (h.rowMeas x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖A x y‖ ≤ 1 + A x y ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (A x y - 1),sq_nonneg (A x y + 1)]

theorem Rows.potAbs (h : Rows μ A r) (x : X) : |pot μ A x| ≤ r := by
  have hpt (y : X) : 2*r * ‖A x y‖ ≤ A x y ^ 2 + r ^ 2 := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|A x y| - r), sq_abs (A x y)]
  have H := integral_mono ((h.int x).norm.const_mul (2*r))
    ((h.sqInt x).add (integrable_const (r^2))) hpt
  change (∫ y, 2*r * ‖A x y‖ ∂μ) ≤ ∫ y, A x y ^ 2 + r ^ 2 ∂μ at H
  rw [integral_const_mul,integral_add (h.sqInt x) (integrable_const _),
    integral_const,probReal_univ,one_smul] at H
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_of_mul_le_mul_left _ h.pos
  linarith [h.sq x]

theorem Rows.potInt (h : Rows μ A r) : Integrable (pot μ A) μ :=
  Integrable.of_bound h.potMeas.aestronglyMeasurable r (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact h.potAbs x)

theorem Rows.avgAbs (h : Rows μ A r) : |avg μ A| ≤ r := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono h.potInt.norm (integrable_const r)
    (fun x => by rw [Real.norm_eq_abs]; exact h.potAbs x)

theorem Rows.joint (h : Rows μ A r) : Integrable (Function.uncurry A) (μ.prod μ) := by
  have hi : Integrable (fun p : X × X => A p.1 p.2 ^ 2) (μ.prod μ) := by
    have hm : Measurable (fun p : X × X => A p.1 p.2 ^ 2) := h.meas.pow_const _
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨ae_of_all _ h.sqInt, Integrable.of_bound
        (hm.aestronglyMeasurable (μ := μ.prod μ)).norm.integral_prod_right' (r ^ 2)
        (ae_of_all _ fun x => ?_)⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact h.sq x
  refine ((integrable_const (1 : ℝ)).add hi).mono' h.meas.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  change ‖A p.1 p.2‖ ≤ 1 + A p.1 p.2 ^ 2
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (A p.1 p.2 - 1),sq_nonneg (A p.1 p.2 + 1)]

theorem Rows.centered (h : Rows μ A r) : Centered μ (centered μ A) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    unfold Elimination.centered center
    rw [h.symm x y]
    ring
  · exact ((h.joint.sub (h.potInt.comp_fst μ)).sub (h.potInt.comp_snd μ)).add
      (integrable_const _)
  · intro x
    exact (((h.int x).sub (integrable_const _)).sub h.potInt).add (integrable_const _)
  · intro x
    unfold Elimination.centered center
    have hu : Integrable (fun y => A x y - pot μ A x) μ :=
      (h.int x).sub (integrable_const _)
    have hv : Integrable (fun y => A x y - pot μ A x - pot μ A y) μ :=
      hu.sub h.potInt
    rw [integral_add hv (integrable_const _),
      integral_sub hu h.potInt,
      integral_sub (h.int x) (integrable_const _), integral_const,integral_const,probReal_univ]
    simp [avg,pot]

end KineticRiesz.Impl.LaneC.Elimination
