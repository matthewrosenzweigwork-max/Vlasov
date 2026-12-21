module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Direct two-sided event estimates. The reverse bound uses a first moment of
the log-density rather than a separate data-processing theorem. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Tilt
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
variable {f : X → ℝ} {C K : ℝ}

def normalizer (P : Measure X) (f : X → ℝ) := ∫ x, Real.exp (f x) ∂P

def law (P : Measure X) (f : X → ℝ) : Measure X :=
  P.withDensity fun x =>
    ENNReal.ofReal (Real.exp (f x)) / (∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂P)

structure Control (P : Measure X) (f : X → ℝ) (C K : ℝ) : Prop where
  int : Integrable f P
  avg : -K ≤ ∫ x, f x ∂P
  sqInt : Integrable (fun x => Real.exp (f x) ^ 2) P
  sq : (∫ x, Real.exp (f x) ^ 2 ∂P) ≤ C

theorem Control.expInt (h : Control P f C K) :
    Integrable (fun x => Real.exp (f x)) P := by
  refine ((integrable_const (1 : ℝ)).add h.sqInt).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable h.int.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (f x) ≤ 1 + Real.exp (f x) ^ 2
  nlinarith [sq_nonneg (Real.exp (f x) - 1)]

theorem Control.upper (h : Control P f C K) : normalizer P f ≤ 1 + C := by
  have hp (x : X) : Real.exp (f x) ≤ 1 + Real.exp (f x) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp (f x) - 1)]
  have H := integral_mono h.expInt ((integrable_const (1 : ℝ)).add h.sqInt) hp
  change normalizer P f ≤ ∫ x, 1 + Real.exp (f x) ^ 2 ∂P at H
  rw [integral_add (integrable_const 1) h.sqInt, integral_const, probReal_univ, one_smul] at H
  linarith [h.sq]

theorem Control.lower (h : Control P f C K) : Real.exp (-K) ≤ normalizer P f := by
  have hp (x : X) : Real.exp (-K) * (f x + (K + 1)) ≤ Real.exp (f x) := by
    rw [← add_assoc]
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show -K + (f x + K) = f x by ring]
  have H := integral_mono ((h.int.add (integrable_const (K + 1))).const_mul (Real.exp (-K)))
    h.expInt hp
  change (∫ x, Real.exp (-K) * (f x + (K + 1)) ∂P) ≤ normalizer P f at H
  rw [integral_const_mul, integral_add h.int (integrable_const _),
    integral_const, probReal_univ, one_smul] at H
  exact le_trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith [h.avg])) H

theorem Control.pos (h : Control P f C K) : 0 < normalizer P f :=
  (Real.exp_pos _).trans_le h.lower

theorem Control.mass (h : Control P f C K) {A : Set X} (hA : MeasurableSet A) :
    law P f A = ENNReal.ofReal (∫ x in A, Real.exp (f x) ∂P) / ENNReal.ofReal (normalizer P f) := by
  have hs : ∀ᵐ x ∂P.restrict A, 0 ≤ Real.exp (f x) := ae_of_all _ fun x => (Real.exp_pos _).le
  have hp : ∀ᵐ x ∂P, 0 ≤ Real.exp (f x) := ae_of_all _ fun x => (Real.exp_pos _).le
  unfold law normalizer
  rw [withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal h.expInt.integrableOn hs,
    ofReal_integral_eq_lintegral_ofReal h.expInt hp]
  simp only [ENNReal.div_eq_inv_mul]
  exact lintegral_const_mul'' _
    (((h.expInt.integrableOn (s := A)).aestronglyMeasurable.aemeasurable).ennreal_ofReal)

theorem Control.prob (h : Control P f C K) : IsProbabilityMeasure (law P f) := by
  constructor
  rw [h.mass MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.div_self (ne_of_gt (ENNReal.ofReal_pos.mpr h.pos)) ENNReal.ofReal_ne_top

theorem Control.real_mass (h : Control P f C K) {A : Set X} (hA : MeasurableSet A) :
    (∫ x in A, Real.exp (f x) ∂P) = (law P f).real A * normalizer P f := by
  rw [measureReal_def, h.mass hA, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal h.pos.le, div_mul_cancel₀ _ h.pos.ne']

theorem Control.forward (h : Control P f C K) {A : Set X} (hA : MeasurableSet A)
    {R : ℝ} (hR : 0 < R) :
    Real.exp (-K) * (law P f).real A ≤ R * P.real A + C / R := by
  have hp (x : X) : Real.exp (f x) ≤ R + Real.exp (f x) ^ 2 / R := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hR]
    nlinarith [sq_nonneg (Real.exp (f x) - R)]
  have bound : (∫ x in A, Real.exp (f x) ^ 2 ∂P) ≤ C :=
    (setIntegral_le_integral h.sqInt (ae_of_all _ fun _ => sq_nonneg _)).trans h.sq
  have H := integral_mono (h.expInt.integrableOn (s := A))
    ((integrable_const R).add (h.sqInt.integrableOn.div_const R)) hp
  change (∫ x in A, Real.exp (f x) ∂P) ≤ ∫ x in A, R + Real.exp (f x) ^ 2 / R ∂P at H
  rw [integral_add (integrable_const R) (h.sqInt.integrableOn.div_const R), integral_div,
    setIntegral_const, smul_eq_mul, h.real_mass hA] at H
  nlinarith [mul_le_mul_of_nonneg_left h.lower (show 0 ≤ (law P f).real A from ENNReal.toReal_nonneg),
    div_le_div_of_nonneg_right bound hR.le]

theorem Control.reverse (h : Control P f C K) {A : Set X} (hA : MeasurableSet A)
    {R : ℝ} (hR : 0 < R) :
    P.real A ≤ Real.exp R * (1 + C) * (law P f).real A + (1 + C + K) / R := by
  have hp (x : X) : 1 ≤ Real.exp R * Real.exp (f x) + (Real.exp (f x) - f x) / R := by
    have h₁ : 0 ≤ Real.exp (f x) - f x := by linarith [Real.add_one_le_exp (f x)]
    by_cases hfx : -R ≤ f x
    · rw [← Real.exp_add]
      exact le_add_of_le_of_nonneg (Real.one_le_exp_iff.mpr (by linarith)) (div_nonneg h₁ hR.le)
    · exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ hR).mpr
        (by linarith [Real.exp_pos (f x)]))
  have hi : Integrable (fun x => Real.exp (f x) - f x) P := h.expInt.sub h.int
  have bound : (∫ x in A, Real.exp (f x) - f x ∂P) ≤ 1 + C + K := by
    refine (setIntegral_le_integral hi (ae_of_all _ fun x =>
      show 0 ≤ Real.exp (f x) - f x by linarith [Real.add_one_le_exp (f x)])).trans ?_
    rw [integral_sub h.expInt h.int]
    have H := h.upper
    unfold normalizer at H
    linarith [h.avg]
  have H := integral_mono (integrable_const (μ := P.restrict A) (1 : ℝ))
    ((h.expInt.integrableOn.const_mul (Real.exp R)).add (hi.integrableOn.div_const R)) hp
  change (∫ _x in A, (1 : ℝ) ∂P) ≤
    ∫ x in A, Real.exp R * Real.exp (f x) + (Real.exp (f x) - f x) / R ∂P at H
  rw [integral_add (h.expInt.integrableOn.const_mul _) (hi.integrableOn.div_const _),
    integral_const_mul, integral_div, setIntegral_const, smul_eq_mul, mul_one,
    h.real_mass hA] at H
  refine H.trans (add_le_add ?_ (div_le_div_of_nonneg_right bound hR.le))
  rw [mul_comm ((law P f).real A), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.upper
    (Real.exp_pos _).le) ENNReal.toReal_nonneg

end KineticRiesz.Impl.LaneC.Tilt
