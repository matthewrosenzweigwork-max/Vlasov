module
public import KineticRiesz.Pro.PrManyClipped
public import KineticRiesz.Pro.PrManyGoodLabels
public import KineticRiesz.Pro.ClassRotate
public import Mathlib.MeasureTheory.Measure.Sub

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open scoped ENNReal NNReal

/-- With total masses fixed, one-sided scaled domination controls the signed
bounded-observable error. No Radon–Nikodym density or comparison coupling is needed. -/
theorem integral_bias_of_prob_dom {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a M : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hd : ENNReal.ofReal a • P ≤ Q) {f : X → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    |(∫ x, f x ∂P) - (∫ x, f x ∂Q)| ≤ 2*M*(1-a) := by
  let V := ENNReal.ofReal a • P
  let D := Q - V
  have hV : IsFiniteMeasure V := isFiniteMeasure_of_le Q hd
  have hD : IsFiniteMeasure D :=
    isFiniteMeasure_of_le Q Measure.sub_le
  have hDV : D+V = Q := Measure.sub_add_cancel_of_le hd
  have hve : V univ = ENNReal.ofReal a := by simp [V]
  have hde : D.real univ = 1-a := by
    rw [Measure.real]
    change ((Q - V) univ).toReal = 1-a
    rw [Measure.sub_apply MeasurableSet.univ hd,measure_univ,hve,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha]
    exact ENNReal.toReal_ofReal (sub_nonneg.2 ha1)
  have inte (U : Measure X) [IsFiniteMeasure U] : Integrable f U :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by simpa using hb x)
  have hmD : |∫ x, f x ∂D| ≤ M*(1-a) := by
    rw [← hde,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by simpa using hb x)
  have hmP : |∫ x, f x ∂P| ≤ M := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := P) (f := f)
      (ae_of_all _ fun x => by simpa using hb x)
  have hin := integral_add_measure (inte D) (inte V)
  have hVI : (∫ x, f x ∂V) = a * (∫ x, f x ∂P) := by
    dsimp only [V]
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul]
  rw [hDV, hVI] at hin
  rw [hin,show (∫ x, f x ∂P) - ((∫ x, f x ∂D) + a*(∫ x, f x ∂P)) =
    (1-a)*(∫ x, f x ∂P) - (∫ x, f x ∂D) by ring]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.2 ha1)]
  nlinarith only [hmD, mul_le_mul_of_nonneg_left hmP (sub_nonneg.2 ha1)]

variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u : ℝ} {side : Fin n → Fin q → ℕ}

/-- Exact law of any distinct representative list at fixed noise, with its full
rotation. One- and two-vertex conditional estimates are specializations;
independence of the noise coordinates is never asserted. -/
theorem selected_trim_dom (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N)
    (hsel : Function.Injective (fun i => (e (b i)).1))
    (U : Config d N) (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (ha : 0 < massKept μ u)
    (hm : ∀ i z, |μ z - μ (z + U (b i))| ≤ u/2) :
    ENNReal.ofReal (massKept μ u)^k •
      (prodLaw (trimmed μ u) n).map (fun z => selectedDisplay hq e b (selected e b z,U)) ≤ prodLaw μ k := by
  let α : Fin k → Fin q → ℝ := fun i => gridAngle (e (b i)).2
  let V : Config d k := fun i => U (b i)
  let H : Config d k → Config d k := twist hq α V
  have hH : Measurable H := (twist_preserving hq α V).measurable
  have hS : Measurable (selected (d := d) e b) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e (b i)).1
  rw [show (fun z => selectedDisplay hq e b (selected e b z,U)) = H ∘ selected e b from rfl,
    ← Measure.map_map hH hS, show (prodLaw (trimmed μ u) n).map (selected e b) =
      prodLaw (trimmed μ u) k from prod_select _ (trimmed_spec hb hu ha).1 _ hsel]
  have hh := twist_good hb hu ha α V hm
  let a := ENNReal.ofReal (massKept μ u)
  have hev : a * ENNReal.ofReal (massKept μ u)⁻¹ = 1 := by
    rw [ENNReal.ofReal_inv_of_pos ha, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ha).ne'
      ENNReal.ofReal_ne_top]
  refine (smul_le_smul_left (a^k) hh).trans_eq ?_
  rw [smul_smul,←mul_pow,hev,one_pow,one_smul]

/-- Passing from trimmed-product baselines back to the actual, untrimmed
product reference costs only the trimming deficit, even on a joint noise event. -/
theorem untrimmed_event_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hle : ENNReal.ofReal a • Q ≤ P)
    {B : Set X} (hB : MeasurableSet B) :
    P B ≤ Q B + ENNReal.ofReal (1-a) := by
  let H := ENNReal.ofReal a • Q
  have hH : IsFiniteMeasure H := isFiniteMeasure_of_le P hle
  let D := P-H
  have h := Measure.sub_add_cancel_of_le hle
  have hD : D univ = ENNReal.ofReal (1-a) := by
    dsimp only [D,H]
    rw [Measure.sub_apply MeasurableSet.univ hle, measure_univ, Measure.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ←ENNReal.ofReal_one, ←ENNReal.ofReal_sub 1 ha]
  calc
    P B = D B + ENNReal.ofReal a * Q B := by
      rw [show P B = (D+H) B from congrArg (fun M : Measure X => M B) h.symm,
        Measure.add_apply]
      simp only [H, Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal (1-a) + Q B := by
      apply add_le_add ((measure_mono (subset_univ B)).trans_eq hD)
      exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal ha1)
    _ = _ := add_comm _ _

end KineticRiesz.Pro.PrMany
