module
public import KineticRiesz.Impl.LaneA.WeakCost
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {p q P A N R a₀ r z : ℝ}

variable {C M : ℝ} {u : E d → ℝ}

def rescaled (s q A : ℝ) (x y : E d) :=
  rank d s A ^ d * edgeProfile s q (rank d s A • (x-y))

theorem rescaled_cost (hs : 0 ≤ s) (ht : 1+s < (d:ℝ)) (hq : (d:ℝ) < q) (ha : 0 < A)
    (x : E d) :
    Integrable (rescaled s q A x) ∧ (∫ y, rescaled s q A x y) = ∫ y : E d, edgeProfile s q y := by
  have hl := rank_pos d s ha
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (E d)) x
  have h := (profile_int hs ht hq).comp_smul hl.ne'
  have hi : Integrable (fun y => edgeProfile s q (rank d s A • (x-y))) :=
    hmp.integrable_comp_of_integrable h
  refine ⟨hi.const_mul _,?_⟩
  unfold rescaled
  rw [integral_const_mul,integral_sub_left_eq_self
    (fun y : E d => edgeProfile s q (rank d s A • y)) volume x,
    Measure.integral_comp_smul_of_nonneg (volume : Measure (E d)) _ _ (hR := hl.le),
    show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin, smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero d hl.ne'),one_mul]

def expense (d : ℕ) (s q C : ℝ) := 3 + C * ∫ y : E d, edgeProfile s q y

def majorant (s q A C p M : ℝ) (u : E d → ℝ) (x y : E d) :=
  A * (u y / M + u y / M + bfun p M u y + C * rescaled s q A x y)

theorem majorant_cost (hs : 0 ≤ s) (ht : 1+s < (d:ℝ)) (hq : (d:ℝ) < q)
    (ha : 0 < A) (hu : Normalized p M u) (hM : 1 ≤ M) (C : ℝ) (x : E d) :
    Integrable (majorant s q A C p M u x) ∧
    (∫ y, majorant s q A C p M u x y) ≤ A * expense d s q C := by
  obtain ⟨hi,he⟩ := rescaled_cost hs ht hq ha x
  have ht := hu.it.div_const M
  have hh : Integrable (fun x => u x / M + u x / M) := ht.add ht
  have hb : Integrable (fun x => u x / M + u x / M + bfun p M u x) := hh.add hu.bit
  refine ⟨((hh.add hu.bit).add (hi.const_mul C)).const_mul A,?_⟩
  unfold majorant expense
  rw [integral_const_mul,integral_add hb (hi.const_mul C),
    integral_add hh hu.bit,integral_add ht ht,integral_const_mul,he,integral_div,hu.one]
  have h : 1 / M ≤ 1 := (div_le_one (one_pos.trans_le hM)).mpr hM
  exact mul_le_mul_of_nonneg_left (by linarith [hu.small]) ha.le

end KineticRiesz.Impl.LaneA.WeakEnvelope
