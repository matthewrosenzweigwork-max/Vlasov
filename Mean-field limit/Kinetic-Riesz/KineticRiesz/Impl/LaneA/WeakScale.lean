module
public import KineticRiesz.Impl.LaneA.WeakActual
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

def edge (d : ℕ) (s : ℝ) := ((d : ℝ)-1) / (d-1-s)

theorem sharp_exponents (hd : 2 ≤ d) (hs : 0 < s) (ht : 1+s < (d : ℝ)) :
    ∃ q : ℝ, 1 < q ∧ (edge d s - 1) * (q - 1) = 1 ∧
      (d : ℝ) < (1+s)*q ∧ (edge d s * (1+s) - 1)*q = edge d s * d := by
  have h1 : 0 < (d : ℝ)-1-s := by linarith
  have h2 : 1 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨((d : ℝ)-1)/s, (lt_div_iff₀ hs).mpr (by linarith), ?_, ?_, ?_⟩
  · unfold edge; field_simp; ring
  · rw [← mul_div_assoc,lt_div_iff₀ hs]
    nlinarith
  · unfold edge; field_simp; ring

theorem young_rank {p₀ : ℝ} (h0 : p₀ ≤ p) (hq : 1 < q)
    (he : (p₀-1)*(q-1) = 1) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    z*r ≤ r + r^p + z^q := by
  have hrr : r^p₀ ≤ r + r^p := by
    have h₀ : 1 < p₀ := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hq.le)]
    rcases le_total r 1 with h|h
    · exact (Real.rpow_le_self_of_le_one hr h h₀.le).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le h h0).trans (le_add_of_nonneg_left hr)
  by_cases h : r = 0
  · rw [h,mul_zero]; positivity
  rcases le_total z (r^(p₀-1)) with h₁|h₁
  · apply (mul_le_mul_of_nonneg_right h₁ hr).trans
    rw [← Real.rpow_add_one h,sub_add_cancel]
    exact hrr.trans (le_add_of_nonneg_right (by positivity))
  · have hz' := (Real.rpow_pos_of_pos (hr.lt_of_ne (Ne.symm h)) (p₀-1)).trans_le h₁
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hr _) h₁ (sub_nonneg.mpr hq.le)
    rw [← Real.rpow_mul hr,he,Real.rpow_one] at h2
    apply (mul_le_mul_of_nonneg_left h2 hz).trans
    rw [mul_comm,← Real.rpow_add_one hz'.ne',sub_add_cancel]
    exact le_add_of_nonneg_left (by positivity)

theorem rank_scaling (hs : 1+s < (d : ℝ)) (ha : 0 < A) :
    (A ^ edge d s) ^ (1+s) * A^d = A * (A ^ edge d s)^d := by
  have h : edge d s * (1+s) + d = 1 + edge d s * d := by
    have hn : 0 < (d : ℝ) - 1 - s := by linarith
    unfold edge;field_simp;ring
  calc
    _ = A ^ (edge d s * (1+s) + d) := by
      rw [Real.rpow_add ha, Real.rpow_mul ha.le,Real.rpow_natCast]
    _ = _ := by rw [h,Real.rpow_add ha,Real.rpow_one,Real.rpow_mul ha.le,Real.rpow_natCast]

end KineticRiesz.Impl.LaneA.WeakEnvelope
