module
public import KineticRiesz.Impl.LaneA.WeakScale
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

def edgeProfile (s q : ℝ) (u : E d) :=
  a (1+s) u + (2:ℝ)^q * (1 + ‖u‖)^(-q)

theorem profile_nn (s q : ℝ) (u : E d) : 0 ≤ edgeProfile s q u :=
  add_nonneg (a_nonneg _ _) (by positivity)

theorem profile_int (hs : 0 ≤ s) (ht : 1+s < (d:ℝ)) (hq : (d:ℝ) < q) :
    Integrable (edgeProfile s q) (volume : Measure (E d)) := by
  have hq' : (Module.finrank ℝ (E d) : ℝ) < q := by
    rw [show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin]
    exact hq
  exact (a_int (by positivity) ht).add ((integrable_one_add_norm hq').const_mul _)

theorem profile_small {u : E d} (hu : ‖u‖ < 1) (q : ℝ) :
    ‖u‖ ^ (-(1+s)) ≤ edgeProfile s q u := by
  unfold edgeProfile a
  rw [indicator_of_mem (mem_ball_zero_iff.mpr hu)]
  exact le_add_of_nonneg_right (by positivity)

theorem profile_large {u : E d} (hu : 1 ≤ ‖u‖) (hq : 0 ≤ q) (s : ℝ) :
    ‖u‖ ^ (-q) ≤ edgeProfile s q u := by
  have hu' : 0 < ‖u‖ := one_pos.trans_le hu
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < (1+‖u‖)/2 by positivity)
    (show (1+‖u‖)/2 ≤ ‖u‖ by linarith) (neg_nonpos.mpr hq)
  rw [Real.div_rpow (by positivity) (by norm_num),
    Real.rpow_neg (show 0 ≤ (2:ℝ) by norm_num),div_inv_eq_mul,mul_comm] at h
  exact h.trans (le_add_of_nonneg_left (a_nonneg _ _))

def rank (d : ℕ) (s A : ℝ) := A ^ edge d s

theorem rank_pos (d : ℕ) (s : ℝ) (ha : 0 < A) : 0 < rank d s A := Real.rpow_pos_of_pos ha _

theorem rank_rescale (ha : 0 < A) (u : E d) :
    ‖u‖ ^ (-(1+s)) = rank d s A ^ (1+s) * ‖rank d s A • u‖ ^ (-(1+s)) := by
  have hl := rank_pos d s ha
  rw [norm_smul, Real.norm_of_nonneg hl.le,Real.mul_rpow hl.le (norm_nonneg _),
    ← mul_assoc, ← Real.rpow_add hl, add_neg_cancel,Real.rpow_zero,one_mul]

theorem rank_quotient (ha : 0 < A) (he : (edge d s * (1+s)-1)*q = edge d s * d) :
    (rank d s A ^ (1+s) / A)^q = rank d s A ^ d := by
  unfold rank
  rw [← Real.rpow_mul ha.le, ← Real.rpow_sub_one ha.ne',← Real.rpow_mul ha.le,he,
    Real.rpow_mul ha.le,Real.rpow_natCast]

end KineticRiesz.Impl.LaneA.WeakEnvelope
