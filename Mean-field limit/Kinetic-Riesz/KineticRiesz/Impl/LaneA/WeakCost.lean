module
public import KineticRiesz.Impl.LaneA.WeakProfile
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

def splitCost (s q A C p : ℝ) (u : E d) (r : ℝ) :=
  A * (r + r^p + C * rank d s A ^ d * edgeProfile s q (rank d s A • u))

theorem cost_near {u : E d} {C : ℝ} (ht : 1+s < (d:ℝ)) (ha : 0 < A)
    (hr : 0 ≤ r) (hur : r ≤ C * A^d)
    (hu : ‖rank d s A • u‖ < 1) (q p : ℝ) :
    ‖u‖ ^ (-(1+s))*r ≤ splitCost s q A C p u r := by
  have hlam := rank_pos d s ha
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left (hr.trans hur) (by positivity)
  have he : rank d s A ^ (1+s)* A^d = A * rank d s A ^ d := rank_scaling ht ha
  rw [rank_rescale ha]
  calc
    _ ≤ rank d s A ^ (1+s) * edgeProfile s q (rank d s A • u) * (C * A^d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (profile_small hu q) (by positivity)) hur hr
        (mul_nonneg (by positivity) (profile_nn ..))
    _ = C * (rank d s A ^ (1+s) * A^d) * edgeProfile s q (rank d s A • u) := by ring
    _ = A * (C * rank d s A ^ d * edgeProfile s q (rank d s A • u)) := by rw [he];ring
    _ ≤ _ := by unfold splitCost; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) ha.le

theorem cost_far {u : E d} {C : ℝ} (hs : 0 ≤ s) (ha : 0 < A)
    (hr : 0 ≤ r) (hC : 1 ≤ C) (hp : edge d s ≤ p)
    (hu : 1 ≤ ‖rank d s A • u‖) (hq : 1 < q)
    (he : (edge d s-1)*(q-1) = 1) (he' : (edge d s * (1+s)-1)*q = edge d s*d) :
    ‖u‖ ^ (-(1+s))*r ≤ splitCost s ((1+s)*q) A C p u r := by
  have hlam := rank_pos d s ha
  let ψ := ‖rank d s A • u‖ ^ (-(1+s))
  let z := rank d s A ^ (1+s) / A * ψ
  have hψ : 0 ≤ ψ := by unfold ψ; positivity
  have Hz : 0 ≤ z := mul_nonneg (by positivity) hψ
  have hx : z ^ q ≤ C * rank d s A ^ d * edgeProfile s ((1+s)*q) (rank d s A • u) := by
    unfold z ψ
    rw [Real.mul_rpow (by positivity) hψ,rank_quotient ha he',
      ← Real.rpow_mul (norm_nonneg _),neg_mul]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hC)
      (profile_large hu (by have := one_pos.trans hq; positivity) s) (by positivity)
        (by have := one_pos.trans_le hC; positivity)
  calc
    _ = A * (z*r) := by
      rw [rank_rescale ha]
      unfold z ψ
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((young_rank hp hq he Hz hr).trans
      (add_le_add_right hx _)) ha.le

theorem sharp_cost (hd : 2 ≤ d) (hs : 0 ≤ s) (ht : 1+s < (d:ℝ)) (hp : edge d s ≤ p) :
    ∃ q : ℝ, (d:ℝ) < q ∧ ∀ (A C : ℝ), 0 < A → 1 ≤ C → ∀ (u : E d) (r : ℝ),
    0 ≤ r → r ≤ C * A^d → ‖u‖ ^ (-(1+s))*r ≤ splitCost s q A C p u r := by
  rcases hs.eq_or_lt with h|h
  · subst s
    refine ⟨d+1,by linarith,?_⟩
    intro A C ha hc u r hr hb
    rcases lt_or_ge ‖rank d 0 A • u‖ 1 with hu|hu
    · exact cost_near ht ha hr hb hu _ _
    have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
    have hw : rank d 0 A ^ (1+(0:ℝ)) = A := by
      unfold rank edge
      rw [sub_zero,div_self (sub_pos.mpr hd').ne',Real.rpow_one,add_zero,Real.rpow_one]
    have hh := Real.rpow_le_one_of_one_le_of_nonpos hu (show -(1+(0:ℝ)) ≤ 0 by norm_num)
    have hc' : 0 < C := by linarith
    rw [rank_rescale ha,hw,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact (mul_le_of_le_one_left hr hh).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (by have := rank_pos d 0 ha; positivity) (profile_nn ..))))
  · obtain ⟨q,hq,he,hsq,he'⟩ := sharp_exponents hd h ht
    refine ⟨_,hsq,?_⟩
    intro A C ha hc u r hr hb
    rcases lt_or_ge ‖rank d s A • u‖ 1 with hu|hu
    · exact cost_near ht ha hr hb hu _ _
    · exact cost_far hs ha hr hc hp hu hq he he'

end KineticRiesz.Impl.LaneA.WeakEnvelope
