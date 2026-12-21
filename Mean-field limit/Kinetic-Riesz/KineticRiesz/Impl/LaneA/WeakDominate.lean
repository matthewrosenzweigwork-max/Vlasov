module
public import KineticRiesz.Impl.LaneA.WeakMajorant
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

abbrev HasCost (d : ℕ) (s q p : ℝ) := ∀ (A C : ℝ), 0 < A → 1 ≤ C → ∀ (u : E d) (r : ℝ),
    0 ≤ r → r ≤ C * A^d → ‖u‖ ^ (-(1+s))*r ≤ splitCost s q A C p u r

theorem kernel_unified (hk : KernelBounds s CK K) {x : E d} (hn : x ≠ 0) :
    ‖K x‖ ≤ max CK 1 * (1 + ‖x‖ ^ (-(1+s))) := by
  have hc : 0 ≤ max CK 1 := le_max_of_le_right zero_le_one
  obtain ⟨h0,h1⟩ := hk 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at h0 h1
  rcases le_total ‖x‖ 1 with hx|hx
  · exact (h0 x (norm_pos_iff.mpr hn) hx).trans (mul_le_mul (le_max_left _ _)
      (le_add_of_nonneg_left zero_le_one) (by positivity) hc)
  · exact (h1 x hx).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right hc (le_add_of_nonneg_right (by positivity))))

theorem dominate_kernel [NeZero d] (hk : KernelBounds s CK K) (hc : HasCost d s q p)
    (hC : 1 ≤ C) (ha : 1 ≤ A) (hM : 1 ≤ M)
    (hu : ∀ x,0 ≤ u x) (hb : ∀ᵐ x, u x ≤ C * A ^ d) (x : E d) :
    ∀ᵐ y, ‖u y • K (x-y)‖ ≤ (max CK 1 * M) * majorant s q A C p M u x y := by
  have hm := one_pos.trans_le hM
  have hne : ∀ᵐ y : E d, y ≠ x := by rw [ae_iff];simp
  filter_upwards [hb,hne] with y hby hxy
  have hy : 0 ≤ u y / M := div_nonneg (hu _) hm.le
  have hy' : u y/M ≤ u y := div_le_self (hu y) hM
  have hw := hc A C (one_pos.trans_le ha) hC (x-y) _ hy (hy'.trans hby)
  have h1 := le_mul_of_one_le_left hy ha
  have he : (1 + ‖x-y‖ ^ (-(1+s))) * (u y/M) ≤ majorant s q A C p M u x y := by
    unfold splitCost at hw
    unfold majorant bfun rescaled
    rw [add_mul,one_mul]
    exact (add_le_add h1 hw).trans (le_of_eq (by ring))
  rw [norm_smul,Real.norm_of_nonneg (hu y)]
  calc
    _ ≤ u y * (max CK 1 * (1 + ‖x-y‖ ^ (-(1+s)))) :=
      mul_le_mul_of_nonneg_left (kernel_unified hk (sub_ne_zero.mpr (Ne.symm hxy))) (hu y)
    _ = (max CK 1 * M) * ((1 + ‖x-y‖ ^ (-(1+s))) * (u y/M)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by have : 0 < max CK 1 := lt_max_of_lt_right one_pos; positivity)

end KineticRiesz.Impl.LaneA.WeakEnvelope
