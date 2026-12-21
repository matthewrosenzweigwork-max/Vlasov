module
public import KineticRiesz.Impl.LaneA.GlobalLogShell
public import KineticRiesz.Impl.LaneA.GlobalLogBound
public import KineticRiesz.Impl.LaneA.GlobalLogDecomp
public import KineticRiesz.Impl.LaneA.GlobalLogPrefix
public import KineticRiesz.Impl.LaneA.WeakLengthDeriv
public import KineticRiesz.Impl.LaneA.WeakTimeRoll
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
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

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

variable {N : ℝ}

variable {c r : ℝ}

variable {u : Z 2 → ℝ} {W : Z 2 → ℝ}

theorem log_balance_bound {A B D X : ℝ} {n : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hL : 0 ≤ L) (hn : (n:ℝ) ≤ L / Real.log 2 + 1)
    (he : Real.exp L * (1/2:ℝ)^n ≤ 1) :
    A + n * B + D * Real.exp L * (1/2:ℝ)^n ≤
      (1 + A + B + D + B / Real.log 2 + X) * (1+L) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hn hB
  have h2 := mul_le_mul_of_nonneg_left he hD
  rw [show (L / Real.log 2 + 1) * B = L * (B/Real.log 2) + B by ring] at h1
  have h3 := div_nonneg hB hp.le
  linarith [mul_nonneg hL (show 0 ≤ 1 + A + B + D + X by positivity)]

theorem log_lip (c : ℝ) (hw : IsAdmissibleWeight W) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t L : ℝ, 0 ≤ L → ∀ u : Z 2 → ℝ, ContDiff ℝ 1 u →
      (∀ z, 0 ≤ u z) →
      (∀ x, Integrable (fun p : Z 2 => u p • kPlane c (x-p.1))) →
      IsProbabilityMeasure ((density u).map Prod.fst) →
      (density u).map Prod.fst ≤ ENNReal.ofReal C • volume →
      (∀ x, ‖vlasovForce (kPlane c) u x‖ ≤ D) →
      (∀ z, ‖fderiv ℝ u z‖ ≤ J * Real.exp L * shearWeight W t z) →
      LipschitzWith (A * (1+L)).toNNReal (vlasovForce (kPlane c) u) := by
  obtain ⟨b,hb⟩ := weight_le_exp_mul hw
  obtain ⟨B,hB,hs⟩ := shear_L1 hw
  let U := J * Real.exp b * B * (∫ z, ‖residueLog c 1 z‖)
  let V := 30 * |c| * C * disc
  let A := 1 + 3 * |c| + V + U + V / Real.log 2 + 2*D
  have hdn := disc_nn
  have hU : 0 ≤ U := by
    unfold U; exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hV : 0 ≤ V := by unfold V;positivity
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hV' := div_nonneg hV hlog.le
  have hA : 1 ≤ A := by unfold A;linarith [abs_nonneg c]
  refine ⟨A,hA,?_⟩
  intro t L hL u hu hn hi hμ hζ hf hdu
  obtain ⟨n,he,hN⟩ := dyadic_balance hL
  let r := (1/2:ℝ)^n
  have hr : 0 < r := by unfold r;positivity
  have hx := residue_decompose (c:=c) hr hu.continuous.measurable hn hi
  refine LipschitzWith.of_dist_le' fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm]
  by_cases hxy : ‖x-y‖ ≤ 1
  · obtain ⟨hI,hE⟩ := residue_translate (fun z => (hx z).1) x y
    have hR := residue_bound hB (hs t) hr
      (sub_translate_le hw.1 hb (hu.differentiable one_ne_zero) hdu hxy) (by positivity) y hI
    have hF := cutoff_log (c:=c) hζ hC n x y
    rw [(hx x).2,(hx y).2,add_sub_add_comm,hE]
    apply (norm_add_le _ _).trans
    apply (add_le_add hF hR).trans
    have hG := log_balance_bound (X:=2*D) (A:=3*|c|) (by positivity) hV hU
      (by positivity) hL hN he
    apply le_trans _ (mul_le_mul_of_nonneg_right hG (norm_nonneg (x-y)))
    unfold U V r
    exact le_of_eq (by ring)
  · have h1 : 2*D ≤ A := by unfold A;linarith [abs_nonneg c]
    have h2 : 1 ≤ ‖x-y‖ := (not_le.mp hxy).le
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hf x) (hf y)).trans
    rw [← two_mul]
    exact h1.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ A)
      (le_add_of_nonneg_right hL)).trans
      (le_mul_of_one_le_right (by have := zero_le_one.trans hA;positivity) h2))

end KineticRiesz.Impl.LaneA.WeakEnvelope
