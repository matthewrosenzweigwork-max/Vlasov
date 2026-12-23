module
public import KineticRiesz.Impl.LaneA.GlobalPowers
public import KineticRiesz.Impl.LaneD.X7gCut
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

variable {μ₀ : Measure (Z d)} {A P : ℝ}

open KineticRiesz.Impl.LaneE.SingIBP
open KineticRiesz.Impl.LaneD.X7g

variable {q : ℝ}

theorem exact_force_norm (hs : 0 < s) (x : E d) :
    ‖rieszForce s x‖ = ‖x‖ ^ (-(s+1)) := by
  by_cases hx : x = 0
  · rw [hx, norm_zero,Real.zero_rpow (show -(s+1) ≠ 0 by linarith)]; simp [rieszForce]
  exact norm_rieszForce_eq hx

def regG (s : ℝ) (n : ℕ) (x : E d) := cutε (epsSeq n) x • rieszPotential s x

theorem regG_smooth (n : ℕ) : ContDiff ℝ 1 (regG (d:=d) s n) :=
  contDiff_cut_smul (contDiffOn_rieszPotential s) (epsSeq_pos n)

theorem regG_zero (n : ℕ) : fderiv ℝ (regG (d:=d) s n) 0 = 0 := by
  have he : regG (d:=d) s n =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [ball_mem_nhds (0:E d) (epsSeq_pos n)] with y hy
    simp [regG,cutε_eq_zero (epsSeq_pos n) (mem_ball_zero_iff.1 hy).le]
  rw [he.fderiv_eq]
  simp

theorem tendsto_regG (hs : 0 < s) (x : E d) :
    Tendsto (fun n => regG s n x) atTop (𝓝 (rieszPotential s x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x = 0
  · filter_upwards with n
    simp [regG,hx,rieszPotential,hs.ne',Real.zero_rpow (show -s ≠ 0 by linarith)]
  filter_upwards [eventually_cutε_eq_one hx] with n hn
  simp [regG,hn]

theorem tendsto_regG_der (s : ℝ) (x v : E d) :
    Tendsto (fun n => fderiv ℝ (regG s n) x v) atTop (𝓝 (-inner ℝ (rieszForce s x) v)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x = 0
  · filter_upwards with n
    simp [hx, regG_zero, rieszForce]
  have hpos : 0 < ‖x‖ / 2 := by have := norm_pos_iff.2 hx; positivity
  filter_upwards [eventually_cutε_eq_one hx, (tendsto_order.1 tendsto_epsSeq).2 _ hpos] with n hn hn'
  unfold regG
  rw [fderiv_cut_smul_apply (contDiffOn_rieszPotential s) _ hx,
    KineticRiesz.Impl.LaneH.fderiv_rieszPotential_apply s hx, hn,
    fderiv_cutε_eq_zero (epsSeq_pos _) (Or.inr (by linarith))]
  simp

theorem regG_bound (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x v : E d,
      ‖fderiv ℝ (regG s n) x v‖ ≤ C * (‖rieszForce s x‖ * ‖v‖) := by
  obtain ⟨D,hD,h⟩ := cut_kernel_err (d:=d) hs
  refine ⟨D+1,by positivity,?_⟩
  intro n x v
  by_cases hx : x = 0
  · rw [hx,regG_zero];simp [rieszForce]
  have ha : |fderiv ℝ (regG s n) x v + inner ℝ (rieszForce s x) v| ≤
      D * ‖rieszForce s x‖ * ‖v‖ := by
    apply (h _ (epsSeq_pos n) _ hx v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hD
    rw [exact_force_norm hs]
    unfold indicator;split <;> simp [Real.rpow_nonneg]
  have hb := abs_real_inner_le_norm (rieszForce s x) v
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end KineticRiesz.Impl.LaneA.WeakEnvelope
