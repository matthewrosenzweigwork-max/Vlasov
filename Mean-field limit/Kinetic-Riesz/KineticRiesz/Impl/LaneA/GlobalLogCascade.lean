module
public import KineticRiesz.Impl.LaneA.GlobalLog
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

variable {A : ℝ}

theorem exp_primitive (t : ℝ) (A : ℝ) :
    (2*A) * (∫ u in (0:ℝ)..t,Real.exp (2*A*u)) = Real.exp (2*A*t) - 1 := by
  simp

def cascade (A T : ℝ) (n : ℕ) (t : ℝ) :=
  ((n:ℝ)+2)*(A*(1+T)) * Real.exp (2*A*t)

theorem cascade_le (hA : 1 ≤ A) (ht : t ∈ Icc 0 T) (n : ℕ) :
    A * (1 + ∫ u in (0:ℝ)..t,1+cascade A T (n+1) u) ≤ cascade A T n t := by
  have ha := zero_le_one.trans hA
  have h0 := ht.1
  have hT := ht.2
  have hp := h0.trans hT
  have he : 1 ≤ Real.exp (2*A*t) := Real.one_le_exp (by positivity)
  have hi : IntervalIntegrable (cascade A T (n+1)) volume 0 t :=
    (by unfold cascade;fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one]
  unfold cascade
  rw [intervalIntegral.integral_const_mul]
  push_cast
  have hE := exp_primitive t A
  let B := A*(1+T)
  have hB : 0 ≤ B := by unfold B;positivity
  have h1 : A*(1+t) ≤ B := mul_le_mul_of_nonneg_left (by linarith) ha
  have h2 : A * (1 + (t + ((n:ℝ)+1+2)*B*(∫ u in (0:ℝ)..t, Real.exp (2*A*u)))) =
      A*(1+t) + ((n:ℝ)+3)*B*(Real.exp (2*A*t)-1)/2 := by rw [←hE];ring
  rw [h2]
  change _ ≤ ((n:ℝ)+2)*B*Real.exp (2*A*t)
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hB, mul_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*B)
    (sub_nonneg.mpr he)]

theorem cascade_bound (hA : 1 ≤ A) (hS : 0 ≤ T) (hst : S ≤ T)
    (hB : ∃ B, ∀ t ∈ Icc 0 S, LipschitzWith B (F t))
    (hrec : ∀ a : ℝ → ℝ, Continuous a → (∀ t,0 ≤ a t) →
      (∀ t ∈ Icc 0 S,LipschitzWith (a t).toNNReal (F t)) →
      ∀ t ∈ Icc 0 S,LipschitzWith (A*(1+∫ u in (0:ℝ)..t,1+a u)).toNNReal (F t)) :
    ∀ t ∈ Icc 0 S,LipschitzWith (cascade A T 0 t).toNNReal (F t) := by
  obtain ⟨B,hb⟩ := hB
  let P := fun n => ∀ t ∈ Icc 0 S,LipschitzWith (cascade A T n t).toNNReal (F t)
  have ha := zero_le_one.trans hA
  have down (n : ℕ) (hp : P (n+1)) : P n := by
    intro t ht
    apply (hrec (cascade A T (n+1)) (by unfold cascade;fun_prop)
      (fun t => by unfold cascade;positivity) hp t ht).weaken
    exact Real.toNNReal_mono (cascade_le hA ⟨ht.1,ht.2.trans hst⟩ n)
  have reach (n : ℕ) : P n → P 0 := by
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (down n h)
  obtain ⟨n,hn⟩ := exists_nat_ge (B:ℝ)
  apply reach n
  intro t ht
  apply (hb t ht).weaken
  rw [← (show (B:ℝ).toNNReal=B from Real.toNNReal_coe)]
  apply Real.toNNReal_mono
  have h0 := ht.1
  unfold cascade
  apply hn.trans
  apply le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right hS)))
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

end KineticRiesz.Impl.LaneA.WeakEnvelope
