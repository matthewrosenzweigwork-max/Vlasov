module
public import KineticRiesz.Impl.LaneA.GlobalLogShell
public import KineticRiesz.Impl.LaneA.GlobalLogResidue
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

abbrev kPlane (c : ℝ) (x : E 2) := c • rieszForce 0 x

theorem residue_decompose [IsProbabilityMeasure ((density u).map Prod.fst)] (hr : 0 < r)
    (hu : Measurable u) (hu0 : ∀ z,0 ≤ u z)
    (hi : ∀ x, Integrable (fun p : Z 2 => u p • kPlane c (x-p.1))) (x : E 2) :
    Integrable (fun p : Z 2 => u p • residueLog c r (x-p.1)) ∧
    vlasovForce (kPlane c) u x = potential c r ((density u).map Prod.fst) x +
      vlasovForce (residueLog c r) u x := by
  have hK : Measurable (kPlane c) := by unfold kPlane rieszForce;fun_prop
  have hf := force_represents hK hu hu0 hi x
  have hv := smoothLog_int (c:=c) (ζ:=(density u).map Prod.fst) hr x
  have hi' : ∀ x, Integrable (fun p : Z 2 => u p • residueLog c r (x-p.1)) := by
    intro y
    have hm : Measurable (fun z => residueLog c r (y-z)) :=
      (residueLog_meas _ _).comp (measurable_const.sub measurable_id)
    have hp : Integrable (fun z => residueLog c r (y-z)) ((density u).map Prod.fst) :=
      (force_represents hK hu hu0 hi y).1.sub' (smoothLog_int hr y)
    rw [integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable] at hp
    unfold density at hp
    rw [integrable_withDensity_iff_integrable_smul' hu.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hp
    simpa only [ENNReal.toReal_ofReal (hu0 _),Function.comp_apply] using hp
  refine ⟨hi' x,?_⟩
  rw [hf.2,(force_represents (residueLog_meas _ _) hu hu0 hi' x).2]
  unfold potential residueLog kPlane
  rw [integral_sub hf.1 hv,add_sub_cancel]

theorem residue_translate (hi : ∀ x, Integrable (fun p : Z 2 => u p • residueLog c r (x-p.1)))
    (x y : E 2) :
    let a := fun p : Z 2 => u (p + (x-y,0)) - u p
    Integrable (fun p : Z 2 => a p • residueLog c r (y-p.1)) ∧
      vlasovForce (residueLog c r) u x - vlasovForce (residueLog c r) u y =
        vlasovForce (residueLog c r) a y := by
  intro a
  let : (volume : Measure (Z 2)).IsAddRightInvariant := phase_isAddRightInvariant
  have h1 : Integrable (fun p : Z 2 => u (p+(x-y,0)) • residueLog c r (y-p.1)) := by
    have h := Integrable.comp_add_right (hi x) ((x-y,0) : Z 2)
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Prod.fst_add]
    congr 2; abel
  have he : (fun p : Z 2 => a p • residueLog c r (y-p.1)) =
      fun p => u (p+(x-y,0)) • residueLog c r (y-p.1) - u p • residueLog c r (y-p.1) :=
    funext fun p => sub_smul _ _ _
  constructor
  · rw [he];exact h1.sub' (hi y)
  · rw [vlasovForce_translate (residueLog c r) u x y]
    unfold vlasovForce
    rw [← integral_sub h1 (hi y),he]

theorem dyadic_balance (hL : 0 ≤ L) :
    ∃ n : ℕ, Real.exp L * (1/2:ℝ)^n ≤ 1 ∧ (n:ℝ) ≤ L / Real.log 2 + 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n := ⌈L / Real.log 2⌉₊
  have hn : L ≤ (n:ℝ) * Real.log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  refine ⟨n,?_,(Nat.ceil_lt_add_one (div_nonneg hL hl.le)).le⟩
  have he := Real.exp_le_exp.mpr hn
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact he

end KineticRiesz.Impl.LaneA.WeakEnvelope
