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

theorem shear_L1 (hw : IsAdmissibleWeight W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∀ x : E 2,
      Integrable (fun v => W (x - t • v, v)) ∧ (∫ v, W (x - t • v, v)) ≤ B := by
  obtain ⟨M,hM,hb⟩ := lintegral_shear_le (d:=2) le_rfl hw
  refine ⟨M.toReal,ENNReal.toReal_nonneg,fun t x => ?_⟩
  have ht : Integrable (fun v => W (x - t • v,v)) := by
    refine ⟨(hw.2.1.continuous.comp (by fun_prop)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [← ofReal_norm,Real.norm_eq_abs,abs_of_pos (hw.1 _)]
    exact (hb t x).trans_lt (lt_top_iff_ne_top.mpr hM)
  refine ⟨ht,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => (hw.1 _).le) ht.1]
  exact ENNReal.toReal_mono hM (hb t x)

theorem residue_bound (_hB : 0 ≤ B) (hb : ∀ x : E 2,
      Integrable (fun v => W (x-t • v,v)) ∧ (∫ v, W (x - t • v,v)) ≤ B)
    (hr : 0 < r) (hu : ∀ z, |u z| ≤ M * shearWeight W t z)
    (hM : 0 ≤ M) (x : E 2)
    (hi : Integrable (fun p : Z 2 => u p • residueLog c r (x-p.1))) :
    ‖vlasovForce (residueLog c r) u x‖ ≤ M * B * (r * ∫ z, ‖residueLog c 1 z‖) := by
  let H := fun p : Z 2 => ‖u p • residueLog c r (x-p.1)‖
  have hh : Integrable H ((volume : Measure (E 2)).prod volume) := hi.norm
  apply (norm_integral_le_integral_norm _).trans
  change (∫ z, H z ∂(volume.prod volume)) ≤ _
  rw [integral_prod _ hh]
  have hk := (residueLog_L1 (c:=c) hr).norm
  have hy : Integrable (fun y => ‖residueLog c r (x-y)‖) :=
    hk.comp_sub_left x
  calc
    _ ≤ ∫ y, M * B * ‖residueLog c r (x-y)‖ := by
      apply integral_mono_ae hh.integral_prod_left (hy.const_mul _)
      filter_upwards [hh.prod_right_ae] with y hy'
      calc
        _ ≤ ∫ v, (M * W (y-t • v,v)) * ‖residueLog c r (x-y)‖ := by
          apply integral_mono hy' (((hb y).1.const_mul _).mul_const _)
          intro v
          simp only [H,norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hu (y,v)) (norm_nonneg _)
        _ ≤ _ := by
          rw [integral_mul_const,integral_const_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y).2 hM) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul,integral_sub_left_eq_self (fun z => ‖residueLog c r z‖) volume x,
        residueLog_size hr]

end KineticRiesz.Impl.LaneA.WeakEnvelope
