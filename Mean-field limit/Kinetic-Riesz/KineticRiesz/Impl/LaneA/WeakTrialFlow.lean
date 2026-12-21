module
public import KineticRiesz.Impl.LaneA.WeakTrial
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

structure TrialFlow (T : ℝ) (F : ℝ → E d → E d) (Y : ℝ → ℝ → Z d → Z d) : Prop where
  refl : ∀ t ∈ Icc 0 T,Y t t = id
  chain : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ r ∈ Icc 0 T,Y u r ∘ Y t u = Y t r
  cont : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T, Continuous (Y t u)
  deriv : ∀ z, ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun r => Y t r z)
    ((Y t u z).2,F u (Y t u z).1) (Icc 0 T) u

theorem Trial.exists_flow (h : Trial T B M F) (hT : 0 ≤ T) :
    ∃ Y, TrialFlow T F Y := by
  obtain ⟨Y,h1,h2,h3,h4,_⟩ := LemEstPicFlow.picFlow_exists hT (fun _ : Fin 1 => F) B.toNNReal
    (fun _ => h.reg) (fun _ t x => (h.grad t x).trans (Real.le_coe_toNNReal _)) (fun _ => h.cont)
  exact ⟨Y 0,h1 0,h2 0,h3 0,h4 0⟩

theorem TrialFlow.mp (h : TrialFlow T F Y) (hf : Trial T B M F) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (Y 0 t) volume volume := by
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (ht.1.trans ht.2)
  exact (charFlow_measurePreserving (Φ:=Y 0) (F:=F) (B:=B.toNNReal)
    (fun t _ => hf.lipschitz t) (fun t _ x => (hf.size t x).trans (Real.le_coe_toNNReal _))
    (fun x => (hf.cont x).aestronglyMeasurable measurableSet_Icc)
    (by intro z; rw [h.refl 0 hz];rfl) (fun z => h.deriv z 0 hz) t ht).2.2

theorem exp_short (h : B * T ≤ 1/2) : Real.exp (B*T) ≤ 2 := by
  have he := Real.add_one_le_exp (-(B*T))
  rw [Real.exp_neg] at he
  have h' : 1 / 2 ≤ (Real.exp (B*T))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h'
  norm_num at h'
  exact h'

theorem TrialFlow.bounds (h : TrialFlow T F Y) (hf : Trial T B M F)
    (hB : 1 ≤ B) (hM : 0 ≤ M) (hT : B*T ≤ 1/2) (ht : t ∈ Icc 0 T) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ContDiff ℝ 1 (Y t u) ∧ (∀ z, ‖fderiv ℝ (Y t u) z‖ ≤ 2) ∧
    ∀ z z', ‖fderiv ℝ (Y t u) z-fderiv ℝ (Y t u) z'‖ ≤ 8 * M * T * ‖z-z'‖ := by
  have hb := zero_le_one.trans hB
  let V := fun r (p:Z d) => (p.2,F r p.1)
  let DV := fun r (p:Z d) => (ContinuousLinearMap.snd ℝ (E d) (E d)).prod
    ((fderiv ℝ (F r) p.1).comp (ContinuousLinearMap.fst ℝ (E d) (E d)))
  have h1 (r : ℝ) (_ : r ∈ Icc 0 T) (p:Z d) : HasFDerivAt (V r) (DV r p) p :=
    charField_hasFDerivAt (hf.dif r) p
  have h2 (r : ℝ) (_ : r ∈ Icc 0 T) (p:Z d) : ‖DV r p‖ ≤ B := by
    simpa only [max_eq_right hB] using charField_deriv_norm _ (hf.grad r p.1)
  have h3 (r : ℝ) (_ : r ∈ Icc 0 T) (p q:Z d) : ‖DV r p-DV r q‖ ≤ M * ‖p-q‖ :=
    (charField_deriv_sub _ _).trans ((hf.lip r p.1 q.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) hM))
  have h4 (r : ℝ) (_ : r ∈ Icc 0 T) : ‖V r 0‖ ≤ B := by
    simpa [V,Prod.norm_def,hb] using max_le (show ‖(0:E d)‖ ≤ B by simpa) (hf.size r 0)
  obtain ⟨hreg,hg,hl,_⟩ := FlowC1.flow_props (Z:=Y t) ht hu hb hM hb h1 h2 h3 h4
    (fun z => h.deriv z t ht) (fun z => by rw [h.refl t ht];rfl)
  refine ⟨hreg,fun z => (hg z).trans (exp_short hT),fun z y => (hl z y).trans ?_⟩
  have hs := ht.1.trans ht.2
  calc
    _ ≤ M * (2:ℝ)^2 * (T * 2) * ‖z-y‖ := by gcongr <;> exact exp_short hT
    _ = _ := by ring

end KineticRiesz.Impl.LaneA.WeakEnvelope
