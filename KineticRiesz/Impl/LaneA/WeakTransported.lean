module
public import KineticRiesz.Impl.LaneA.WeakFlowBound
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

theorem weight_radius (hw : IsAdmissibleWeight w) (R : ℝ) :
    ∃ J : ℝ,1 ≤ J ∧ ∀ {x y : Z d}, ‖x-y‖ ≤ 1+R → w x ≤ J * w y := by
  obtain ⟨C,h⟩ := weight_local_comparison hw
  obtain ⟨n,hn⟩ := exists_nat_ge (max 1 (1+R))
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  refine ⟨max 1 (Real.exp (C*n)),le_max_left _ _,?_⟩
  intro x y hxy
  have hh : (1+(0:ℝ))*‖x-y‖ ≤ n := by
    rw [add_zero,one_mul]; exact hxy.trans ((le_max_right _ _).trans hn)
  have ht := shearWeight_chain h le_rfl hn1 hh
  simp only [shearWeight,zero_smul,sub_zero,Prod.mk.eta] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw.1 _).le)

theorem transported_gradient (hw : IsAdmissibleWeight w) (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hL : 1 ≤ L) (hj : ∀ {x y : Z d}, ‖x-y‖ ≤ 1+R → w x ≤ J*w y)
    (he : ∀ᵐ z,z ∈ range e) (hgap : ∀ x y,‖x-y‖ ≤ L*‖e x-e y‖)
    (hd : ∀ x,‖((e x).1-S • (e x).2,(e x).2)-x‖ ≤ R)
    (hf : ContDiff ℝ 1 f₀) (h1 : ∀ z,f₀ z ≤ C*w z) (h2 : ∀ z,‖fderiv ℝ f₀ z‖ ≤ C*w z)
    (hg : ContDiff ℝ 1 g) (hm : ∀ z,g (e z) = f₀ z) :
    (∀ z,g z ≤ C*J*L*shearWeight w S z) ∧
    (∀ z,‖fderiv ℝ g z‖ ≤ C*J*L*shearWeight w S z) := by
  have hj0 := zero_le_one.trans hJ
  have hl0 := zero_le_one.trans hL
  let B := fun z => C*J*L*shearWeight w S z
  have hb : Continuous B := continuous_const.mul (hw.2.1.continuous.comp
    (show Continuous fun z : Z d => (z.1-S • z.2,z.2) by fun_prop))
  have hs : ∀ x, g (e x) ≤ B (e x) := by
    intro x
    rw [hm]
    have hh := hd x
    rw [norm_sub_rev] at hh
    apply (h1 x).trans
    have hz := hj (hh.trans (le_add_of_nonneg_left zero_le_one))
    calc
      _ ≤ C*(J*shearWeight w S (e x)) := mul_le_mul_of_nonneg_left hz hC
      _ = C*J*shearWeight w S (e x) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL) (hw.1 _).le
  have hder : ∀ x, ‖fderiv ℝ g (e x)‖ ≤ B (e x) := by
    intro x
    let U := {z : Z d | L*‖z-e x‖ < 1}
    have ho : IsOpen U := isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
      continuous_const
    have hu : e x ∈ U := by simp [U]
    let A := fun z => ‖g z-g (e x)‖
    let D := fun z => B (e x)*‖z-e x‖
    have ha : Continuous A := (hg.continuous.sub continuous_const).norm
    have hd' : Continuous D := continuous_const.mul (continuous_id.sub continuous_const).norm
    have hu' : (fun z => min (A z) (D z)) =ᵐ[volume.restrict U] A := by
      filter_upwards [ae_restrict_of_ae he,ae_restrict_mem ho.measurableSet] with y hy hy'
      rcases hy with ⟨z,rfl⟩
      apply min_eq_left
      have haz : ‖z-x‖ ≤ 1 := (hgap z x).trans (le_of_lt hy')
      let a : Z d := ((e x).1-S • (e x).2,(e x).2)
      have hmem : segment ℝ x z ⊆ closedBall x 1 :=
        (convex_closedBall x (1:ℝ)).segment_subset (mem_closedBall_self zero_le_one)
          (mem_closedBall.mpr (by rw [dist_eq_norm];exact haz))
      have hgrad (v) (hv : v ∈ segment ℝ x z) : ‖fderiv ℝ f₀ v‖ ≤ C*(J*w a) := by
        apply (h2 v).trans
        apply mul_le_mul_of_nonneg_left _ hC
        apply hj
        apply (norm_sub_le_norm_sub_add_norm_sub v x a).trans
        exact add_le_add (by rw [← dist_eq_norm];exact mem_closedBall.mp (hmem hv))
          (by rw [norm_sub_rev];exact hd x)
      have heq := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
        (fun v _ => hf.differentiable one_ne_zero v) hgrad
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      unfold A D
      rw [hm,hm]
      apply heq.trans
      apply (mul_le_mul_of_nonneg_left (hgap z x)
        (mul_nonneg hC (mul_nonneg hj0 (hw.1 _).le))).trans
      change _ ≤ C*J*L*w a*‖e z-e x‖
      exact le_of_eq (by ring)
    have heq := Measure.eqOn_open_of_ae_eq hu' ho (ha.min hd').continuousOn ha.continuousOn
    exact norm_fderiv_le_of_lip' ℝ (mul_nonneg (by positivity : 0 ≤ C*J*L) (hw.1 _).le)
      (Filter.mem_of_superset (ho.mem_nhds hu) (fun y hy => min_eq_left_iff.mp (heq hy)))
  have ht {F : Z d → ℝ} (h : Continuous F) (ha : ∀ x, F (e x) ≤ B (e x)) :
      ∀ z,F z ≤ B z := by
    have hq : (fun z => min (F z) (B z)) =ᵐ[volume] F := by
      filter_upwards [he] with z hz
      rcases hz with ⟨x,rfl⟩
      exact min_eq_left (ha x)
    have ht := Measure.eq_of_ae_eq hq (h.min hb) h
    exact fun z => min_eq_left_iff.mp (congrFun ht z)
  exact ⟨ht hg.continuous hs, ht (hg.continuous_fderiv one_ne_zero).norm hder⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
