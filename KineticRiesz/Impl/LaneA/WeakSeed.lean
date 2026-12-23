module
public import KineticRiesz.Impl.LaneA.WeakTrialGap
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

def ShearWindow (w : Z d → ℝ) (T J : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ {x y : Z d}, ‖x-y‖ ≤ 3 → shearWeight w t x ≤ J * shearWeight w t y

theorem shear_window (hw : IsAdmissibleWeight w) (T : ℝ) :
    ∃ J : ℝ, 1 ≤ J ∧ ShearWindow w T J := by
  obtain ⟨C,h⟩ := weight_local_comparison hw
  obtain ⟨n,hn⟩ := exists_nat_ge (max 1 ((1+T)*3))
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  refine ⟨max 1 (Real.exp (C*n)),le_max_left _ _,?_⟩
  intro t ht x y hxy
  have h' : (1+t)*‖x-y‖ ≤ n := by
    apply le_trans _ ((le_max_right _ _).trans hn)
    gcongr <;> linarith [ht.1,ht.2]
  exact (shearWeight_chain h ht.1 hn1 h').trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw.1 _).le)

theorem shear_free (S t : ℝ) (w : Z d → ℝ) (z : Z d) :
    shearWeight w S (z.1-t • z.2,z.2) = shearWeight w (S+t) z := by
  simp only [shearWeight,add_smul]
  rw [sub_sub, add_comm (t • z.2)]

structure Seed (S C D : ℝ) (w g : Z d → ℝ) : Prop where
  reg : ContDiff ℝ 1 g
  nn : ∀ z,0 ≤ g z
  size : ∀ z,g z ≤ C * shearWeight w S z
  grad : ∀ z,‖fderiv ℝ g z‖ ≤ C * shearWeight w S z
  lip : ∀ x y, ‖x-y‖ ≤ 2 → ‖fderiv ℝ g x-fderiv ℝ g y‖ ≤ D * shearWeight w S y * ‖x-y‖

theorem seed_of_hessian (hw : IsAdmissibleWeight w) (hJ : ShearWindow w T J)
    (ht : S ∈ Icc 0 T) (hg : ContDiff ℝ 1 g) (hL : LocallyLipschitz (fderiv ℝ g))
    (hn : ∀ z,0 ≤ g z) (hf : ∀ z,g z ≤ C * shearWeight w S z)
    (hd : ∀ z,‖fderiv ℝ g z‖ ≤ C * shearWeight w S z)
    (hD : 0 ≤ D) (h2 : ∀ᵐ z,‖fderiv ℝ (fderiv ℝ g) z‖ ≤ D * shearWeight w S z) :
    Seed S C (D*J) w g := by
  refine ⟨hg,hn,hf,hd,?_⟩
  intro x y hxy
  let h := x-y
  let a : Z d → ℝ := fun z => ‖fderiv ℝ g (z+h)-fderiv ℝ g z‖
  let b : Z d → ℝ := fun z => D*J*shearWeight w S z*‖h‖
  have ha : Continuous a := by
    have hc := (contDiff_one_iff_fderiv.mp hg).2
    exact ((hc.comp (continuous_id.add continuous_const)).sub hc).norm
  have hb : Continuous b := by
    have hwc := hw.2.1.continuous
    unfold b shearWeight
    fun_prop
  have : (volume : Measure (Z d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hle : a ≤ᵐ[volume] b := by
    filter_upwards [norm_sub_le_of_ae_fderiv_le volume hL
      (Ψ:=fun z => D * shearWeight w S z) h2 h] with z hz
    apply hz
    intro θ hθ
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD
    apply hJ S ht
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) hθ.2).trans (hxy.trans (by norm_num))
  have he : (fun z => min (a z) (b z)) = a := Measure.eq_of_ae_eq
    (hle.mono (fun _ hz => min_eq_left hz)) (ha.min hb) ha
  have hy : a y ≤ b y := min_eq_left_iff.mp (congrFun he y)
  simpa only [a,b,h,add_sub_cancel] using hy

end KineticRiesz.Impl.LaneA.WeakEnvelope
