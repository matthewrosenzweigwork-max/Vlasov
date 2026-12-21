module
public import KineticRiesz.Impl.LaneA.WeakShifted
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

theorem uniform_step (hd : 2 ≤ d) (hr : ContDiffOn ℝ 2 K {0}ᶜ)
    (hk : KernelBounds s CK K) (he : EqRange d s) (hw : IsAdmissibleWeight w)
    (hC : 0 ≤ C) (H : ℝ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ S ∈ Icc 0 H, ∀ D : ℝ, 0 ≤ D → ∀ g : Z d → ℝ,
      Seed S C D w g → IsFiniteMeasure (density g) →
      ∃ f Φ, IsWeightedCharSol K (shearWeight w S) g T f Φ ∧ f 0 = g := by
  obtain ⟨J,hJ,hj⟩ := shear_window hw (H+1)
  have hsd := KineticRiesz.LaneA.one_add_lt_of_eqRange he
  obtain ⟨N,hN,hn⟩ := kernel_weight_integral hd hr hk hsd hw
  have hj0 : 0 ≤ J := by linarith
  let B := 1+8*J*C*N
  have hb : 8*J*C*N ≤ B := by unfold B; linarith
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB0 : 0 < B := by linarith
  let T := 1/(2*B)
  have ht : 0 < T := by unfold T; positivity
  have ht1 : T ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*B)).2 (by linarith)
  have hbt : B*T ≤ 1/2 := by unfold T; field_simp; exact le_rfl
  refine ⟨T,ht,ht1,?_⟩
  intro S hs D hD g hg hfin
  obtain ⟨F,Y,E',he',hy,hy'⟩ := shifted_trial hd hr hk (by linarith) hw hN hn ht.le hC hD hJ hj
    (show S ∈ Icc 0 (H+1) from ⟨hs.1,by linarith [hs.2]⟩) hg hfin hB hb hbt
  have hz := left_mem_Icc.mpr ht.le
  refine ⟨delivered Y g,Y 0,⟨fun t hu => (hy' t hu).2.2.1,?_,fun t hu => hy.cont _ hz t hu,
    ?_,fun t hu => (hy' t hu).2.1.nn, fun t hu => (hy' t hu).1,?_,?_⟩,?_⟩
  · intro z; rw [hy.refl _ hz]; rfl
  · intro z t hu; rw [(hy' t hu).2.2.2]; exact hy.deriv z _ hz _ hu
  · intro t hu
    have hr' := (hy' t hu).2.1
    exact ⟨hr'.reg,hr'.locally hw he' hj hJ ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 (hu.2.trans ht1)⟩⟩
  · refine ⟨max (2*C*J) E',?_⟩
    intro t hu
    have r := (hy' t hu).2.1
    have heq : ∀ z : Z d,shearWeight (shearWeight w S) t z = shearWeight w (S+t) z :=
      shear_free S t w
    simp only [heq]
    refine ⟨fun z => (r.size _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le),
      fun z => (r.grad _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le),?_⟩
    filter_upwards with z
    exact (r.hess hw he' _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw.1 _).le)
  · funext z; simp only [delivered,hy.refl _ hz, Function.comp_apply,id_eq]

end KineticRiesz.Impl.LaneA.WeakEnvelope
