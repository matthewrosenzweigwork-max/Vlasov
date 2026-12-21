module
public import KineticRiesz.Impl.LaneA.WeakTransported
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

theorem weighted_labels (hd : 2 ≤ d) (hr : ContDiffOn ℝ 2 K {0}ᶜ)
    (hk : KernelBounds s CK K) (he : EqRange d s) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hs : 0 ≤ S) (h : IsWeightedCharSol K w f₀ S f Φ) :
    Function.Injective (Φ S) ∧ (∀ᵐ z, z ∈ range (Φ S)) ∧ (∀ z,f S (Φ S z) = f₀ z) ∧
    IsFiniteMeasure (density (f S)) := by
  have hm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
  obtain ⟨L,B,hL,hB⟩ := weightedCharSol_force_lip_bdd hd hr hk
    (by linarith [KineticRiesz.LaneA.one_add_lt_of_eqRange he]) hw h
  have hc := fun u hu => (h.regular u hu).1.continuous
  have hS := right_mem_Icc.mpr hs
  have h0 := left_mem_Icc.mpr hs
  have hi := charFlow_injective hL h.flow_zero h.flow_ode hS
  refine ⟨hi,ae_mem_range_of_mp (h.flow_continuous _ hS) hi (weighted_mp hd he hr hk hw h hS),?_,?_⟩
  · have hp := h.pushforward 0 h0
    rw [show Φ 0 = id from funext h.flow_zero,Measure.map_id] at hp
    have ha := (withDensity_eq_iff_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp hl.2.1.continuous.measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp (hc _ h0).measurable).aemeasurable).mp hp
    have hh : f₀ =ᵐ[volume] f 0 := by
      filter_upwards [ha] with z hz
      exact (ENNReal.ofReal_eq_ofReal_iff (hl.1.1 z) (h.nonneg _ h0 z)).1 hz
    have htr := charFlow_transport_eq hL hB (weightedCharSol_force_meas hm h hL)
      h.flow_zero h.flow_ode hc h.nonneg h.pushforward S hS
    rwa [Measure.eq_of_ae_eq hh hl.2.1.continuous (hc _ h0)]
  · have hfin : IsFiniteMeasure (density f₀) := isFiniteMeasure_withDensity_ofReal hl.1.2.1.2
    rw [← show (density f₀).map (Φ S) = density (f S) from h.pushforward S hS]
    infer_instance

theorem controlled_seed (hd : 2 ≤ d) (hr : ContDiffOn ℝ 2 K {0}ᶜ)
    (hk : KernelBounds s CK K) (he : EqRange d s) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hT : 0 ≤ T) (hc : Control T K w f₀) :
    ∃ C : ℝ, 0 ≤ C ∧ (∃ D : ℝ,0 ≤ D ∧ Seed 0 C D w f₀) ∧
    ∀ S ∈ Icc 0 T, ∀ f Φ, IsWeightedCharSol K w f₀ S f Φ →
      IsFiniteMeasure (density (f S)) ∧ ∃ D : ℝ,0 ≤ D ∧ Seed S C D w (f S) := by
  obtain ⟨A,hA,hf,hg,hh⟩ := length_derivatives hw hl
  obtain ⟨a,ha,hp,hae⟩ := hc
  let R := (1+T)*(∫ t in (0:ℝ)..T,a t)
  let L := Real.exp (∫ t in (0:ℝ)..T,1+a t)
  obtain ⟨J,hJ,hj⟩ := weight_radius hw R
  obtain ⟨I,hI,hi⟩ := shear_window hw T
  have hj0 := zero_le_one.trans hJ
  have hi0 := zero_le_one.trans hI
  have hl1 : 1 ≤ L := Real.one_le_exp (intervalIntegral.integral_nonneg hT
    (fun t _ => add_nonneg zero_le_one (hp t)))
  have hca : A ≤ A*J*L := (le_mul_of_one_le_right hA hJ).trans
    (le_mul_of_one_le_right (by positivity) hl1)
  refine ⟨A*J*L,hA.trans hca,⟨A*I,mul_nonneg hA hi0,?_⟩,?_⟩
  · refine seed_of_hessian hw hi (left_mem_Icc.mpr hT) hl.2.1 hl.2.2.1 hl.1.1 ?_ ?_ hA ?_
    · intro z; simp only [shearWeight,zero_smul,sub_zero,Prod.mk.eta]
      exact (hf z).trans (mul_le_mul_of_nonneg_right hca (hw.1 z).le)
    · intro z; simp only [shearWeight,zero_smul,sub_zero,Prod.mk.eta]
      exact (hg z).trans (mul_le_mul_of_nonneg_right hca (hw.1 z).le)
    · simpa only [shearWeight,zero_smul,sub_zero,Prod.mk.eta] using hh
  intro S hs f Φ h
  have hS := right_mem_Icc.mpr hs.1
  obtain ⟨hinj,he',hlbl,hfin⟩ := weighted_labels hd hr hk he hw hl hs.1 h
  have hab := hae S hs.2 f Φ h
  have ha' := ha.mono_set (Ioo_subset_Ioo le_rfl hs.2)
  have hg' : ∀ x y,‖x-y‖ ≤ L*‖Φ S x-Φ S y‖ := by
    intro x y
    apply (flow_inverse_gap hs.1 h hinj ha' hp (hab.mono (fun _ hb => hb.2)) x y).trans
    have hb : IntegrableOn (fun t => 1+a t) (Ioo 0 T) :=
      (integrableOn_const measure_Ioo_lt_top.ne).add ha
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (ae_of_all _ fun u => add_nonneg zero_le_one (hp u)) (int_oo hT hb))) (norm_nonneg _)
  have hdisp : ∀ x, ‖((Φ S x).1-S • (Φ S x).2,(Φ S x).2)-x‖ ≤ R := by
    intro x
    apply (flow_displacement hs.1 h ha' hp (hab.mono (fun _ hb => hb.1)) x).trans
    exact mul_le_mul (add_le_add le_rfl hs.2) (intervalIntegral.integral_mono_interval
      le_rfl hs.1 hs.2 (ae_of_all _ hp) (int_oo hT ha))
      (intervalIntegral.integral_nonneg hs.1 (fun t _ => hp _)) (by linarith)
  have hr' := h.regular S hS
  obtain ⟨he1,he2⟩ := transported_gradient hw hA hJ hl1 hj he' hg' hdisp hl.2.1 hf hg hr'.1 hlbl
  obtain ⟨D,hd'⟩ := h.weighted
  refine ⟨hfin,|D| * I,mul_nonneg (abs_nonneg _) hi0,
    seed_of_hessian hw hi hs hr'.1 hr'.2 (h.nonneg _ hS) he1 he2 (abs_nonneg _) ?_⟩
  filter_upwards [(hd' S hS).2.2] with z hz
  exact hz.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (hw.1 _).le)

end KineticRiesz.Impl.LaneA.WeakEnvelope
