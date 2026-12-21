module
public import KineticRiesz.Impl.LaneA.WeakCap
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

variable {S p : ℝ}

def Amplitude (a : ℝ → ℝ) (T : ℝ) (K : E d → E d) (w f₀ : Z d → ℝ) : Prop :=
  ∀ S ≤ T, ∀ (f : ℝ → Z d → ℝ) (Φ : ℝ → Z d → Z d),
  IsWeightedCharSol K w f₀ S f Φ →
    ∀ᵐ t ∂volume.restrict (Ioo 0 S), ∀ R : ℝ, 1 ≤ R → (∀ z, ‖(Φ t z).2-z.2‖ ≤ R-1) →
      ∀ x, ‖vlasovForce K (f t) x‖ ≤ a t * R

theorem weighted_mp (hd : 2 ≤ d) (hs : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (h : IsWeightedCharSol K w f₀ T f Φ)
    (ht : t ∈ Icc 0 T) :
    MeasurePreserving (Φ t) volume volume := by
  have hm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
  obtain ⟨L,B,hl,hb⟩ := weightedCharSol_force_lip_bdd hd hr hk
    (by linarith [one_add_lt_of_eqRange hs]) hw h
  exact (charFlow_measurePreserving hl hb (weightedCharSol_force_meas hm h hl)
    h.flow_zero h.flow_ode t ht).2.2

theorem amp_weak (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hg : IsDistribSolution f₀ T μ G) (hG : IsForceOf K T μ G)
    (hρ : WeakBranch s T μ G) :
    ∃ a : ℝ → ℝ, IntegrableOn a (Ioo 0 T) ∧ (∀ t, 0 ≤ a t) ∧ Amplitude a T K w f₀ := by
  have : NeZero d := ⟨by omega⟩
  have hm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
  have hi (S) (hst : S ≤ T) (f Φ) (h : IsWeightedCharSol K w f₀ S f Φ) :=
    weighted_identification hd hs0 hs hr hk hw hg hG hρ hst h
  have he (S) (hst : S ≤ T) (f Φ) (h : IsWeightedCharSol K w f₀ S f Φ)
      (t) (ht : t ∈ Icc 0 S) (x) : represents K (vlasovForce K (f t)) (rho μ t) x := by
    have hmu : rho μ t = (density (f t)).map Prod.fst :=
      congrArg (fun m => Measure.map Prod.fst m) (hi S hst f Φ h t ht)
    rw [hmu]
    exact force_represents hm (h.regular t ht).1.continuous.measurable (h.nonneg t ht)
      (h.force_integrable t ht) x
  rcases hρ with ⟨_,p,⟨hp,_,_,he'⟩,u,hu,hn,heq,hL⟩ | ⟨_,a,ha,hb⟩
  · obtain ⟨C,hC,hcap⟩ := sheet_upper hw hl
    obtain ⟨D,hD,hcost⟩ := field_cost hd hs0 (one_add_lt_of_eqRange hs) hk hm hp he' hC
    obtain ⟨hmem,hint⟩ := norm_time T (one_pos.trans hp) hu hL 0
    refine ⟨fun t => D * (1+0+rnorm p (u t))^2,hint.const_mul _,fun t => by positivity,?_⟩
    intro S hst f Φ h
    have hle : volume.restrict (Ioo 0 S) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo le_rfl hst) le_rfl
    filter_upwards [ae_mono hle hmem,ae_mono hle heq,ae_restrict_mem measurableSet_Ioo]
      with t ht heq' ht'
    have hu' := mem_Icc_of_Ioo ht'
    intro R hR hv x
    have hmp := weighted_mp hd hs hr hk hw h hu'
    have hsp : (density f₀).map (fun z => (Φ t z).1) = ofRho (u t) := by
      unfold ofRho density
      rw [← heq',hi S hst f Φ h t hu',← h.pushforward t hu',Measure.map_map measurable_fst hmp.measurable]
      rfl
    have hum : Measurable (u t) := hu.comp (measurable_const.prodMk measurable_id)
    have hb : ∀ᵐ y, u t y ≤ C * R ^ d := by
      apply density_le hum (by have := one_pos.trans_le hR; have := one_pos.trans_le hC; positivity)
      rw [← hsp]
      exact hcap _ hmp R hR hv
    have hn' : 0 ≤ rnorm p (u t) := ENNReal.toReal_nonneg
    have hnn : 1 + rnorm p (u t) ≤ (1+0+rnorm p (u t))^2 := by nlinarith
    rw [(he S hst f Φ h t hu' x).2]
    exact (hcost R hR (rho μ t) inferInstance (u t) hum (hn t) heq' ht hb x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnn hD) (zero_le_one.trans hR))
  · refine ⟨fun t => |a t|,ha.abs,fun _ => abs_nonneg _,?_⟩
    intro S hst f Φ h
    have hle : volume.restrict (Ioo 0 S) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo le_rfl hst) le_rfl
    filter_upwards [ae_mono hle hb,ae_mono hle hG,ae_restrict_mem measurableSet_Ioo]
      with t hb' hg' ht
    have hu := mem_Icc_of_Ioo ht
    obtain ⟨L,B,hL,_⟩ := weightedCharSol_force_lip_bdd hd hr hk
      (by linarith [one_add_lt_of_eqRange hs]) hw h
    have hv : (G t) =ᵐ[volume] vlasovForce K (f t) := by
      filter_upwards [hg'] with x hx using hx.2.trans (he S hst f Φ h t hu x).2.symm
    have hgf := Measure.eq_of_ae_eq hv hb'.2.continuous (hL t hu).continuous
    intro R hR _ x
    rw [← hgf]
    exact (hb'.1 x).trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hR))

end KineticRiesz.Impl.LaneA.WeakEnvelope
