module
public import KineticRiesz.Impl.LaneA.WeakFinish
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

theorem global_of_control (hd : 2 ≤ d) (hs0 : 0 ≤ s) (he : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hc : ∀ T : ℝ≥0, Control T K w f₀) :
    vlasovTStar K w f₀ = ⊤ := by
  by_contra hn
  let T := (vlasovTStar K w f₀).toNNReal
  obtain ⟨b,hb,f,Φ,h⟩ := controlled_continuation hd s hs0 he K hr CK hk w f₀ hw hl T (hc T)
  have hlt : (T:ℝ≥0∞) < vlasovTStar K w f₀ :=
    (show (T : ℝ≥0∞) < (b:ℝ≥0∞) by exact_mod_cast hb).trans_le
      (le_iSup_of_le b (le_iSup_of_le ⟨f,Φ,h⟩ le_rfl))
  unfold T at hlt
  rw [ENNReal.coe_toNNReal hn] at hlt
  exact lt_irrefl _ hlt

theorem global_of_velocity (hd : 3 ≤ d) (hs0 : 0 ≤ s) (he : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hv : ∀ T : ℝ≥0, VelocityIncrement T K w f₀) :
    vlasovTStar K w f₀ = ⊤ := by
  have hsd : s + 2 < (d:ℝ) := by
    rcases he with ⟨h,_⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩
    · omega
    · subst d;norm_num;linarith
    · subst d;norm_num;linarith
    · linarith [show (5:ℝ) ≤ d by exact_mod_cast h]
  exact global_of_control (by omega) hs0 he hr hk hw hl
    (fun T => control_high (by omega) hs0 he hsd hr hk hw hl (hv T))

theorem log_force_cost [NeZero d] (hd : 2 ≤ d) (hK : KernelBounds 0 CK K)
    (hm : Measurable K) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, 1 ≤ A → ∀ μ : Measure (E d), IsProbabilityMeasure μ →
      ∀ u : E d → ℝ, Measurable u → (∀ x,0 ≤ u x) → μ = ofRho u →
      (∀ᵐ x, u x ≤ C * A ^ d) → ∀ x, ‖∫ y, K (x-y) ∂μ‖ ≤ D * A := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  have ht : 1+(0:ℝ) < (d:ℝ) := by linarith
  have he : edge d 0 ≤ 1 := by
    rw [edge,sub_zero,div_self (sub_pos.mpr hd').ne']
  obtain ⟨q,hq,hc⟩ := sharp_cost hd le_rfl ht he
  refine ⟨max CK 1 * expense d 0 q C,?_,?_⟩
  · have h : 0 ≤ ∫ y : E d, edgeProfile 0 q y := integral_nonneg (fun y => profile_nn ..)
    have h0 : 0 < max CK 1 := lt_max_of_lt_right one_pos
    have h1 := one_pos.trans_le hC
    unfold expense
    positivity
  intro A ha μ hμ u hu hn hμ' hb x
  obtain ⟨hi,hmass⟩ := rho_mass hu hn hμ'
  have heq : bfun 1 1 u = u := by funext z; simp only [bfun,div_one,Real.rpow_one]
  have hN : Normalized 1 1 u := ⟨hn,hu,hi,hmass,heq.symm ▸ hi,by rw [heq,hmass]⟩
  rw [hμ']
  simpa only [mul_one] using force_cost le_rfl ht hq ha hN le_rfl hC hK hm hc hb x

theorem log_velocity (hd : 2 ≤ d) (he : EqRange d 0)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds 0 CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (ht : 0 ≤ T) :
    VelocityIncrement T K w f₀ := by
  have : NeZero d := ⟨by omega⟩
  have hm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
  obtain ⟨C,hC,hcap⟩ := sheet_upper hw hl
  obtain ⟨D,hD,hcost⟩ := log_force_cost hd hk hm hC
  refine velocity_increment hd he hr hk hw ht
    (integrableOn_const (C:=D) measure_Ioo_lt_top.ne) (fun _ => hD) ?_
  intro S _ f Φ h
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
  have hu := mem_Icc_of_Ioo ht'
  have hmp := weighted_mp hd he hr hk hw h hu
  obtain ⟨B,hB⟩ := h.weighted
  obtain ⟨_,_,hρ⟩ := density_shear_bound hd hw
    (fun t ht => (h.regular t ht).1.continuous.measurable) (fun t ht => (hB t ht).1)
  obtain ⟨u,hreg,hn,heq,_⟩ := hρ t hu
  let ζ := (density (f t)).map Prod.fst
  have hsp : (density f₀).map (fun z => (Φ t z).1) = ζ := by
    unfold ζ density
    rw [← h.pushforward t hu,Measure.map_map measurable_fst hmp.measurable]
    rfl
  have : IsProbabilityMeasure ζ := by
    rw [← hsp]
    constructor
    rw [Measure.map_apply (show Measurable (fun z => (Φ t z).1) from hmp.measurable.fst) MeasurableSet.univ,
      preimage_univ,density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hl.1.2.1 (ae_of_all _ hl.1.1),hl.1.2.2,ENNReal.ofReal_one]
  intro A hA hv x
  have hb : ∀ᵐ y, u y ≤ C * A ^ d := by
    apply density_le hreg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hA) _))
    change ζ = ofRho u at heq
    rw [← heq,← hsp];exact hcap _ hmp A hA hv
  rw [(force_represents hm (h.regular t hu).1.continuous.measurable (h.nonneg t hu)
    (h.force_integrable t hu) x).2]
  exact hcost A hA ζ inferInstance u hreg hn heq hb x

theorem global_log_high (hd : 3 ≤ d) (he : EqRange d 0)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds 0 CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) : vlasovTStar K w f₀ = ⊤ :=
  global_of_velocity hd le_rfl he hr hk hw hl
    (fun T => log_velocity (by omega) he hr hk hw hl T.2)

end KineticRiesz.Impl.LaneA.WeakEnvelope
