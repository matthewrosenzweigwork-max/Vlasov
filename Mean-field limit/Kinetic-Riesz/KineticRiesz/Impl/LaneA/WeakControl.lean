module
public import KineticRiesz.Impl.LaneA.WeakForceBound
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


def Control (T : ℝ) (K : E d → E d) (w f₀ : Z d → ℝ) : Prop :=
  ∃ a : ℝ → ℝ, IntegrableOn a (Ioo 0 T) ∧ (∀ t, 0 ≤ a t) ∧
    ∀ S ≤ T, ∀ (f : ℝ → Z d → ℝ) (Φ : ℝ → Z d → Z d),
    IsWeightedCharSol K w f₀ S f Φ →
    ∀ᵐ t ∂volume.restrict (Ioo 0 S),
    (∀ x, ‖vlasovForce K (f t) x‖ ≤ a t) ∧
    LipschitzWith (Real.toNNReal (a t)) (vlasovForce K (f t))

theorem control_high (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (hsd : s + 2 < (d:ℝ))
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hvr : VelocityIncrement T K w f₀) :
    Control T K w f₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C,hC,hcap⟩ := sheet_upper hw hl
  obtain ⟨D,hD⟩ := kernel_envelope hs0 hr hk
  obtain ⟨R,hR,hinc⟩ := hvr
  have hC' : 0 ≤ C * R ^ d := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hP : 0 ≤ forceBudget d s (C * R ^ d) :=
    add_nonneg (by norm_num) (mul_nonneg hC' (integral_nonneg (a_nonneg _)))
  refine ⟨fun _ => 2 * D * forceBudget d s (C * R^d),integrableOn_const measure_Ioo_lt_top.ne,
    fun _ => mul_nonneg (mul_nonneg (by norm_num) hD.1) hP,?_⟩
  intro S hst f Φ h
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
  have ht := mem_Icc_of_Ioo ht'
  have hmp := weighted_mp hd hs hr hk hw h ht
  let ζ := (density (f t)).map Prod.fst
  have hsp : (density f₀).map (fun z => (Φ t z).1) = ζ := by
    unfold ζ density
    rw [← h.pushforward t ht,Measure.map_map measurable_fst hmp.measurable]
    rfl
  have hρ : ζ ≤ ENNReal.ofReal (C * R^d) • volume := by
    rw [← hsp]
    exact Measure.le_iff.mpr (hcap _ hmp R hR (hinc S hst f Φ h t ht))
  have hmeas : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
  have : IsProbabilityMeasure ζ := by
    rw [← hsp]
    constructor
    rw [Measure.map_apply (show Measurable (fun z => (Φ t z).1) from hmp.measurable.fst) MeasurableSet.univ,
      preimage_univ,density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hl.1.2.1 (ae_of_all _ hl.1.1),hl.1.2.2,ENNReal.ofReal_one]
  exact force_bound hs0 hsd hC' hρ hD
    (force_represents hmeas (h.regular t ht).1.continuous.measurable (h.nonneg t ht)
      (h.force_integrable t ht))

theorem control_weak (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hl : IsLengthAdmissible w f₀) (hT : 0 ≤ T)
    (hg : IsDistribSolution f₀ T μ G) (hG : IsForceOf K T μ G)
    (hρ : WeakBranch s T μ G) : Control T K w f₀ := by
  have : NeZero d := ⟨by omega⟩
  rcases hρ with h3 | ⟨rfl,a,ha,hb⟩
  · obtain ⟨a,ha,hp,hamp⟩ := amp_weak hd hs0 hs hr hk hw hl hg hG (Or.inl h3)
    apply control_high hd hs0 hs _ hr hk hw hl (velocity_increment hd hs hr hk hw hT ha hp hamp)
    have h3' := h3.1
    have h3R : 3 ≤ (d : ℝ) := by exact_mod_cast h3'
    rcases hs with ⟨_,_⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨_,h⟩
    · omega
    · norm_num at h ⊢; linarith
    · norm_num at h ⊢; linarith
    · linarith
  · refine ⟨fun t => |a t|,ha.abs,fun _ => abs_nonneg _,?_⟩
    intro S hst f Φ h
    have hi := weighted_identification hd hs0 hs hr hk hw hg hG (Or.inr ⟨rfl,a,ha,hb⟩) hst h
    have hle : volume.restrict (Ioo 0 S) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo le_rfl hst) le_rfl
    filter_upwards [ae_mono hle hb,ae_mono hle hG,ae_restrict_mem measurableSet_Ioo]
      with t hb' hg' ht
    have hu := mem_Icc_of_Ioo ht
    obtain ⟨L,B,hL,_⟩ := weightedCharSol_force_lip_bdd hd hr hk
      (by linarith [one_add_lt_of_eqRange hs]) hw h
    have hm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
    have hv : G t =ᵐ[volume] vlasovForce K (f t) := by
      filter_upwards [hg'] with x hx
      rw [hi t hu] at hx
      exact hx.2.trans (force_represents hm (h.regular t hu).1.continuous.measurable
        (h.nonneg t hu) (h.force_integrable t hu) x).2.symm
    have hgf := Measure.eq_of_ae_eq hv hb'.2.continuous (hL t hu).continuous
    have ht' : 0 ≤ a t := (norm_nonneg _).trans (hb'.1 0)
    rw [← hgf,abs_of_nonneg ht']
    exact hb'

abbrev Continuation : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (s : ℝ) (_hs0 : 0 ≤ s) (_hs : EqRange d s)
    (K : Pos d → Pos d) (_hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (_hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (_hw : IsAdmissibleWeight w) (_hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0), Control T K w f₀ →
    ∃ b : ℝ≥0, T < b ∧ ∃ f Φ, IsWeightedCharSol K w f₀ b f Φ

theorem weak_of_continuation (hc : Continuation) : Consequences.Weak := by
  apply weak_of_extension
  intro d hd s hs0 hs K hr CK hk w f₀ hw hl T μ G hg hG hρ
  exact hc hd s hs0 hs K hr CK hk w f₀ hw hl T
    (control_weak hd hs0 hs hr hk hw hl T.2 hg hG hρ)

end KineticRiesz.Impl.LaneA.WeakEnvelope
