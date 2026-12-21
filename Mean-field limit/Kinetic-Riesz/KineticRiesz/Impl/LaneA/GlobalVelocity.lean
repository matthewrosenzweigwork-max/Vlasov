module
public import KineticRiesz.Impl.LaneA.GlobalSplit
public import KineticRiesz.Impl.LaneI.X7gGP6u
public import KineticRiesz.Impl.LaneD.X7gCut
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

variable {μ₀ : Measure (Z d)} {A P : ℝ}

open KineticRiesz.Impl.LaneE.SingIBP
open KineticRiesz.Impl.LaneD.X7g

variable {q : ℝ}

variable {u Δ W : ℝ}
open KineticRiesz.Impl.LaneK.X7gGP4c
open KineticRiesz.Impl.LaneI.X7gGP5b
open KineticRiesz.Impl.LaneI.X7gGP5d


variable {G₀ : Set (Z d)} {v : E d} {z₀ : Z d}
theorem FlowData.velocity_sweep (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hI : Icc u (u+Δ) ⊆ Icc 0 S)
    (hΔ : 0 ≤ Δ) (z₀ : Z d) :
    ENNReal.ofReal ‖V Φ (u+Δ) z₀ - V Φ u z₀‖ ≤
      ENNReal.ofReal |c| * ∫⁻ z, sweep s Φ u Δ z₀ z ∂μ₀ := by
  let _ := h.prob
  let I := Icc u (u+Δ)
  let m := volume.restrict I
  let a (t : ℝ) := ∫ z,kScale s c (sep Φ t (z₀,z)) ∂μ₀
  have hb := h.joint_sep hI μ₀ z₀
  have hk : Measurable (rieszForce (d:=d) s) := by unfold rieszForce;fun_prop
  have he : AEMeasurable (fun q : ℝ × Z d => sep Φ q.1 (z₀,q.2)) (m.prod μ₀) := by
    exact hb.neg.congr (ae_of_all _ fun q => by simp [sep,neg_sub])
  have ha : AEStronglyMeasurable a m := by
    have haux : Measurable (kScale (d:=d) s c) := by unfold kScale;fun_prop
    exact (haux.comp_aemeasurable he).aestronglyMeasurable.integral_prod_right'
  obtain ⟨B,_,hf⟩ := h.force_each hs hd
  have hi : Integrable a m := by
    apply (integrable_const (|c| * B)).mono' ha
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨_,hb'⟩ := hf _ (hI ht) z₀
    unfold a kScale
    rw [integral_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hb') (abs_nonneg _)
  have h0 : u ≤ u+Δ := by linarith
  have hder (x) (hx : x ∈ Ioo u (u+Δ)) :
      HasDerivWithinAt (fun v => V Φ v z₀) (a x) (Ioi x) x :=
    ((hasFDerivAt_snd (𝕜:=ℝ) (E:=Pos d) (F:=Pos d)).comp_hasDerivAt x
      ((h.ode z₀ _ (hI (Ioo_subset_Icc_self hx))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hI))).hasDerivWithinAt
  have hftc : V Φ (u+Δ) z₀ - V Φ u z₀ = ∫ t, a t ∂m := by
    unfold m I
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h0]
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h0
      ((h.motion z₀).snd.mono hI) hder
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h0).2 hi)).symm
  rw [hftc,ofReal_norm]
  apply (enorm_integral_le_lintegral_enorm a).trans
  have hl (t) : ‖a t‖ₑ ≤ ENNReal.ofReal |c| *
      ∫⁻ z, ‖rieszForce s (sep Φ t (z,z₀))‖ₑ ∂μ₀ := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    change ‖kScale s c (sep Φ t (z₀,z))‖ₑ ≤ ENNReal.ofReal |c| * ‖rieszForce s (sep Φ t (z,z₀))‖ₑ
    rw [← ofReal_norm,kScale,norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _),
      ofReal_norm,show sep Φ t (z₀,z) = -sep Φ t (z,z₀) from by simp [sep,neg_sub]]
    simp [rieszForce]
  apply (lintegral_mono hl).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_lintegral_swap (f:=fun t z => ‖rieszForce s (sep Φ t (z,z₀))‖ₑ)
    (hk.comp_aemeasurable hb).enorm

end KineticRiesz.Impl.LaneA.WeakEnvelope
