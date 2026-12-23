module
public import KineticRiesz.Impl.LaneA.GlobalLogShell
public import KineticRiesz.Impl.LaneA.GlobalLogGradient
public import KineticRiesz.Impl.LaneA.GlobalLogLip
public import KineticRiesz.Impl.LaneA.GlobalLogCascade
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

variable {g₀ : Z 2 → ℝ}
theorem plane_control (he : EqRange 2 0)
    (hr : ContDiffOn ℝ 2 (kPlane c) {0}ᶜ) (hk : KernelBounds 0 CK (kPlane c))
    (hw : IsAdmissibleWeight W) (hl : IsLengthAdmissible W g₀) (hT : 0 ≤ T) :
    Control T (kPlane c) W g₀ := by
  obtain ⟨C,D,hC,hD,hsp⟩ := log_prefix le_rfl he hr hk hw hl hT
  obtain ⟨J,hJ,hg⟩ := log_gradient le_rfl he hr hk hw hl hT hD
  obtain ⟨A,hA,hd⟩ := log_lip c hw hC hD hJ
  have ha := zero_le_one.trans hA
  have hc : Continuous (fun t => D + cascade A T 0 t) := by unfold cascade;fun_prop
  refine ⟨fun t => D + cascade A T 0 t,hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self,
    fun t => by unfold cascade; positivity,?_⟩
  intro S hs f Φ h
  have hf := hsp S hs f Φ h
  obtain ⟨B,_,hB,_⟩ := weightedCharSol_force_lip_bdd (d:=2) le_rfl hr hk (by norm_num) hw h
  have hcs : ∀ t ∈ Icc 0 S,LipschitzWith (cascade A T 0 t).toNNReal
      (vlasovForce (kPlane c) (f t)) := by
    refine cascade_bound (F:=fun t => vlasovForce (kPlane c) (f t)) hA hT hs ⟨B,hB⟩ ?_
    intro a hcont hp hL t ht
    have hir : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
    have hgrad := hg t ⟨ht.1,ht.2.trans hs⟩ f Φ (restrict_solution h ht.2)
      (fun v hv => (hf _ (hir hv)).2.2) a hcont hp (fun v hv => hL _ (hir hv))
    obtain ⟨hμ,hζ,hf'⟩ := hf t ht
    exact hd t _ (intervalIntegral.integral_nonneg ht.1 (fun u _ => add_nonneg zero_le_one (hp u)))
      (f t) (h.regular t ht).1 (h.nonneg t ht) (h.force_integrable t ht) hμ hζ hf' hgrad
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hu := mem_Icc_of_Ioo ht
  exact ⟨fun x => ((hf t hu).2.2 x).trans
    (le_add_of_nonneg_right (by unfold cascade;positivity)),
    (hcs t hu).weaken (Real.toNNReal_mono (le_add_of_nonneg_left hD))⟩

theorem global_log (hd : 2 ≤ d) (he : EqRange d 0) (c : ℝ)
    (hw : IsAdmissibleWeight w) (hl : IsLengthAdmissible w f₀) :
    vlasovTStar (fun x => c • rieszForce 0 x) w f₀ = ⊤ := by
  obtain ⟨hr,C,hk⟩ := Consequences.scaled_force (d:=d) (s:=0) le_rfl c
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    exact global_of_control le_rfl le_rfl he hr hk hw hl
      (fun t => plane_control he hr hk hw hl t.2)
  exact global_log_high h he hr hk hw hl

end KineticRiesz.Impl.LaneA.WeakEnvelope
