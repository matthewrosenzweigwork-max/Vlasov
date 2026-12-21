module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointStrong
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointCondition
public import KineticRiesz.Impl.LaneH.SlowUltra.GavgStage
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff
variable {d : ℕ}

def CompactStage.centralLaw {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (N : ℕ) : Measure (Config d N) :=
  mixtureProduct A.π (gZero G₀ A.ℓ) N

/-- One event on the original central configuration, prior to both the
independent branch bit and any Galilean shift. -/
def CompactStage.jointEvent {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (N : ℕ) : Set (Config d N) :=
  (endFlow d N s (-A.h) ⁻¹' everyLabel N A.K) ∩
    (endFlow d N s A.h ⁻¹' everyLabel N (swapPhase hd ⁻¹' A.K))

theorem CompactStage.jointEvent_measurable {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d) (N : ℕ) :
    MeasurableSet (A.jointEvent N) :=
  ((endFlow_measurable (Or.inl ⟨hs,hsd⟩) (-A.h)) (measurable_everyLabel A.hK.isClosed.measurableSet N)).inter
    ((endFlow_measurable (Or.inl ⟨hs,hsd⟩) A.h) (measurable_everyLabel
      ((swapPhase_measurePreserving hd).measurable A.hK.isClosed.measurableSet) N))

theorem CompactStage.ae_jointEvent_survival {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀) :
    ∀ᵐ ϖ ∂A.π, Tendsto (fun N => prodLaw (gZero G₀ A.ℓ ϖ) N (A.jointEvent N)ᶜ) atTop (𝓝 0) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have hpM : Measurable (swapPhase hd : Phase d → Phase d) := (swapPhase_measurePreserving hd).measurable
  have hI : Function.Involutive (swapPhase hd : Phase d → Phase d) := by
    intro z; exact Prod.ext ((swapFirstTwo_isometry hd).2.2.1 z.1) ((swapFirstTwo_isometry hd).2.2.1 z.2)
  filter_upwards [A.hsol,A.hKs] with ϖ hϖ hK
  let g := gZero G₀ A.ℓ ϖ
  have hGP' : IsProbDensity g := G4b.isProbDensity_gZero A.hL hGP A.hℓ ϖ
  obtain ⟨hG',hGK'⟩ := g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ ϖ
  have hsol : IsSmoothRieszSol s 1 g (-A.h) A.h (A.sol ϖ) := hϖ.1
  have hsmooth := endpoints_strong_of_l233 hd hMain hs hr A.hpos hGP' hG' hGK' hsol
  have hq (t : ℝ) (ht : t ∈ Icc (-A.h) A.h) : IsProbDensity (A.sol ϖ t) :=
    smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hGP' (by linarith [A.hpos])
      (neg_nonpos.mpr A.hpos.le) A.hpos.le hsol t ht
  exact joint_endpoint_condition
    (fun N => endFlow d N s (-A.h)) (fun N => endFlow d N s A.h)
    (fun _ => endFlow_measurable (Or.inl ⟨hs,hsd⟩) _) (fun _ => endFlow_measurable (Or.inl ⟨hs,hsd⟩) _)
    (hq _ ⟨le_rfl,by linarith [A.hpos]⟩) (hq _ ⟨by linarith [A.hpos],le_rfl⟩)
    A.hK.isClosed.measurableSet (hpM A.hK.isClosed.measurableSet)
    (fun z hz => image_eq_zero_of_notMem_tsupport (fun he => hz (hK.1 he)))
    (fun z hz => by
      have hno : swapPhase hd z ∉ A.K := hz
      rw [← hI z]
      exact image_eq_zero_of_notMem_tsupport (f := fun w => A.sol ϖ A.h (swapPhase hd w)) (fun he => hno (hK.2 he)))
    (hsmooth _ (by simp)).1 (hsmooth _ (by simp)).1

theorem CompactStage.centralLaw_survival {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀) :
    Tendsto (fun N => A.centralLaw N (A.jointEvent N)ᶜ) atTop (𝓝 0) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have := A.hπ
  have hm : Measurable (fun p : PacketParams d A.L × Phase d => gZero G₀ A.ℓ p.1 p.2) := by
    simp_rw [G4b.gZero_eq_sum]
    have hΨm := (G4b.contDiff_packetFun hG A.ℓ).continuous.measurable
    exact measurable_const.mul (Finset.measurable_sum _ (fun j _ =>
      hΨm.comp (measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst))))
  have hP (N : ℕ) : Measurable (fun w => prodLaw (gZero G₀ A.ℓ w) N) := measurable_pi_densMeas hm N
  have hE (N : ℕ) : MeasurableSet (A.jointEvent N)ᶜ := (A.jointEvent_measurable hs hsd N).compl
  have he (N : ℕ) : A.centralLaw N (A.jointEvent N)ᶜ = ∫⁻ w, prodLaw (gZero G₀ A.ℓ w) N (A.jointEvent N)ᶜ ∂A.π :=
    Measure.bind_apply (hE N) (hP N).aemeasurable
  simp_rw [he]
  have hl := tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun N => (Measure.measurable_coe (hE N)).comp (hP N))
    (fun N => ae_of_all _ fun w => by
      have := LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N
      exact (measure_mono (subset_univ _)).trans_eq measure_univ)
    (by simp) (A.ae_jointEvent_survival hMain hs hr hG hGK hGP)
  simpa only [lintegral_zero, Function.comp_apply] using hl

end KineticRiesz.Impl.LaneH.SlowUltra
