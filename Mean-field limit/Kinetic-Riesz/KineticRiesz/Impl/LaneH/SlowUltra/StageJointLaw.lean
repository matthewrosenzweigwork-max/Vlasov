module
public import KineticRiesz.Impl.LaneH.SlowUltra.StageJointCondition
public import KineticRiesz.Impl.LaneH.SlowUltra.StageEnvelope
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactBranchTime
public import KineticRiesz.LaneG.FailureTimeGen
public import Mathlib.Probability.ConditionalProbability

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal ContDiff
variable {d N : ℕ}

theorem CompactStage.measurable_central {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hG : ContDiff ℝ ∞ G₀) :
    Measurable (fun p : PacketParams d A.L × Phase d => gZero G₀ A.ℓ p.1 p.2) := by
  simp_rw [G4b.gZero_eq_sum]
  have hΨm := (G4b.contDiff_packetFun hG A.ℓ).continuous.measurable
  exact measurable_const.mul (Finset.measurable_sum _ (fun j _ =>
    hΨm.comp (measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst))))

theorem CompactStage.centralLaw_probability {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hG : ContDiff ℝ ∞ G₀) (hGP : IsProbDensity G₀) (N : ℕ) :
    IsProbabilityMeasure (A.centralLaw N) := by
  have := A.hπ
  exact mixtureProduct_probability A.π (ae_of_all _ fun w =>
    G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N (measurable_pi_densMeas (A.measurable_central hG) N)

theorem CompactStage.centralLaw_symmetric {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hG : ContDiff ℝ ∞ G₀) (hGP : IsProbDensity G₀) (N : ℕ) :
    IsSymmetric (A.centralLaw N) :=
  mixtureProduct_symmetric A.π (ae_of_all _ fun w =>
    G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N (measurable_pi_densMeas (A.measurable_central hG) N)

theorem endFlow_comp_perm {s : ℝ} (hs : 0 < s) (hsd : s < d) (t : ℝ)
    (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    endFlow d N s t (Z ∘ σ) = endFlow d N s t Z ∘ σ := by
  rw [endFlow_eq_exactFlowAt hs.le (abs_nonneg t) (mem_endFlow_window t),
    endFlow_eq_exactFlowAt hs.le (abs_nonneg t) (mem_endFlow_window t)]
  exact exactFlowAt_comp_perm (Or.inl ⟨hs,hsd⟩) one_pos (abs_nonneg t)
    (mem_endFlow_window t) σ Z

theorem CompactStage.jointEvent_perm {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    Z ∘ σ ∈ A.jointEvent N ↔ Z ∈ A.jointEvent N := by
  unfold CompactStage.jointEvent
  simp only [mem_inter_iff,mem_preimage,endFlow_comp_perm hs hsd,everyLabel,
    mem_ofPred_eq,Function.comp_apply]
  constructor
  · intro h; exact ⟨fun i => by simpa only [Equiv.apply_symm_apply] using h.1 (σ.symm i),
      fun i => by simpa only [Equiv.apply_symm_apply] using h.2 (σ.symm i)⟩
  · intro h; exact ⟨fun i => h.1 (σ i),fun i => h.2 (σ i)⟩

theorem symmetric_restrict {P : Measure (Config d N)} (hP : IsSymmetric P)
    {E : Set (Config d N)} (hE : MeasurableSet E)
    (hEσ : ∀ Z (σ : Equiv.Perm (Fin N)), Z ∘ σ ∈ E ↔ Z ∈ E) :
    IsSymmetric (P.restrict E) := by
  intro σ
  let F := fun Z : Config d N => Z ∘ σ
  have hF : Measurable F := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hS : F ⁻¹' E = E := Set.ext fun Z => hEσ Z σ
  rw [← hS,← Measure.restrict_map hF hE,hP σ,hS]

theorem symmetric_cond {P : Measure (Config d N)} (hP : IsSymmetric P)
    {E : Set (Config d N)} (hE : MeasurableSet E)
    (hEσ : ∀ Z (σ : Equiv.Perm (Fin N)), Z ∘ σ ∈ E ↔ Z ∈ E) :
    IsSymmetric (ProbabilityTheory.cond P E) := by
  intro σ
  have hm : Measurable (fun Z : Config d N => Z ∘ σ) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ hm.aemeasurable,symmetric_restrict hP hE hEσ σ]

theorem CompactStage.jointEvent_probability_tendsto {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀) :
    Tendsto (fun N => A.centralLaw N (A.jointEvent N)) atTop (𝓝 1) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have := A.centralLaw_probability hG hGP
  have he (N : ℕ) : A.centralLaw N (A.jointEvent N) = 1 - A.centralLaw N (A.jointEvent N)ᶜ := by
    have hc := measure_compl (μ := A.centralLaw N) (A.jointEvent_measurable hs hsd N).compl (measure_ne_top _ _)
    rw [compl_compl,measure_univ] at hc
    exact hc
  simp_rw [he]
  simpa only [tsub_zero] using ENNReal.Tendsto.sub
    (tendsto_const_nhds (x := (1:ℝ≥0∞))) (A.centralLaw_survival hMain hs hr hG hGK hGP) (Or.inl ENNReal.one_ne_top)

def CompactStage.particleJointLaw {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (N : ℕ) : Measure (Config d N) :=
  eqTwoLaw (swapIso hd) (ProbabilityTheory.cond (A.centralLaw N) (A.jointEvent N))
    (endFlow d N s (-A.h)) (endFlow d N s A.h)

theorem CompactStage.jointLaw_endpoint_support {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (N : ℕ) :
    ∀ᵐ Z ∂A.particleJointLaw N, Z ∈ everyLabel N A.K := by
  let P := ProbabilityTheory.cond (A.centralLaw N) (A.jointEvent N)
  have hE : ∀ᵐ Z ∂P, Z ∈ A.jointEvent N := by
    unfold P ProbabilityTheory.cond
    exact Measure.ae_smul_measure (ae_restrict_mem (A.jointEvent_measurable hs hsd N)) _
  refine eqTwoLaw_ae_mem _ P
    (endFlow_measurable (Or.inl ⟨hs,hsd⟩) _).aemeasurable
    (endFlow_measurable (Or.inl ⟨hs,hsd⟩) _).aemeasurable
    (measurable_everyLabel A.hK.isClosed.measurableSet N)
    (fun Z σ => ⟨fun h j => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (σ.symm j),
      fun h j => h (σ j)⟩) (hE.mono (fun _ h => h.1)) ?_
  filter_upwards [hE] with Z hZ
  intro i
  have h := hZ.2 i
  change swapPhase hd (endFlow d N s A.h Z i) ∈ A.K at h
  simpa only [swapIso_apply,swapPhase] using h

end KineticRiesz.Impl.LaneH.SlowUltra
