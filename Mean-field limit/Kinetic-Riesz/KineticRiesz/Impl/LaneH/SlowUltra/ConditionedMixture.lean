module
public import KineticRiesz.Impl.LaneH.SlowUltra.ActualMixtures

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem weightNormed_fairBool (π : Measure Ω) [IsProbabilityMeasure π] {p : Ω → ℝ≥0∞} (hp : Measurable p) :
    weightNormed (π.prod fairBool) (fun w => p w.1) = (weightNormed π p).prod fairBool := by
  have hb : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have h := lintegral_prod (f := fun w : Ω × Bool => p w.1) (ν := fairBool) (μ := π) (hp.comp measurable_fst).aemeasurable
  have he : (∫⁻ w : Ω × Bool, p w.1 ∂π.prod fairBool) = ∫⁻ w : Ω, p w ∂π := by
    simpa only [lintegral_const,measure_univ,mul_one] using h
  unfold weightNormed
  rw [he]
  split
  · rfl
  · rw [Measure.prod_smul_left,prod_withDensity_left hp]

def CompactStage.successProb {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (N : ℕ) (w : PacketParams d A.L) : ℝ≥0∞ := prodLaw (gZero G₀ A.ℓ w) N (A.jointEvent N)

theorem CompactStage.successProb_measurable {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (hG : ContDiff ℝ ∞ G₀) (N : ℕ) : Measurable (A.successProb N) := by
  let g : PacketParams d A.L → Phase d → ℝ := gZero G₀ A.ℓ
  have hPm : Measurable (fun w => prodLaw (g w) N) :=
    measurable_pi_densMeas (F := g) (A.measurable_central hG) N
  exact (Measure.measurable_coe (A.jointEvent_measurable hs hsd N)).comp hPm

theorem CompactStage.successProb_le_one {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hGP : IsProbDensity G₀) (N : ℕ)
    (w : PacketParams d A.L) : A.successProb N w ≤ 1 := by
  have hP := LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

theorem CompactStage.condEnd_bind_eq {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (N : ℕ) (hp : A.centralLaw N (A.jointEvent N) ≠ 0) :
    (weightNormed (A.π.prod fairBool) (fun w => A.successProb N w.1)).bind
      (fun w => A.condEndLaw hs hsd w N) = A.particleJointLaw N := by
  have := A.hπ
  let g : PacketParams d A.L → Phase d → ℝ := gZero G₀ A.ℓ
  let G := A.jointEvent N
  let P : PacketParams d A.L → Measure (Config d N) := fun w => prodLaw (g w) N
  let C := fun w => if P w G = 0 then prodLaw f N else ProbabilityTheory.cond (P w) G
  let μ := weightNormed A.π (A.successProb N)
  have hPm : Measurable P := measurable_pi_densMeas (F:=g) (A.measurable_central hG) N
  have hP (w : PacketParams d A.L) : IsProbabilityMeasure (P w) :=
    LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N
  have hGm : MeasurableSet G := A.jointEvent_measurable hs hsd N
  have hcm : Measurable C := measurable_const.ite
    (measurableSet_eq_fun ((Measure.measurable_coe hGm).comp hPm) measurable_const) (measurable_cond_of_family hPm hGm)
  have hμ : IsProbabilityMeasure μ := weightNormed_probability A.π
    (A.successProb_measurable hs hsd hG N) (A.successProb_le_one hGP N)
  have hMass : (A.π.bind P) G ≠ 0 := hp
  have h0 : μ.bind C = ProbabilityTheory.cond (A.centralLaw N) G :=
    bind_condition_reweight A.π hPm (prodLaw f N) hGm hMass
  let F (b : Bool) (Z : Config d N) (i : Fin N) := branchPhase hd b (endFlow d N s (branchTime A.h b) Z i)
  have hFm (b : Bool) : Measurable (F b) :=
    (branchConfig hd b N).measurable.comp (endFlow_measurable (Or.inl ⟨hs,hsd⟩) _)
  let cE (w : PacketParams d A.L × Bool) : Measure (Config d N) := (C w.1).map (F w.2)
  have hE : Measurable cE := measurable_on_bool_pair
    (fun b => (Measure.measurable_map (F b) (hFm b)).comp hcm)
  have hq (w : PacketParams d A.L × Bool) (hw : P w.1 G ≠ 0) :
      A.condEndLaw hs hsd w N = cE w := by
    unfold CompactStage.condEndLaw conditionedTransformedLaw cE C
    have hw' : prodLaw (gZero G₀ A.ℓ w.1) N (A.jointEvent N) ≠ 0 := hw
    rw [ite_eq_right hw',ite_eq_right hw]
    rfl
  have hμ0 : ∀ᵐ w ∂μ, P w G ≠ 0 := by
    have he : (∫⁻ w, A.successProb N w ∂A.π) ≠ 0 := by
      change (∫⁻ w, P w G ∂A.π) ≠ 0
      rw [← Measure.bind_apply hGm hPm.aemeasurable]
      exact hMass
    unfold μ weightNormed
    rw [ite_eq_right he]
    apply Measure.ae_smul_measure
    rw [ae_withDensity_iff (A.successProb_measurable hs hsd hG N)]
    exact ae_of_all _ (fun _ x => x)
  rw [weightNormed_fairBool A.π (A.successProb_measurable hs hsd hG N)]
  change (μ.prod fairBool).bind (fun w => A.condEndLaw hs hsd w N) = _
  have hEq : (μ.prod fairBool).bind (fun w => A.condEndLaw hs hsd w N) = (μ.prod fairBool).bind cE :=
    Measure.bind_congr_right (ae_prodBool μ (hμ0.mono fun w hw b => hq (w,b) hw))
  have hSym := bind_isSymmetric (μ.prod fairBool) (A.condEndLaw_measurable hs hsd hG N)
    (fun w => conditionedTransformedLaw_symmetric (t:=branchTime A.h w.2) hs hsd (branchPhase hd w.2)
      (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1)
      hf (A.jointEvent_measurable hs hsd) (fun _ => A.jointEvent_perm hs hsd) N)
  rw [hEq] at hSym ⊢
  have hQ (b : Bool) : μ.bind (fun w => cE (w,b)) = (ProbabilityTheory.cond (A.centralLaw N) G).map (F b) := by
    change μ.bind (fun w => (C w).map (F b)) = _
    rw [← Measure.map_bind hcm.aemeasurable (hFm b).aemeasurable,h0]
  have hF0 : F false = endFlow d N s (-A.h) := rfl
  have hF1 : F true = fun Z i =>
      (swapIso hd (endFlow d N s A.h Z i).1,swapIso hd (endFlow d N s A.h Z i).2) := rfl
  have he := (bind_fairBool μ hE).trans (by rw [hQ false,hQ true])
  unfold CompactStage.particleJointLaw eqTwoLaw
  rw [← hF0,← hF1,← he,symmLaw_eq_of_symmetric hSym]

end KineticRiesz.Impl.LaneH.SlowUltra
