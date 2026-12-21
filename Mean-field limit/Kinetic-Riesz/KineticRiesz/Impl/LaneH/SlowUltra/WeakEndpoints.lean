module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointStrong
public import KineticRiesz.Impl.LaneH.SlowUltra.PhaseProductDichotomy
public import KineticRiesz.Impl.LaneH.SlowUltra.SmoothNarrow
public import KineticRiesz.LaneG.FailureSmooth

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneH.GibbsUltra
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

def CompactPOC (d : ℕ) (s : ℝ) : Prop :=
  ∀ (g : Phase d → ℝ) (F : ℝ → Phase d → ℝ) (T : ℝ) (hT : 0 < T),
    IsProbDensity g → ContDiff ℝ ∞ g → HasCompactSupport g → IsUniqueSmoothSol s g 0 T F →
    ∀ ψ : Phase d → ℝ, ContDiff ℝ ∞ ψ → (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) →
      Tendsto (productMeanAt s hT.le ψ g) atTop (𝓝 (∫ z, ψ z * F T z))

theorem compactPOC_of_not_slow_part2 {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    {hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))}
    (h : ¬ th_slow_part2_stmt d hd s hs hsd hcase) : CompactPOC d s := by
  intro g F T hT hg hgs hK hF ψ hψ hψ01
  by_contra hn
  exact h (compact_product_phase_failure_at hs hsd hT hg hgs hK hF hψ hψ01 hn)

def firstEndpointLaw (s t : ℝ) (g : Phase d → ℝ) (N : ℕ) : Measure (Phase d) :=
  if h : 0 < N then ((prodLaw g N).map (endFlow d N s t)).map (fun Z => Z ⟨0,h⟩) else densMeas g

theorem firstEndpointLaw_probability {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (N : ℕ) :
    IsProbabilityMeasure (firstEndpointLaw s t g N) := by
  unfold firstEndpointLaw
  split
  next h =>
    have := LaneE.prodLaw_isProbabilityMeasure hg N
    have hE : IsProbabilityMeasure ((prodLaw g N).map (endFlow d N s t)) := by
      refine ⟨?_⟩
      rw [Measure.map_apply (endFlow_measurable (Or.inl ⟨hs,hsd⟩) t) MeasurableSet.univ,preimage_univ,measure_univ]
    exact ⟨by rw [Measure.map_apply (measurable_pi_apply (⟨0,h⟩ : Fin N)) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  next => exact LaneE.densMeas_isProbabilityMeasure hg

theorem firstEndpointLaw_compact_forward (hd : 2 ≤ d) {s T : ℝ}
    (hs : 0 < s) (hsd : s < d) (hT : 0 < T) (hP : CompactPOC d s)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g) (hK : HasCompactSupport g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 T F) (f : Phase d →ᵇ ℝ) :
    Tendsto (fun N => ∫ z, f z ∂firstEndpointLaw s T g N) atTop (𝓝 (∫ z, f z ∂densMeas (F T))) := by
  have hFu := unique_of_compact_sol hs hsd hT.le hg hgs hK hF
  have hFT := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg hT le_rfl hT.le hF T ⟨hT.le,le_rfl⟩
  have hFTm := (SpatialDecay.contDiff_slice (show T ∈ Icc (0:ℝ) T from ⟨hT.le,le_rfl⟩) hF.smooth).continuous.measurable
  have hKp (N : ℕ) : IsProbabilityMeasure (firstEndpointLaw s T g N) := firstEndpointLaw_probability hs hsd hg N
  have := LaneE.densMeas_isProbabilityMeasure hFT
  apply narrow_from_smooth_unit _ f
  intro ψ hψ hψ01
  have hh := hP g F T hT hg hgs hK hFu ψ hψ hψ01
  rw [integral_densMeas_eq hFTm hFT.1,show (fun z => F T z * ψ z) = (fun z => ψ z * F T z) from
    funext (fun z => mul_comm ..)]
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hnc : ∀ᵐ Z ∂prodLaw g N, NoCollision Z := by
    rw [← densLaw_prodDens hg.1 hgs.continuous.measurable]
    exact ae_noCollision_densLaw (by omega) (prodDens g N)
  let τ : Icc (0:ℝ) T := ⟨T,hT.le,le_rfl⟩
  let i : Fin N := ⟨0,hN⟩
  simp only [firstEndpointLaw,dite_eq_left hN,productMeanAt,particleTestAt]
  change (∫ Z, ψ (particlePath (odeField s 1) T Z τ i) ∂prodLaw g N) =
    ∫ z, ψ z ∂(((prodLaw g N).map (endFlow d N s T)).map (fun Z => Z i))
  have h1 : (∫ z, ψ z ∂(((prodLaw g N).map (endFlow d N s T)).map (fun Z => Z i))) =
      ∫ Z, ψ (Z i) ∂((prodLaw g N).map (endFlow d N s T)) :=
    integral_map (measurable_pi_apply i).aemeasurable hψ.continuous.aestronglyMeasurable
  have h2 : (∫ Z, ψ (Z i) ∂((prodLaw g N).map (endFlow d N s T))) =
      ∫ Z, ψ ((endFlow d N s T Z) i) ∂prodLaw g N :=
    integral_map (endFlow_measurable (Or.inl ⟨hs,hsd⟩) T).aemeasurable
      (hψ.continuous.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
  rw [h1,h2]
  apply integral_congr_ae
  filter_upwards [hnc] with Z hz
  rw [show endFlow d N s T Z = _ from endFlow_eq_particlePath hs.le τ hz]


theorem firstEndpointLaw_compact_backward (hd : 2 ≤ d) {s T : ℝ}
    (hs : 0 < s) (hsd : s < d) (hT : 0 < T) (hP : CompactPOC d s)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g) (hK : HasCompactSupport g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g (-T) T F) (f : Phase d →ᵇ ℝ) :
    Tendsto (fun N => ∫ z, f z ∂firstEndpointLaw s (-T) g N) atTop (𝓝 (∫ z, f z ∂densMeas (F (-T)))) := by
  let gR := fun z => g (vflip z)
  let FR := fun t z => F (-t) (vflip z)
  let C : C(Phase d,Phase d) := ⟨vflip,vflip.continuous⟩
  have hB := isSmoothRieszSol_rev hF
  have hFR : IsSmoothRieszSol s 1 gR 0 T FR :=
    LocalCont.sol_mono hB (neg_nonpos.mpr hT.le) (show T ≤ -(-T) by simp)
  have hh := firstEndpointLaw_compact_forward hd hs hsd hT hP (prob_vflip hg)
    (hgs.comp vflip.contDiff) (hK.comp_homeomorph vflip.toHomeomorph) hFR (f.compContinuous C)
  have hm := (SpatialDecay.contDiff_slice (show -T ∈ Icc (-T) T from ⟨le_rfl,by linarith⟩) hF.smooth).continuous.measurable
  have ht : (∫ z, f.compContinuous C z ∂densMeas (FR T)) = ∫ z, f z ∂densMeas (F (-T)) := by
    change (∫ z, f (vflip z) ∂densMeas (fun z => F (-T) (vflip z))) = _
    rw [← densMeas_vflip hm]
    have he : AEStronglyMeasurable (fun z => f (vflip z)) ((densMeas (F (-T))).map vflip) :=
      (f.continuous.comp vflip.continuous).aestronglyMeasurable
    rw [integral_map vflip.continuous.measurable.aemeasurable he]
    simp only [vflip_vflip]
  rw [ht] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hnc : ∀ᵐ Z ∂prodLaw gR N, NoCollision Z := by
    rw [← densLaw_prodDens (prob_vflip hg).1 (hgs.comp vflip.contDiff).continuous.measurable]
    exact ae_noCollision_densLaw (by omega) (prodDens gR N)
  have hEq := endpoint_product_signed_law hs hsd hT.le hg hgs.continuous.measurable
    (by omega : 1 ≤ d) (N := N)
  rw [← endFlow_lawAt hs.le _ hnc] at hEq
  simp only [firstEndpointLaw,dite_eq_left hN,hEq]
  rw [Measure.map_map (measurable_pi_apply (⟨0,hN⟩ : Fin N)) continuous_velRev.measurable]
  have he : (fun Z : Config d N => Z ⟨0,hN⟩) ∘ velRev = vflip ∘ fun Z => Z ⟨0,hN⟩ := rfl
  rw [he,← Measure.map_map vflip.continuous.measurable (measurable_pi_apply (⟨0,hN⟩ : Fin N)),
    integral_map vflip.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  rfl

end KineticRiesz.Impl.LaneH.SlowUltra
