module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactCancellation
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointEntropy
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointStrong
public import KineticRiesz.LaneG.FailureSmooth

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD
open scoped ENNReal ContDiff
variable {d : ℕ}

theorem compact_densMeas_integrable {g ψ : Phase d → ℝ} (hgc : Continuous g) (hK : HasCompactSupport g)
    (hg : ∀ z, 0 ≤ g z) (_hm : Measurable ψ) (hc : Continuous (fun z => g z * ψ z)) :
    Integrable ψ (densMeas g) := by
  rw [densMeas,integrable_withDensity_iff_integrable_smul' hgc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hI : Integrable (fun z => g z * ψ z) (volume : Measure (Phase d)) :=
    hc.integrable_of_hasCompactSupport hK.mul_right
  simpa only [ENNReal.toReal_ofReal (hg _),smul_eq_mul] using hI

theorem compact_densMeas_log_integrable {g : Phase d → ℝ} (hgc : Continuous g)
    (hK : HasCompactSupport g) (hg : ∀ z, 0 ≤ g z) :
    Integrable (fun z => Real.log (g z)) (densMeas g) :=
  compact_densMeas_integrable hgc hK hg hgc.measurable.log (Real.continuous_mul_log.comp hgc)

theorem continuum_log_const_fwd {s B : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgm : Measurable g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 B F)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) B) :
    (∫ z, Real.log (F t z) ∂densMeas (F t)) = ∫ z, Real.log (g z) ∂densMeas g := by
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow (Or.inl ⟨hs,hsd⟩) hF le_rfl hB.le
  obtain ⟨Y,_,_,_,_,hconst,hΦY,_⟩ := charFlow_eq_flow_mp (Or.inl ⟨hs,hsd⟩) hB le_rfl hB.le hF hΦ
  have hprob := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg hB le_rfl hB.le hF t ht
  have hFm := (SpatialDecay.contDiff_slice ht hF.smooth).continuous.measurable
  rw [integral_densMeas_eq hFm hprob.1,integral_densMeas_eq hgm hg.1]
  rw [show (fun z => F t z * Real.log (F t z)) = (fun z => Real.log (F t z) * F t z) from
    funext (fun z => mul_comm ..)]
  rw [integral_sol_comp_flow hs hsd hB hF hΦ ht (fun z => Real.log (F t z))]
  apply integral_congr_ae
  filter_upwards with z
  rw [hΦY t ht,hconst t ht z,mul_comm]

theorem continuum_log_const_bwd {s B : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgm : Measurable g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g (-B) B F) :
    (∫ z, Real.log (F (-B) z) ∂densMeas (F (-B))) = ∫ z, Real.log (g z) ∂densMeas g := by
  let gR := fun z => g (KineticRiesz.LaneA.LocalUniq.vflip z)
  let FR := fun t z => F (-t) (KineticRiesz.LaneA.LocalUniq.vflip z)
  open KineticRiesz.LaneA.LocalUniq in
  have hR : IsSmoothRieszSol s 1 gR 0 B FR :=
    LocalCont.sol_mono (isSmoothRieszSol_rev hF) (neg_nonpos.mpr hB.le) (show B ≤ -(-B) by simp)
  open KineticRiesz.LaneA.LocalUniq in
  have hRev {q : Phase d → ℝ} (hqm : Measurable q) :
      (∫ z, Real.log (q (vflip z)) ∂densMeas (fun z => q (vflip z))) = ∫ z, Real.log (q z) ∂densMeas q := by
    rw [← densMeas_vflip hqm]
    have hme : AEStronglyMeasurable (fun z => Real.log (q (vflip z))) ((densMeas q).map vflip) :=
      (hqm.log.comp vflip.continuous.measurable).aestronglyMeasurable
    rw [integral_map vflip.continuous.measurable.aemeasurable hme]
    simp only [vflip_vflip]
  have h := continuum_log_const_fwd hs hsd hB (prob_vflip hg)
    (hgm.comp KineticRiesz.LaneA.LocalUniq.vflip.continuous.measurable) hR ⟨hB.le,le_rfl⟩
  change (∫ z, Real.log (F (-B) (KineticRiesz.LaneA.LocalUniq.vflip z)) ∂densMeas (FR B)) = _ at h
  rw [hRev hgm] at h
  exact (hRev (SpatialDecay.contDiff_slice (show -B ∈ Icc (-B) B from ⟨le_rfl,by linarith⟩)
    hF.smooth).continuous.measurable).symm.trans h

end KineticRiesz.Impl.LaneH.SlowUltra
