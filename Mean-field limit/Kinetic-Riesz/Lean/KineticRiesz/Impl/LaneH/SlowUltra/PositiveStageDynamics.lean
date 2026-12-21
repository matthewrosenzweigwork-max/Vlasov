module
public import KineticRiesz.Impl.LaneH.SlowUltra.StageParticleEnergy

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal ContDiff NNReal
variable {d : ℕ}

def CompactStage.particlePositiveLaw {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (N : ℕ) : Measure (Config d N) :=
  eqTwoLaw (swapIso hd) (A.centralLaw N) (endFlow d N s (-A.h)) (endFlow d N s A.h)

/-- Both endpoints of the actual unconditioned packet trajectories are used
in the positive-target law; the energy/test error is uniform in large N
and there is no appeal to product propagation of chaos for this part. -/
theorem CompactStage.positive_particle_energy_and_observation {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (hε : 0 ≤ ε) (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) {φ : Pos d → ℝ} {L : ℝ≥0}
    (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (swapFirstTwo hd x) ≤ 1)
    (hL : LipschitzWith L φ) :
    ∀ᶠ N in atTop,
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂A.particlePositiveLaw N) ≤
        ENNReal.ofReal (2*ε+δ) ∧
      ∀ i : Fin N, (∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩) i).1 ∂A.particlePositiveLaw N) ≤
        1/2 + L*A.h*(1+2*(vlasovEnergy s f + 2*ε+δ)) := by
  have hP := A.centralLaw_probability hG hGP
  filter_upwards [A.central_energy_error_large hs hsd hε hG hGK hGP hδ] with N hN
  let H := fun x : ℝ => ENNReal.ofReal |x-vlasovEnergy s f|
  have hH : Measurable H := (measurable_id.sub_const _).abs.ennreal_ofReal
  constructor
  · change (∫⁻ Z, H (particleEnergy s Z) ∂eqTwoLaw (swapIso hd) (A.centralLaw N)
      (endFlow d N s (-A.h)) (endFlow d N s A.h)) ≤ _
    rw [lintegral_eqTwoLaw_energy hs hsd _ _ hH]
    exact hN
  intro i
  have hI : Integrable (fun Z : Config d N => |particleEnergy s Z-vlasovEnergy s f|) (A.centralLaw N) := by
    refine ⟨(hH.comp (particleEnergy_measurable s N)).ennreal_toReal.aestronglyMeasurable.congr
      (ae_of_all _ fun _ => ENNReal.toReal_ofReal (abs_nonneg _)),?_⟩
    simpa only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs,abs_abs] using hN.trans_lt ENNReal.ofReal_lt_top
  have hJ : Integrable (fun Z : Config d N => particleEnergy s Z-vlasovEnergy s f) (A.centralLaw N) :=
    (integrable_norm_iff ((particleEnergy_measurable s N).sub_const _).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs] using hI)
  have hE : Integrable (particleEnergy s) (A.centralLaw N) :=
    (hJ.add (integrable_const _)).congr (ae_of_all _ fun Z => sub_add_cancel ..)
  have hMean : (∫ Z, particleEnergy s Z ∂A.centralLaw N) ≤ vlasovEnergy s f + 2*ε+δ := by
    have h := integral_mono hJ hI (fun Z => le_abs_self (particleEnergy s Z-vlasovEnergy s f))
    rw [integral_sub hE (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hI.aestronglyMeasurable] at h
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    linarith
  have hTest := (time_bound_eqTwoLaw_at_mean_energy hs hsd A.hpos.le hT (Nat.zero_lt_of_lt i.2)
    (A.centralLaw N) (A.centralLaw_ae_noCollision hG hGP N) hE (swapIso hd) hφb
    (fun x => by simpa only [swapIso_apply] using hφS x) hL).2.2 i
  have hPhiM := funext (endFlow_eq_exactFlowAt hs.le A.hpos.le (show -A.h ∈ Icc (-A.h) A.h from
    ⟨le_rfl,by linarith [A.hpos]⟩) (d:=d) (N:=N))
  have hPhiP := funext (endFlow_eq_exactFlowAt hs.le A.hpos.le (show A.h ∈ Icc (-A.h) A.h from
    ⟨by linarith [A.hpos],le_rfl⟩) (d:=d) (N:=N))
  rw [← hPhiM,← hPhiP] at hTest
  apply hTest.trans
  have hPos : 0 ≤ (L:ℝ)*A.h := mul_nonneg (NNReal.coe_nonneg _) A.hpos.le
  gcongr

end KineticRiesz.Impl.LaneH.SlowUltra
