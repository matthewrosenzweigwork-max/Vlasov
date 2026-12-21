module

public import KineticRiesz.Pro.ThMainTV
public import KineticRiesz.Pro.ThMainVlasov
public import KineticRiesz.Frozen.LaneF.Tracking
public import KineticRiesz.Impl.LaneE.TMaxRange
public import KineticRiesz.Impl.LaneE.CriterionSurv
public import KineticRiesz.Pro.ThMainPaths
public import KineticRiesz.Frozen.LaneF.TVFixed
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

open KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneA.ThClassPathMeas

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG

theorem particle_orbit (hs : 0 ≤ s) (Z : Config d N) :
    ∃ z : ℝ → Config d N, ∀ T : ℝ, ∀ t : Icc (0:ℝ) T,
      particlePath (odeField s 1) T Z t = z t := by
  classical
  by_cases hZ : NoCollision Z
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨fun _ => Z, fun T t => Subsingleton.elim _ _⟩
    have hc : (0:ℝ) < 1 / (N : ℝ) := by positivity
    obtain ⟨w, hw0, hw⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d N)
      (contDiffOn_pairField_riesz (1 / (N : ℝ)) s) (x₀ := Z) hZ (fun T _ => by
        obtain ⟨K, hK, hKU, hb⟩ := apriori_unif hs hc (groupEnergy s (1 / (N : ℝ)) Z)
          ‖Impl.LaneG.Failure.posPart Z‖ T
        exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol =>
          hb γ a b h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) hsol⟩)
    obtain ⟨CK, -, hK⟩ := kernelBounds_rieszForce (d := d) hs
    refine ⟨w, fun T t => particlePath_eq_of_isCFSolution (1 / (N : ℝ))
      (contDiffOn_rieszForce s) hK hs ?_ t⟩
    exact ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
  · refine ⟨fun _ => 0, fun T t => ?_⟩
    have hN : ¬ SurvivesUniquelyOn (odeField s 1) T Z := by
      rintro ⟨z,hz,-⟩
      exact hZ (hz.1 ▸ hz.2.1 0 ⟨le_rfl, t.2.1.trans t.2.2⟩)
    simp only [particlePath, dite_eq_right hN]

variable {S : ℝ} {Φ Ψ : ℝ → Phase d → Phase d}


theorem particle_restrict (hs : 0 ≤ s) (hST : S ≤ T) (Z : Config d N) (t : Icc (0:ℝ) S) :
    particlePath (odeField s 1) S Z t =
    particlePath (odeField s 1) T Z ⟨t, t.2.1, t.2.2.trans hST⟩ := by
  obtain ⟨z,hz⟩ := particle_orbit hs Z
  rw [hz, hz]

theorem risk_restrict (hs : 0 ≤ s) (hST : S ≤ T)
    {f : Phase d → ℝ} (hΨ : IsRieszCharSol s f S Ψ) (hΦ : IsRieszCharSol s f T Φ)
    (he : ∀ t ∈ Icc (0:ℝ) S, Ψ t = Φ t)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] :
    risk s (charPathOf hΨ.flow_continuous) P ≤ risk s (charPathOf hΦ.flow_continuous) P := by
  have ih {U : ℝ} {φ : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f U φ) :
      Integrable (fun Z => (N:ℝ)⁻¹ * ∑ i, loss s (charPathOf h.flow_continuous) Z i) P :=
    (integrable_finsetSum _ (fun i _ => loss_int hs (char_meas _) i)).const_mul _
  refine integral_mono (ih hΨ) (ih hΦ) fun Z => ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => min_le_min le_rfl ?_) (by positivity)
  rw [dist_edist, dist_edist]
  refine ENNReal.toReal_mono (edist_ne_top _ _) ?_
  rw [ContinuousMap.edist_eq_iSup, ContinuousMap.edist_eq_iSup]
  refine iSup_le fun t => le_iSup_of_le (⟨t, t.2.1, t.2.2.trans hST⟩ : Icc (0:ℝ) T) ?_
  change edist (particlePath (odeField s 1) S Z t i) (Ψ t (Z i)) ≤
    edist (particlePath (odeField s 1) T Z ⟨t, t.2.1, t.2.2.trans hST⟩ i) (Φ t (Z i))
  rw [particle_restrict hs hST, he t t.2]


theorem tv_restrict (hs : 0 ≤ s) (hST : S ≤ T) (f : Phase d → ℝ)
    (he : ∀ t ∈ Icc (0:ℝ) S, Ψ t = Φ t)
    (P : Measure (Config d N)) (k : ℕ) :
    tvErr s S P (fun t => pushDensity f Ψ t) k ≤ tvErr s T P (fun t => pushDensity f Φ t) k := by
  refine iSup_le fun h => iSup_le fun t => le_iSup_of_le h
    (le_iSup_of_le (⟨t, t.2.1, t.2.2.trans hST⟩ : Icc (0:ℝ) T) ?_)
  simp only [pushDensity, lawAt, he t t.2, particle_restrict hs hST, le_refl]

def track (s T : ℝ) (Φ : ℝ → Phase d → Phase d) (P : Measure (Config d N)) :=
  ∫⁻ Z, ⨆ t : Icc (0 : ℝ) T, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i,
      (‖(particlePath (odeField s 1) T Z t i).1 - (Φ t (Z i)).1‖ ^ 2
        + ‖(particlePath (odeField s 1) T Z t i).2 - (Φ t (Z i)).2‖ ^ 2)) ∂P

theorem track_restrict (hs : 0 ≤ s) (hST : S ≤ T)
    (he : ∀ t ∈ Icc (0:ℝ) S, Ψ t = Φ t) (P : Measure (Config d N)) :
    track s S Ψ P ≤ track s T Φ P := by
  refine lintegral_mono fun Z => iSup_le fun t => le_iSup_of_le
    (⟨t, t.2.1, t.2.2.trans hST⟩ : Icc (0:ℝ) T) ?_
  simp only [particle_restrict hs hST, he t t.2, le_refl]

