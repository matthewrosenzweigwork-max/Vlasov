module

public import KineticRiesz.Pro.ThMainConserve
public import KineticRiesz.Impl.LaneD.X7gLag
public import KineticRiesz.Impl.LaneD.X7gEnergy
public import KineticRiesz.Pro.ThMainUpper
public import KineticRiesz.Pro.ThMainWeighted
public import KineticRiesz.Pro.ThMainPush
public import KineticRiesz.Pro.ThMainPosition
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.Impl.LaneD.X7g
open KineticRiesz.Impl.LaneE.X5b
variable {u : ℝ → Phase d → ℝ}

open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion

theorem positive_row (hd : 2 ≤ d) (hs0 : 0 < s) (hs : s < (d:ℝ) - 1) (hq0 : 0 < q)
    (hb : BumpForm q hq f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (Q : (N : ℕ) → Config d N → ℝ)
    (hQ : ∀ N, (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
      IsSymmetric (configMeas (Q N)) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N) ∧
      HasCompactSupport (Q N))
    (hi : InitCond f (fun n => configMeas (Q n)))
    (he : Tendsto (fun n => error s (vlasovEnergy s f) (configMeas (Q n))) atTop (𝓝 0))
    (ha : ∀ η : ℝ≥0∞, 0 < η → Tendsto
      (fun N => configMeas (Q N) {Z | η ≤ avgPath s T Φ Z}) atTop (𝓝 0)) :
    row s q f T hΦ Q := by
  have hp (N) := (hQ N).2.1
  have hnc (N) : ∀ᵐ Z ∂configMeas (Q N), NoCollision Z := by
    rw [ae_iff]
    exact withDensity_absolutelyContinuous _ _ (volume_collision (by omega : 1 ≤ d))
  obtain ⟨hf,hfc,hfs⟩ := bump_props hb
  exact ⟨hQ, hi, he, risk_of_tracking_prob hs0.le (char_meas hΦ.flow_continuous) _ ha,
    tracking_upgrade hd hs0.le hs hf hfc.continuous hfs hT hΦ hi (fun n => (hQ n).2.2.1)
      hnc he ha (bump_energy hd hs0 hs hb hT hΦ), fun h => (hq0.ne' h).elim⟩

#print axioms positive_row

