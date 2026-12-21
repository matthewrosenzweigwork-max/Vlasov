module

public import KineticRiesz.Pro.ThMainEasy
public import KineticRiesz.Pro.ThMainAbove
public import KineticRiesz.Pro.ThMainAssembly
public import KineticRiesz.Frozen.LaneF.ExtraCond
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

theorem bumps (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d - q) (hf : IsRotationAdmissible s q hq f)
    (horb : orbitExcess d q s < 1 / 4) : Bumps s q hq f := by
  rcases le_or_gt s ((d:ℝ)-2) with h|h
  · exact bumps_easy hd hs0 hs hf (.inl h)
  · exact bumps_above hd hs0 hs hq hp hf horb h

/-- Reduction to one smooth datum and one fixed time. -/
theorem of_rows (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4) (hr : rows s q hq) :
    ∃ Q : (N : ℕ) → Config d N → ℝ,
      (∀ N, Measurable (Q N) ∧ (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
        IsSymmetric (configMeas (Q N))) ∧
      InitCond f₀ (fun N => configMeas (Q N)) ∧
      (VlasovEnergyFinite s f₀ → EnergyCond s f₀ (fun N => configMeas (Q N))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q N))) ∧
          EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N)) (densMeas f₀)
            (charPathOf hΦ.flow_continuous) ∧
          FixedLabelsLaw (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
          Tracking (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => Φ t) ∧
          (q = 0 → TVFixed (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => pushDensity f₀ Φ t))) ∧
      (∀ N, LowerSemicontinuous (Q N)) ∧
      (Continuous f₀ → ∀ N, Continuous (Q N)) ∧
      (LocallyLipschitz f₀ → ∀ N, LocallyLipschitz (Q N)) ∧
      (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ N, ContDiff ℝ k (Q N)) ∧
      (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ N, LocHolderCk k η (Q N)) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N)) ∧
      (HasCompactSupport f₀ → ∀ N, HasCompactSupport (Q N)) ∧
      (q = 0 →
        (∀ N, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∃ u w : Phase d → ℝ, IsProbDensity u ∧ IsProbDensity w ∧
          ∀ Z, Q N Z = a * ∏ i, u (Z i) + (1 - a) * ∏ i, w (Z i)) ∧
        Tendsto (fun N => InformationTheory.klDiv (configMeas (Q N)) (prodLaw f₀ N) / (N : ℝ≥0∞))
          atTop (𝓝 0)) :=

  assemble hd hs0 hs f₀ hf₀ (bumps hd hs0 hs hp hf₀ horb) hr

#print axioms of_rows
end KineticRiesz.Pro.ThMain
