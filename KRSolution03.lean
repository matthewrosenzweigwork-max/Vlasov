module
public import KRStatements03
public import KineticRiesz.Frozen.LaneF.CorEqual
public import KineticRiesz.Frozen.LaneF.PrContinuum

section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem riesz_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsRieszCharSol s f₀ T Φ ↔ KineticRiesz.IsRieszCharSol s f₀ T Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR03.riesz_iff]

end PalomarKR03
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Corollary 4.7 (cor:equal, l.5744-5752): along `N = n ⌈n^β⌉^q` with all grids cubes of side
`⌈n^β⌉` (l.5754), th:main and th:class hold under eq:orbits without eq:extra. Both conclusions are
written out (R-C7); clauses guarded by `q = 0` are dropped since `q ≥ 1`. θ is fixed before `μ`, `T`
(l.5756-5757: chosen from the exponents only). -/
theorem cor_equal (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (hq1 : 1 ≤ q) (β : ℝ) (hβ : 2 / (((d - q : ℕ) : ℝ) - 1) < β)
    (hβs : β * max (s - q) 0 < 1) (horb : orbitExcess d q s < 1 / 4) :
    (∀ f₀ : Phase d → ℝ, IsRotationAdmissible s q hq f₀ →
      ∃ Q : (n : ℕ) → Config d (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) → ℝ,
        (∀ n, Measurable (Q n) ∧ (∀ Z, 0 ≤ Q n Z) ∧ IsProbabilityMeasure (configMeas (Q n)) ∧
          IsSymmetric (configMeas (Q n))) ∧
        InitAlong (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) f₀ (fun n => configMeas (Q n)) ∧
        (VlasovEnergyFinite s f₀ →
          EnergyAlong (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) s f₀ (fun n => configMeas (Q n))) ∧
        (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
          ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q n))) ∧
            EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
            FixedLabelsLaw (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
            Tracking (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (fun t => Φ t)) ∧
        (∀ n, LowerSemicontinuous (Q n)) ∧
        (Continuous f₀ → ∀ n, Continuous (Q n)) ∧
        (LocallyLipschitz f₀ → ∀ n, LocallyLipschitz (Q n)) ∧
        (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ n, ContDiff ℝ k (Q n)) ∧
        (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ n, LocHolderCk k η (Q n)) ∧
        (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q n)) ∧
        (HasCompactSupport f₀ → ∀ n, HasCompactSupport (Q n))) ∧
    (∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ δ : ℝ, 0 < δ ∧
            (∀ Ξ, AdmData hq θ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              LikeCond μ δ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
                (arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))) ∧
              EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
                (fun n => arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (∀ Ξ, AdmData hq θ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              Tendsto (fun n => InformationTheory.klDiv ((Ξ n).map Prod.fst)
                  (Measure.pi fun _ : Fin n => densMeas μ) / ENNReal.ofReal (Real.log n))
                atTop (𝓝 0) →
              (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
                (arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))) ∧
              EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
                (fun n => arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))
                (densMeas μ) (charPathOf hΦ.flow_continuous))) :=
  by
    first | exact KineticRiesz.LaneF.cor_equal | (apply KineticRiesz.LaneF.cor_equal <;> assumption) | (simp only [PalomarKR03.riesz_iff, PalomarKR03.tmax_eq] at *; apply KineticRiesz.LaneF.cor_equal <;> assumption)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Proposition 4.6 (pr:continuum, l.5265-5282). The approximants `(g_j, a_j)` are chosen before `T`
(l.5268-5272). R-6b for the flows of `f₀` and of `μ_j`; R-F7 for "smooth with compact support on
[0,T]"; `‖μ_{j,t} - f_t‖₁` is `etvDist` (unhalved). -/
theorem pr_continuum (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀) :
    0 < rieszTMax s f₀ ∧
    (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < rieszTMax s f₀ →
      ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
        ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
    (s ≤ min ((d : ℝ) - 2) (max 2 (3 * ((d : ℝ) - 1) / ((d : ℝ) + 2))) → rieszTMax s f₀ = ⊤) ∧
    (orbitExcess d q s < 1 / 4 →
      ∃ (g : ℕ → Phase d → ℝ) (a : ℕ → ℝ),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) ∧ HasCompactSupport (g j) ∧
          (∀ α z, g j (phaseRotation q hq α z) = g j z) ∧ (∀ z, 0 ≤ g j z) ∧
          (∀ᵐ z, g j z ≤ f₀ z) ∧ 0 < a j ∧ ∫⁻ z, ENNReal.ofReal (g j z) = ENNReal.ofReal (a j) ∧
          BumpForm q hq (fun z => g j z / a j)) ∧
        Tendsto a atTop (𝓝 1) ∧
        ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s f₀ →
          ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∃ (Φj : ℕ → ℝ → Phase d → Phase d)
              (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ)),
              (∀ᶠ j in atTop, IsRieszCharSol s (fun z => g j z / a j) T (Φj j) ∧
                (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => g j z / a j) T Φ' →
                  ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φj j t) ∧
                ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
                  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
                  ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
                    pushDensity (fun z => g j z / a j) (Φj j) t = densMeas (F t)) ∧
              (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
                Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (fun z => g j z / a j)))
                  atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f₀)))) ∧
              ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
                etvDist (pushDensity (fun z => g j z / a j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε) :=
  by
    first | exact KineticRiesz.LaneF.pr_continuum | (apply KineticRiesz.LaneF.pr_continuum <;> assumption) | (simp only [PalomarKR03.riesz_iff, PalomarKR03.tmax_eq] at *; apply KineticRiesz.LaneF.pr_continuum <;> assumption)
end PalomarKR03.LaneF
end
end
