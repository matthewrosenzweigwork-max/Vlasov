module

public import KineticRiesz.Impl.LaneE.X5sPre
public import KineticRiesz.Impl.LaneA.LemLocal

/-!
# th:main approximation chain, X5s.2 and X5s.3 unconditional

`lem_local` is SEALED (STATEMENT_DECISIONS §SEAL lem_local). Its staged export
`KineticRiesz.Impl.LaneA.lem_local s hs f₀ hf₀ hreg` has the frozen lem_local type, so it discharges the
conditional hypothesis `hLL` (the lem_local proposition at every `μ_i`) of `x5s_lifespan_of_lemLocal` and
`x5_preCutoff_of_lemLocal`. Binders and conclusions are those of the conditional helpers, without `hLL`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5s

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

/-- X5s.2: eventually the approximants `μ_j` have a smooth lifespan beyond `T`. -/
theorem x5s_lifespan {q : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ} (hf₀ : IsRotationAdmissible s q hq f₀)
    (g : Phase d → ℝ) (u : ℕ → Phase d → ℝ)
    (hgu :
      LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧ (∀ z, 0 ≤ g z) ∧
      (∀ α z, g (phaseRotation q hq α z) = g z) ∧
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) ∧
        (∀ α z, u j (phaseRotation q hq α z) = u j z) ∧ (∀ z, 0 ≤ u j z) ∧ (∀ z, u j z ≤ g z)) ∧
      Tendsto (fun j => ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u j z)) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1) ∧
      ((d : ℝ) - 2 < s →
        (∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ j in atTop,
          (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
            edist (u j z) (u j z') / edist z z') ≤ Lu) ∧
        (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
          edist (g z) (g z') / edist z z') < ⊤))
    (T : ℝ) (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ T Φ) :
    ∀ᶠ j in atTop, ENNReal.ofReal T < smoothLifespanFwd s 1 (fun z => u j z / ∫ z, u j z) :=
  x5s_lifespan_of_lemLocal hd hs0 hs hq hf₀ g u hgu T Φ hΦ
    (fun i hs' hf hreg => KineticRiesz.Impl.LaneA.lem_local s hs' _ hf hreg)

/-- X5s.3: eq:applimit before the angular cutoff, for the approximants `μ_j = u_j / ∫ u_j`. -/
theorem x5_preCutoff {q : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ} (hf₀ : IsRotationAdmissible s q hq f₀)
    (g : Phase d → ℝ) (u : ℕ → Phase d → ℝ)
    (hgu :
      LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧ (∀ z, 0 ≤ g z) ∧
      (∀ α z, g (phaseRotation q hq α z) = g z) ∧
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) ∧
        (∀ α z, u j (phaseRotation q hq α z) = u j z) ∧ (∀ z, 0 ≤ u j z) ∧ (∀ z, u j z ≤ g z)) ∧
      Tendsto (fun j => ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u j z)) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1) ∧
      ((d : ℝ) - 2 < s →
        (∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ j in atTop,
          (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
            edist (u j z) (u j z') / edist z z') ≤ Lu) ∧
        (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
          edist (g z) (g z') / edist z z') < ⊤)) :
    ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s f₀ →
      ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
        (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
          ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
        ∃ (Φj : ℕ → ℝ → Phase d → Phase d)
          (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ)),
          (∀ᶠ j in atTop, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T (Φj j) ∧
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φj j t) ∧
            ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
              ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
              ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
                pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t = densMeas (F t)) ∧
          (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
            Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (fun z => u j z / ∫ z, u j z)))
              atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f₀)))) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
            etvDist (pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε :=
  x5_preCutoff_of_lemLocal hd hs0 hs hq hf₀ g u hgu
    (fun i hs' hf hreg => KineticRiesz.Impl.LaneA.lem_local s hs' _ hf hreg)

end KineticRiesz.Impl.LaneE.X5s
