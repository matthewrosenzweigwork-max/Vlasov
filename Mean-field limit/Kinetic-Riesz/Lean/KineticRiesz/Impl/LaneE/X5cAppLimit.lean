module

public import KineticRiesz.Impl.LaneE.X5cBoot
public import KineticRiesz.Impl.LaneE.X5cPath
public import KineticRiesz.Impl.LaneE.X5cTVBelow

/-!
# th:main approximation chain, X5c.5: export `x5c_applimit`

Source l.9336-9407 (eq:applimit before the angular cutoff). Binders and the `(g, u)` hypotheses `hgu`
are those of `x5c_boot` (byte for byte). For approximant solutions `Φ^j` of `μ_j = u_j / ∫ u_j` on
`[0,T]` with Lipschitz fields (H1 of `x5c_boot`; X5s discharges it from smoothness), and `hcj` as in
`pr_continuum`:
* the uniform bounds of `x5c_boot` at horizon `T` (velocity increments, density, unit-scale Lipschitz above Coulomb),
* uniform convergence of the flows,
* convergence of the path laws for every bounded continuous `φ` (X5c.4),
* the TV clause of `pr_continuum` (X5c.3, both ranges of `s`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

/-- X5c.5: eq:applimit on `[0,T]` for approximant solutions with Lipschitz fields. -/
theorem x5c_applimit {q : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    (T : ℝ) (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ T Φ)
    (Φj : ℕ → ℝ → Phase d → Phase d)
    (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ))
    (hsol : ∀ᶠ j in atTop, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T (Φj j) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
        LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst))) :
    ∃ (R₀ Λ₀ : ℝ≥0) (P₀ : ℝ),
      (∀ᶠ j in atTop, IsProbDensity (fun z => u j z / ∫ z, u j z) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φj j t z).2 - z.2‖ ≤ P₀ + 1) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          (pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
          (pushDensity f₀ (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume) ∧
        ((d : ℝ) - 2 < s → ∀ t ∈ Icc (0 : ℝ) T, ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
          ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst) x -
            rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst) x'‖ ≤
              Λ₀ * ‖x - x'‖)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ ε) ∧
      (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
        Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (fun z => u j z / ∫ z, u j z)))
          atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f₀)))) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
        etvDist (pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε := by
  obtain ⟨R₀, Λ₀, P₀, hboot⟩ := x5c_boot hd hs0 hs hq hf₀ g u hgu T Φ hΦ
  obtain ⟨-, hgf, -, -, -, hu, -, ha, -⟩ := hgu
  have hu' : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) :=
    fun j => ⟨(hu j).1, (hu j).2.1⟩
  have hmu := eventually_mu hf₀.1 hgf hu' (fun j => (hu j).2.2.2.1) (fun j => (hu j).2.2.2.2) ha
  have hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ ε) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φj j t z).2 - z.2‖ ≤ P₀ + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
        (pushDensity f₀ (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume) ∧
      ((d : ℝ) - 2 < s → ∀ t ∈ Icc (0 : ℝ) T, ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
        ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst) x -
          rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst) x'‖ ≤
            Λ₀ * ‖x - x'‖) := fun ε hε =>
    ((hboot ε hε).and hsol).mono fun j hj => hj.1 T le_rfl (Φj j) hj.2.1 hj.2.2
  have hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖Φ t z - Φj j t z‖ ≤ ε := fun ε hε => (hb ε hε).mono fun j hj => hj.1
  have hL1 : Tendsto (fun j => ∫ z, |f₀ z - u j z / ∫ z, u j z|) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j => 2 * |(∫ z, u j z) - 1|) atTop (𝓝 0) := by
      have := ((ha.sub_const 1).abs).const_mul 2
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun j => integral_nonneg fun z => abs_nonneg _)
      (hmu.mono fun j hj => hj.2.2.2.2.2)
  refine ⟨R₀, Λ₀, P₀, ((hb 1 one_pos).and hmu).mono fun j hj =>
    ⟨hj.2.2.2.1, hj.1.2.1, hj.1.2.2.1, hj.1.2.2.2⟩, hconv, fun φ => ?_, ?_⟩
  · exact x5c_pathlaw hΦ.flow_continuous hf₀.1 (hmu.mono fun j hj => hj.2.2.1) hL1 hcj hconv φ
  · by_cases hs2 : (d : ℝ) - 2 < s
    · exact x5c_tv_above (μ := fun j z => u j z / ∫ z, u j z) hd hs0 hs hs2 hf₀.1 hΦ
        ((hmu.and hsol).mono fun j hj => ⟨hj.1.2.2.1, hj.2.1⟩) hL1 hconv
    · exact x5c_tv_below (μ := fun j z => u j z / ∫ z, u j z) hd hs0 (not_lt.1 hs2) hf₀.1 hΦ
        ((hmu.and hsol).mono fun j hj => ⟨hj.1.2.2.1, hj.2.1, hj.2.2⟩)
        ⟨R₀, (hb 1 one_pos).mono fun j hj t ht => (hj.2.2.1 t ht).1⟩ hL1 hconv

end KineticRiesz.Impl.LaneE.X5c
