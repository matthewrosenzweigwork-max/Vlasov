module

public import KineticRiesz.Impl.LaneE.X5cBootLe
public import KineticRiesz.Impl.LaneE.X5cBootGt
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible

/-!
# th:main approximation chain, X5c.2: the bootstrap `x5c_boot`

Source l.9336-9340 and l.9400-9407 (the first time `P` or `B` exceeds the bound of the solution by one),
route PRD-43 and PRD-51 (C1-C3), reviewer conditions REVIEW_X5C2_Q C1-C5.

* The `(g, u)` hypotheses `hgu` are the conjuncts of `x5a_approx`'s conclusion, byte for byte (C5). They are
  discharged only by `x5a_approx`.
* `R₀, Λ₀, P₀` come before `∀ ε`, and `j₀` (the `∀ᶠ j`) before `∀ T' ≤ T`, `∀ Φ'` and H1 (C3). The
  Lipschitz constant `L'` of H1 does not enter any conclusion constant.
* H2 of the plan (time continuity of the unit-scale Lipschitz seminorm) is not a hypothesis. It is proved
  (`unitLip_cont`), as REVIEW_X5C2_Q Q2 allows.
* Derived inside, never bound (C1): `a_j = ∫ u_j`, `μ_j = u_j / a_j`, `ΛF = 2 Lu`, `δ_j`, `P₀`, `R₀`, `Λ₀`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- X5c.2: the bootstrap for the normalized approximants `μ_j = u_j / ∫ u_j`. -/
theorem x5c_boot {q : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    ∃ (R₀ Λ₀ : ℝ≥0) (P₀ : ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ T' : ℝ, T' ≤ T →
      ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T' Φ' →
      (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T',
        LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖Φ t z - Φ' t z‖ ≤ ε) ∧
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T',
        (pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
        (pushDensity f₀ Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume) ∧
      ((d : ℝ) - 2 < s → ∀ t ∈ Icc (0 : ℝ) T', ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
        ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
          rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
            Λ₀ * ‖x - x'‖) := by
  obtain ⟨hlsc, hgf, -, -, hsup, hu, -, ha, hLip⟩ := hgu
  have hu' : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) :=
    fun j => ⟨(hu j).1, (hu j).2.1⟩
  have hu0 : ∀ j z, 0 ≤ u j z := fun j => (hu j).2.2.2.1
  have hug : ∀ j z, u j z ≤ g z := fun j => (hu j).2.2.2.2
  by_cases hs2 : (d : ℝ) - 2 < s
  · exact boot_gt hd hs0 hs hs2 hf₀.1 hlsc.measurable hgf hsup hu' hu0 hug ha (hLip hs2).1
      (hLip hs2).2 T Φ hΦ
  · exact boot_le hd hs0 (not_lt.1 hs2) hf₀.1 hlsc.measurable hgf hsup hu' hu0 hug ha T Φ hΦ

end KineticRiesz.Impl.LaneE.X5c
