module

public import KineticRiesz.Impl.LaneE.X5sFacts
public import KineticRiesz.Impl.LaneE.N6Gen
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.Shared.freeFlow
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# th:main approximation chain, X5s.2 (CONDITIONAL): the approximants live past `T`

Source l.9166-9173 and l.9400-9407. CONDITIONAL HELPER (distinct name, never a provider). The hypothesis
`hLL` is the frozen proposition of `KineticRiesz.lem_local` (Frozen/LaneA/LemLocal.lean) at
`(s, μ_i)`, `μ_i = u_i / ∫ u_i`, for every index `i`: the frozen text with `f₀` replaced by
`(fun z => u i z / ∫ z, u i z)` (the index is named `i` because clause (3)/(4) binds `j` around an
occurrence of `f₀`). Once `lem_local` is sealed, `hLL` is discharged by
`fun i hs hf hreg => KineticRiesz.lem_local s hs _ hf hreg`.

Only clause (5) forward with `κ = 1` is used (B2Cond's `L ≤ ofReal Tst` branch): if the smooth lifespan
of `μ_j` ended by `T`, then `X5s.x5s_facts` and `N6Top.n6_top_of_facts` (positive `b`) and the bound
for `μ_j` itself (`b = 0`) would bound every smooth solution on `[0,b]`, `b` below the lifespan,
contradicting clause (5). The `(g, u)` hypotheses `hgu` are those of `x5c_boot`, byte for byte.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5s

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal SchwartzMap
open KineticRiesz

variable {d : ℕ}

/-- X5s.2, conditional on the lem:local proposition `hLL` (verbatim at each `μ_i`). Not a provider. -/
theorem x5s_lifespan_of_lemLocal {q : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    (hLL : ∀ i : ℕ, ∀ (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hf₀ : IsProbDensity (fun z => u i z / ∫ z, u i z))
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => u i z / ∫ z, u i z) ∧ HasCompactSupport (fun z => u i z / ∫ z, u i z)) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = (fun z => u i z / ∫ z, u i z)),
    -- (1) unique local smooth rapidly decreasing solution, every fixed coupling
    (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) (-τ) τ f ∧
        ∀ f', IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
      ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f →
        IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f' → ∀ t ∈ Icc a b, f t = f' t) ∧
    -- (2) compact support locally uniformly in time
    (HasCompactSupport (fun z => u i z / ∫ z, u i z) → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f → ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R) ∧
    -- (3),(4) any fixed finite interval [a,b] ∋ 0, small coupling
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => (fun z => u i z / ∫ z, u i z) (freeFlow (-t) z')) z‖ < ε)) ∧
    -- (5) continuation criterion at a finite endpoint (forward and backward); "divergence" read as
    -- unboundedness on [0, lifespan) (R-A13), not as tending to infinity
    (HasCompactSupport (fun z => u i z / ∫ z, u i z) → ∀ κ : ℝ,
      (smoothLifespanFwd s κ (fun z => u i z / ∫ z, u i z) < ⊤ →
        ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ (fun z => u i z / ∫ z, u i z) →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
      (smoothLifespanBwd s κ (fun z => u i z / ∫ z, u i z) < ⊤ →
        ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ (fun z => u i z / ∫ z, u i z) →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ (fun z => u i z / ∫ z, u i z) (-(a : ℝ)) 0 f →
            ∀ t ∈ Icc (-(a : ℝ)) 0,
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B))) :
    ∀ᶠ j in atTop, ENNReal.ofReal T < smoothLifespanFwd s 1 (fun z => u j z / ∫ z, u j z) := by
  have hsd1 : s + 1 < d := by linarith
  have hsr := X5b.lemRange_of hs0 hsd1
  filter_upwards [x5s_facts hd hs0 hs hq hf₀ g u hgu T Φ hΦ] with j hj
  obtain ⟨hprob, hμs, hμc, R, Bρ, L, hR0, hB0, hfacts⟩ := hj
  have h5 := ((hLL j hsr hprob (Or.inl ⟨hμs, hμc⟩)).2.2.2 hμc 1).1
  by_contra hL
  have hL' := not_lt.1 hL
  apply h5 (lt_of_le_of_lt hL' ENNReal.ofReal_lt_top)
  obtain ⟨B, hB⟩ := N6Top.n6_top_of_facts hs0 hs hR0 hB0 hμs hμc hfacts
  obtain ⟨R1, hR1⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hR1' : ∀ z, (fun z => u j z / ∫ z, u j z) z ≠ 0 → ‖z‖ ≤ R1 := fun z hz =>
    mem_closedBall_zero_iff.1 (hR1 (subset_tsupport _ hz))
  obtain ⟨C0, -, hC0⟩ := N6Top.exists_bound_upto hμs hμc 6
  refine ⟨max R R1, max B (N6Top.fieldC d s R1 * C0), fun b hbL f hf t ht => ?_⟩
  have hbT : (b : ℝ) ≤ T := by
    have h1 := lt_of_lt_of_le hbL hL'
    rw [← ENNReal.ofReal_coe_nnreal] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.2).1 h1).le
  rcases (b.2 : (0 : ℝ) ≤ b).lt_or_eq with hb0 | hb0
  · obtain ⟨h1, h2⟩ := hB b hb0 hbT f hf t ht
    exact ⟨h1.trans (closedBall_subset_closedBall (le_max_left _ _)),
      fun i hi x => (h2 i hi x).trans (le_max_left _ _)⟩
  · -- `b = 0`: `f 0 = μ_j`
    have ht0 : t = 0 := le_antisymm (ht.2.trans hb0.symm.le) ht.1
    have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) (fun z => u j z / ∫ z, u j z) 0 b f := hf
    rw [ht0, hf'.initial]
    refine ⟨(closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hR1' z hz))
      isClosed_closedBall).trans (closedBall_subset_closedBall (le_max_right _ _)),
      fun i hi x => ?_⟩
    exact (N6Top.norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hsd1 i hμs hμc hR1' (hC0 i hi) x).trans
      (le_max_right _ _)

end KineticRiesz.Impl.LaneE.X5s
