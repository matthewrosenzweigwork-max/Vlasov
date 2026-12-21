module

public import KineticRiesz.Impl.LaneE.X5sLife
public import KineticRiesz.Impl.LaneE.X5cAppLimit
public import KineticRiesz.Impl.LaneE.TMaxRange
public import KineticRiesz.Impl.LaneA.RieszUniqLip
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Frozen.Shared.densMeas

/-!
# th:main approximation chain, X5s.3 (CONDITIONAL): eq:applimit before the angular cutoff

Source l.5284-5287 and l.9336-9407. CONDITIONAL HELPER (distinct name, never a provider): `hLL` is the frozen
lem_local proposition at every `μ_i`, verbatim as in `X5s.x5s_lifespan_of_lemLocal`.

The conclusion is the last clause of conjunct 4 of the frozen `pr_continuum`, with `(fun z => g j z / a j)` replaced
by `(fun z => u j z / ∫ z, u j z)` (mechanical substitution, wip/X5sPre_concl.txt). The angular cutoff that turns
`u_j` into the `BumpForm` data `g_j` belongs to C4.

A's REVIEW_PRD_E_roughinv S2/S3: `hsol` of `x5c_applimit` is PROVED here for every `T` with `ofReal T < T_max`
(`exists_good`: a smooth solution on `[0,b]`, `b > T`, from X5s.2; its characteristic flow is an `IsRieszCharSol`, its
field is Lipschitz by `X5b.lip_force_of`), and the `Φj`, `hcj` given to `x5c_applimit` are the witnesses of the
conclusion.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5s

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal SchwartzMap
open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

/-- Uniqueness of rough characteristic solutions for `μ_j = u_j / ∫ u_j`, eventually in `j`. -/
theorem eventually_uniq_mu (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    {f₀ g : Phase d → ℝ} (hf₀ : IsProbDensity f₀) (hgf : g =ᵐ[volume] f₀)
    (hgsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    {u : ℕ → Phase d → ℝ}
    (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j))
    (hu0 : ∀ j z, 0 ≤ u j z) (hug : ∀ j z, u j z ≤ g z)
    (ha : Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1))
    (hLip : (d : ℝ) - 2 < s →
      ∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ j in atTop,
        (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
          edist (u j z) (u j z') / edist z z') ≤ Lu) :
    ∀ᶠ j in atTop, ∀ T : ℝ, ∀ Ψ Ψ' : ℝ → Phase d → Phase d,
      IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T Ψ → IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T Ψ' →
      ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Ψ' t := by
  have hmu := X5c.eventually_mu hf₀ hgf hu hu0 hug ha
  by_cases hs2 : s ≤ (d : ℝ) - 2
  · filter_upwards [hmu] with j hj
    intro T Ψ Ψ' h h'
    exact LaneA.rieszCharSol_eqOn_of_le hd hs0 hs2 hj.2.2.1.2.1 h h'
  · have hs2' : (d : ℝ) - 2 < s := not_le.1 hs2
    obtain ⟨Lu, hLu, hev⟩ := hLip hs2'
    filter_upwards [hmu, hev] with j hj hjL
    intro T Ψ Ψ' h h'
    have ha0 : 0 < ∫ z, u j z := by linarith [hj.1]
    have hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (u j z / ∫ z, u j z)) < ⊤ :=
      (X5c.slabSup_div_le hj.1 (hu0 j) (hug j)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgsup)
    have hlip : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
        edist (u j z / ∫ z, u j z) (u j z' / ∫ z, u j z) / edist z z') < ⊤ := by
      rw [X5c.slabLip_div ha0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hjL.trans_lt hLu)
    exact LaneA.rieszCharSol_eqOn_of_gt (g := (fun z => u j z / ∫ z, u j z)) hd hs0 hs hs2' hj.2.2.1.2.1 hj.2.2.1.1
      (Filter.EventuallyEq.refl _ _) hsup hlip h h'

/-- For a smooth compactly supported nonnegative datum whose smooth lifespan exceeds `T`: a rough solution on
`[0,T]` with a Lipschitz field (H1) and a smooth compactly supported density (`hsol` of `x5c_applimit`, S2). -/
theorem exists_good {s : ℝ} (hs0 : 0 ≤ s) (hsd1 : s + 1 < d) {μ : Phase d → ℝ}
    (hμ0 : ∀ z, 0 ≤ μ z) (hμc : HasCompactSupport μ) {T : ℝ}
    (hL : ENNReal.ofReal T < smoothLifespanFwd s 1 μ) :
    ∃ Ψ : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Ψ ∧
      (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
        LipschitzWith L' (rieszField s ((pushDensity μ Ψ t).map Prod.fst))) ∧
      ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
        ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧ pushDensity μ Ψ t = densMeas (F t) := by
  have hsr := X5b.lemRange_of hs0 hsd1
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨f, hf⟩, hb'⟩ := lt_iSup_iff.1 hb
  have hb0 : 0 < (b : ℝ) := NNReal.coe_pos.2 (ENNReal.coe_pos.1 (zero_le.trans_lt hb'))
  have hTb : T ≤ b := by
    by_contra h
    have h1 := ENNReal.ofReal_le_ofReal (not_le.1 h).le
    rw [ENNReal.ofReal_coe_nnreal] at h1
    exact absurd hb' (not_lt.2 h1)
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 b := Icc_subset_Icc_right hTb
  obtain ⟨Φ', hΦ'⟩ := X5b.exists_charFlow hsr hb0 hf
  have hΦ'b := X5b.isRieszCharSol_of_smooth hs0 hsd1 hμ0 hμc hb0 hf hΦ'
  obtain ⟨Rf, hRf⟩ := X5b.sol_nonneg_and_support hsr hμ0 hμc hb0 hf hΦ'
  obtain ⟨L', hL'⟩ := X5b.lip_force_of hs0 hsd1 hb0 hf hΦ' hRf
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) μ 0 b f := hf
  refine ⟨Φ', LaneA.rieszCharSol_mono hΦ'b hTb, ⟨L', fun t ht => hL' t (hsub ht)⟩, f,
    closedBall 0 Rf, isCompact_closedBall _ _, hf'.smooth.mono (prod_mono hsub subset_rfl),
    fun t ht => ⟨fun z hz => ?_, ?_⟩⟩
  · by_contra hne
    exact hz (mem_closedBall_zero_iff.2 ((hRf t (hsub ht)).2 z hne))
  · exact X5b.pushDensity_eq_withDensity_sol hsr hb0 hf hΦ' (hsub ht)

/-- X5s.3, conditional on the lem:local proposition `hLL`. Not a provider. -/
theorem x5_preCutoff_of_lemLocal {q : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
            etvDist (pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε := by
  intro T hT
  have hsd1 : s + 1 < d := by linarith
  obtain ⟨Φ, hΦ, huniq⟩ := TMax.exists_unique_of_lt_rieszTMax hd s hs0 hs q hq f₀ hf₀ T hT
  have hlife := x5s_lifespan_of_lemLocal hd hs0 hs hq hf₀ g u hgu T Φ hΦ hLL
  have hfacts := x5s_facts hd hs0 hs hq hf₀ g u hgu T Φ hΦ
  obtain ⟨-, hgf, -, -, hgsup, hu, -, ha, hLip⟩ := id hgu
  have huq := eventually_uniq_mu hd hs0 hs hf₀.1 hgf hgsup (fun j => ⟨(hu j).1, (hu j).2.1⟩)
    (fun j => (hu j).2.2.2.1) (fun j => (hu j).2.2.2.2) ha (fun h => (hLip h).1)
  have key : ∀ j : ℕ, ∃ Ψ : ℝ → Phase d → Phase d,
      ContinuousOn (Function.uncurry Ψ) (Icc 0 T ×ˢ univ) ∧
      ((∃ Ψ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T Ψ' ∧
        (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
          LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Ψ' t).map Prod.fst))) ∧
        ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
          ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
            pushDensity (fun z => u j z / ∫ z, u j z) Ψ' t = densMeas (F t)) →
        IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T Ψ ∧
        (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
          LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Ψ t).map Prod.fst))) ∧
        ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
          ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
            pushDensity (fun z => u j z / ∫ z, u j z) Ψ t = densMeas (F t)) := by
    intro j
    by_cases h : ∃ Ψ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T Ψ' ∧
        (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
          LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Ψ' t).map Prod.fst))) ∧
        ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
          ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
            pushDensity (fun z => u j z / ∫ z, u j z) Ψ' t = densMeas (F t)
    · obtain ⟨Ψ', hΨ'⟩ := h
      exact ⟨Ψ', hΨ'.1.flow_continuous, fun _ => hΨ'⟩
    · exact ⟨Φ, hΦ.flow_continuous, fun h' => absurd h' h⟩
  choose Φj hcj hgoodimp using key
  have hgood : ∀ᶠ j in atTop, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T (Φj j) ∧
        (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
          LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t).map Prod.fst))) ∧
        ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
          ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
            pushDensity (fun z => u j z / ∫ z, u j z) (Φj j) t = densMeas (F t) := by
    filter_upwards [hlife, hfacts] with j hl hfj
    exact hgoodimp j (exists_good hs0 hsd1 hfj.1.1 hfj.2.2.1 hl)
  obtain ⟨-, -, -, -, -, hpath, htv⟩ := X5c.x5c_applimit hd hs0 hs hq hf₀ g u hgu T Φ hΦ Φj hcj
    (hgood.mono fun j hj => ⟨hj.1, hj.2.1⟩)
  refine ⟨Φ, hΦ, huniq, Φj, hcj, ?_, hpath, htv⟩
  filter_upwards [hgood, huq] with j hj hjq
  exact ⟨hj.1, fun Φ' hΦ' t ht => hjq T Φ' (Φj j) hΦ' hj.1 t ht, hj.2.2⟩

end KineticRiesz.Impl.LaneE.X5s
