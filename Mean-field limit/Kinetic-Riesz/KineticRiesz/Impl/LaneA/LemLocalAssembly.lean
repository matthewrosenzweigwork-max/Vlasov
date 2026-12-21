module

public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.freeFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd
public import KineticRiesz.Impl.LaneA.LocalUniq
public import KineticRiesz.Impl.LaneA.LocalSupport
public import KineticRiesz.Impl.LaneD.RegularAvg
public import KineticRiesz.Impl.LaneD.LocalKappa
public import KineticRiesz.Impl.LaneD.LocalCont

/-!
# lem:local, node L10 (assembly), author A, reviewer D

`lemLocal_assembly`: the conclusion of the frozen `KineticRiesz.lem_local` (verbatim) from the frozen
premises and two node exports that are not yet theorems:
* `hL5`: the conclusion of F's L5 `lemLocal_exist` (Workers/F/shared/L5_interface.lean.txt fab1439d…),
  verbatim; L5 itself is proved from D's L4 export (L4_L5_interface fa3bc859…);
* `hDer`: L7's `hDer` binder (Workers/F/shared/L7_interface.lean.txt cc01561f…), verbatim; D's L2/L4 export.
Uses the proved nodes L3 (`lemLocal_L3`), L6 (`lemLocal_kappa`), L7 (`lemLocal_cont`), L8 (`lemLocal_uniq`),
L9 (`lemLocal_support`). The final provider `KineticRiesz.Impl.LaneA.lem_local` is
`lemLocal_assembly … (lemLocal_exist … hL4) hDer` once L4, L5 and `hDer` are theorems.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA

open MeasureTheory Set Filter Topology KineticRiesz
open scoped ENNReal NNReal SchwartzMap

/-- L10: assembly of `lem_local` from L5's export and L7's `hDer`. -/
theorem lemLocal_assembly {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀)
    (hL5 :
    (∀ K : ℝ, ∃ τ : ℝ, 0 < τ ∧ ∀ κ : ℝ, |κ| ≤ K → ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f) ∧
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ Cs : ℕ → ℝ, ∀ κ : ℝ, |κ| < κ₀ →
      ∃ f, IsSmoothRieszSol s κ f₀ a b f ∧
        ∀ (j : ℕ), ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ Cs j) ∧
    (∀ κ R B : ℝ, ∃ τ : ℝ, 0 < τ ∧ ∀ g : Phase d → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → tsupport g ⊆ Metric.closedBall 0 R →
      (∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
      ∃ h : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ g (-τ) τ h))
    (hDer : ∀ (κ : ℝ) (g : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      HasCompactSupport g → ∀ R B T : ℝ, ∃ M : ℝ, ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → b - a ≤ T →
      ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ g a b f →
      (∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) →
      ∀ t ∈ Icc a b, ∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ M) :
    -- (1) unique local smooth rapidly decreasing solution, every fixed coupling
    (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f ∧
        ∀ f', IsSmoothRieszSol s κ f₀ (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
      ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
        IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t) ∧
    -- (2) compact support locally uniformly in time
    (HasCompactSupport f₀ → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f → ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R) ∧
    -- (3),(4) any fixed finite interval [a,b] ∋ 0, small coupling
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ f₀ a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ f₀ a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => f₀ (freeFlow (-t) z')) z‖ < ε)) ∧
    -- (5) continuation criterion at a finite endpoint (forward and backward); "divergence" read as
    -- unboundedness on [0, lifespan) (R-A13), not as tending to infinity
    (HasCompactSupport f₀ → ∀ κ : ℝ,
      (smoothLifespanFwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
      (smoothLifespanBwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f →
            ∀ t ∈ Icc (-(a : ℝ)) 0,
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)) := by
  have hU : ∀ g : Phase d → ℝ, ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ),
      IsSmoothRieszSol s κ g a b f → IsSmoothRieszSol s κ g a b f' → ∀ t ∈ Icc a b, f t = f' t :=
    fun g => KineticRiesz.LaneA.LocalUniq.lemLocal_uniq s hs g
      (KineticRiesz.Impl.LaneD.RegularAvg.lemLocal_L3 s hs)
  obtain ⟨hR1, hR2, hLoc⟩ := hL5
  have hEx : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f := by
    intro a b ha hb
    obtain ⟨κ₀, hκ₀, Cs, h⟩ := hR2 a b ha hb
    exact ⟨κ₀, hκ₀, fun κ hκ => (h κ hκ).imp fun f hf => hf.1⟩
  have hB : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ j : ℕ, ∃ C : ℝ,
      ∀ κ : ℝ, |κ| < κ₀ → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f →
        ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ C := by
    intro a b ha hb
    obtain ⟨κ₀, hκ₀, Cs, h⟩ := hR2 a b ha hb
    refine ⟨κ₀, hκ₀, fun j => ⟨Cs j, fun κ hκ f hf t ht x => ?_⟩⟩
    obtain ⟨g, hg, hgb⟩ := h κ hκ
    rw [hU f₀ κ a b ha hb f g hf hg t ht]
    exact hgb j t ht x
  have hK := KineticRiesz.Impl.LaneD.LocalKappa.lemLocal_kappa s hs f₀ hf₀ hreg hEx (hU f₀) hB
  refine ⟨fun κ => ⟨?_, hU f₀ κ⟩,
    KineticRiesz.LaneA.LocalUniq.lemLocal_support s hs f₀,
    fun a b ha hb => ⟨hEx a b ha hb, (hK a b ha hb).1, (hK a b ha hb).2⟩,
    KineticRiesz.Impl.LaneD.LocalCont.lemLocal_cont s hs f₀ hf₀ hreg hLoc hU hDer⟩
  obtain ⟨τ, hτ, h⟩ := hR1 |κ|
  obtain ⟨f, hf⟩ := h κ le_rfl
  exact ⟨τ, hτ, f, hf, fun f' hf' t ht =>
    hU f₀ κ (-τ) τ (by linarith) hτ.le f' f hf' hf t ht⟩

end KineticRiesz.Impl.LaneA
