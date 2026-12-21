module

public import KineticRiesz.Impl.LaneE.N6Top
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.freeFlow
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.LaneF.BumpWith
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# B2 (N7), CONDITIONAL assembly: `rieszCharSol_bump_smooth` from the lem:local proposition

CONDITIONAL HELPER (distinct name, never a provider). The hypothesis `hLL` is the frozen proposition
of `KineticRiesz.lem_local` (Frozen/LaneA/LemLocal.lean) for this `(s, f₀)`, copied verbatim
(`∀ hs hf₀ hreg, clauses (1)-(5)`). Once `lem_local` is sealed, the provider is
`rieszCharSol_bump_smooth … := rieszCharSol_bump_smooth_of_lemLocal … (fun hs hf₀ hreg =>
KineticRiesz.lem_local s hs f₀ hf₀ hreg)`, with the B2 statement 9841edfd byte for byte.

Binding checks (A's PRD-37 review):
1. κ = +1 throughout (the smooth class `IsSmoothRieszSol s 1`; X5b identifies its field with
   `IsRieszCharSol`'s field).
2. `hs`, `IsProbDensity f₀` and `hreg` (left disjunct) are PROVED from `BumpWith`, never assumed.
3. `Tst < 0`: `Icc 0 Tst = ∅`, handled directly.

Logic (`Tst ≥ 0`, `L = smoothLifespanFwd s 1 f₀`):
* `ofReal Tst < L`: a smooth solution `f` on `[0,b]` with `Tst < b`; its characteristic flow `Φ'` is an
  `IsRieszCharSol` (X5b), which equals `Φ` on `[0,Tst]` (A's bump uniqueness). The five conjuncts
  follow from X5b's push-forward identity, H's `charFlow_eq_flow`, D's `contDiff_slice`, the decay
  field of the smooth class and `sol_nonneg_and_support`.
* `L ≤ ofReal Tst`: then `L < ⊤`, and `N6Top.n6_top` (orders `≤ 6`, uniform support) together with the
  bound for `f₀` itself at `b = 0` (`N6TopField`) contradicts clause (5) forward with κ = 1.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.B2

open Set MeasureTheory Metric KineticRiesz.LaneF
open scoped NNReal ENNReal SchwartzMap

/-- **B2, conditional** on the lem:local proposition `hLL` (verbatim). Not a provider. -/
theorem rieszCharSol_bump_smooth_of_lemLocal {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (c : ℝ)
    (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀) (Tst : ℝ)
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ Tst Φ)
    (hLL : ∀ (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀),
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
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B))) :
    ∃ (f : ℝ → Phase d → ℝ) (B R : ℝ), ∀ t ∈ Icc (0 : ℝ) Tst,
      pushDensity f₀ Φ t = volume.withDensity (ENNReal.ofReal ∘ f t) ∧
      (∀ z, f t (Φ t z) = f₀ z) ∧ ContDiff ℝ 3 (f t) ∧
      (∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k (f t) z‖ ≤ B) ∧ ∀ z, f t z ≠ 0 → ‖z‖ ≤ R := by
  have hsd1 : s + 1 < d := by linarith
  have hs := X5b.lemRange_of hs0 hsd1
  have hf0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := LaneA.bumpWith_contDiff hbump
  have hint : Integrable f₀ := LaneA.bumpWith_integrable hbump
  have hprob : IsProbDensity f₀ := ⟨hf0, hint, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hint.aestronglyMeasurable,
      hbump.2.2.2.2.2.2, ENNReal.toReal_one]⟩
  have h5 := ((hLL hs hprob (Or.inl ⟨hsm, hcs⟩)).2.2.2 hcs 1).1
  rcases lt_or_ge Tst 0 with hneg | hTst0
  · -- binding check 3: the time interval is empty
    exact ⟨fun _ => f₀, 0, 0, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hneg)⟩
  by_cases hL : ENNReal.ofReal Tst < smoothLifespanFwd s 1 f₀
  · -- a smooth solution beyond `Tst`
    obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
    obtain ⟨⟨f, hf⟩, hb'⟩ := lt_iSup_iff.1 hb
    have hTb : Tst < (b : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal] at hb'
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hTst0).1 hb'
    have hb0 : 0 < (b : ℝ) := lt_of_le_of_lt hTst0 hTb
    obtain ⟨Φ', hΦ'⟩ := X5b.exists_charFlow hs hb0 hf
    have hΦ'b := X5b.isRieszCharSol_of_smooth hs0 hsd1 hf0 hcs hb0 hf hΦ'
    have heq := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hsd hbump hΦ
      (LaneA.rieszCharSol_mono hΦ'b hTb.le)
    obtain ⟨R, hR⟩ := X5b.sol_nonneg_and_support hs hf0 hcs hb0 hf hΦ'
    obtain ⟨Y, -, -, -, -, hconst, hΦY⟩ := LaneH.charFlow_eq_flow hs hb0 le_rfl hb0.le hf hΦ'
    have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
    obtain ⟨B, hB⟩ := hf'.decay 3 0
    refine ⟨f, B, R, fun t ht => ?_⟩
    have htb : t ∈ Icc (0 : ℝ) b := ⟨ht.1, ht.2.trans hTb.le⟩
    refine ⟨?_, fun z => ?_, ?_, fun k hk z => ?_, (hR t htb).2⟩
    · rw [show pushDensity f₀ Φ t = pushDensity f₀ Φ' t by simp only [pushDensity, heq t ht]]
      exact X5b.pushDensity_eq_withDensity_sol hs hb0 hf hΦ' htb
    · rw [heq t ht, hΦY t htb]
      exact hconst t htb z
    · exact_mod_cast contDiff_infty.1 (LaneD.SpatialDecay.contDiff_slice htb hf'.smooth) 3
    · have := hB t htb z k hk
      simpa using this
  · -- the smooth lifespan ends by `Tst`: clause (5) forward is contradicted
    have hL' := not_lt.1 hL
    exfalso
    apply h5 (lt_of_le_of_lt hL' ENNReal.ofReal_lt_top)
    obtain ⟨R, B, hRB⟩ := N6Top.n6_top hd hs0 hsd hbump hΦ
    obtain ⟨R0, hR0⟩ := LaneA.bumpWith_support hbump
    obtain ⟨C0, -, hC0⟩ := N6Top.exists_bound_upto hsm hcs 6
    refine ⟨max R R0, max B (N6Top.fieldC d s R0 * C0), fun b hbL f hf t ht => ?_⟩
    have hbT : (b : ℝ) ≤ Tst := by
      have h1 := lt_of_lt_of_le hbL hL'
      rw [← ENNReal.ofReal_coe_nnreal] at h1
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.2).1 h1).le
    rcases (b.2 : (0 : ℝ) ≤ b).lt_or_eq with hb0 | hb0
    · obtain ⟨h1, h2⟩ := hRB b hb0 hbT f hf t ht
      exact ⟨h1.trans (closedBall_subset_closedBall (le_max_left _ _)),
        fun j hj x => (h2 j hj x).trans (le_max_left _ _)⟩
    · -- `b = 0`: `f 0 = f₀`
      have ht0 : t = 0 := le_antisymm (ht.2.trans hb0.symm.le) ht.1
      have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
      rw [ht0, hf'.initial]
      refine ⟨(closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hR0 z hz))
        isClosed_closedBall).trans (closedBall_subset_closedBall (le_max_right _ _)),
        fun j hj x => ?_⟩
      exact (N6Top.norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hsd1 j hsm hcs hR0 (hC0 j hj) x).trans
        (le_max_right _ _)

end KineticRiesz.Impl.LaneE.B2
