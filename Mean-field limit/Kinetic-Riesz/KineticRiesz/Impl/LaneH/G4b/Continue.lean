module

public import KineticRiesz.Impl.LaneH.G4b.Glue
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol

/-! # Lane H checked helper: lem:gavg node G4b-5(c) (continuation to `[-h,h]` and uniqueness)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: the assembly of `idealMajorant_of_local_stab` (field 1,
`IsUniqueSmoothSol s g⁰ (-h) h sol`, l.7724-7725 and l.7764-7766).
A plain implication at one datum `f₀` (κ = 1). Its hypotheses have the exact shapes of lem_local (1) (local solution,
uniqueness on every `[a,b] ∋ 0`) and (5) (continuation criterion, forward and backward) at `f₀`, plus one support radius
`R` and one `C^6` field bound `B` valid for every solution on every `[a,b] ∋ 0` inside `[-h,h]` (supplied by
`contBounds_of_stab`). Then lifespans exceed `h` in both directions, the forward and backward solutions glue
(`glue_of_unique`), and uniqueness gives `IsUniqueSmoothSol`.
* `exists_sol_fwd_of_bounds`, `exists_sol_bwd_of_bounds`, `uniqueSol_of_continuation`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set Filter Topology Metric KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

theorem exists_sol_fwd_of_bounds {s : ℝ} {f₀ : Phase d → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hcontF : smoothLifespanFwd s 1 f₀ < ⊤ →
      ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s 1 f₀ →
        ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
          tsupport (f t) ⊆ Metric.closedBall 0 R ∧
          ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)
    (hbd : ∃ R B : ℝ, ∀ (a b : ℝ) (f : ℝ → Phase d → ℝ), a ≤ 0 → 0 ≤ b → -h ≤ a → b ≤ h →
      IsSmoothRieszSol s 1 f₀ a b f → ∀ t ∈ Icc a b, tsupport (f t) ⊆ closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) :
    ∃ f, IsSmoothRieszSol s 1 f₀ 0 h f := by
  have hhN : ((h.toNNReal : ℝ≥0) : ℝ) = h := Real.coe_toNNReal _ hh
  rcases le_or_gt (smoothLifespanFwd s 1 f₀) ((h.toNNReal : ℝ≥0) : ℝ≥0∞) with hle | hlt
  · exfalso
    refine hcontF (hle.trans_lt ENNReal.coe_lt_top) ?_
    obtain ⟨R, B, hRB⟩ := hbd
    refine ⟨R, B, fun b hb f hf t ht => hRB 0 b f le_rfl b.2 (by linarith) ?_ hf t ht⟩
    have h1 : b < h.toNNReal := ENNReal.coe_lt_coe.1 (hb.trans_le hle)
    have h2 : (b : ℝ) < (h.toNNReal : ℝ) := NNReal.coe_lt_coe.2 h1
    rw [hhN] at h2
    exact h2.le
  · rw [smoothLifespanFwd] at hlt
    obtain ⟨b, hb⟩ := lt_iSup_iff.1 hlt
    obtain ⟨⟨f, hf⟩, hlt'⟩ := lt_iSup_iff.1 hb
    have h1 : (h.toNNReal : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hlt')
    rw [hhN] at h1
    exact ⟨f, IsSmoothRieszSol.restrict hf le_rfl h1.le⟩

theorem exists_sol_bwd_of_bounds {s : ℝ} {f₀ : Phase d → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hcontB : smoothLifespanBwd s 1 f₀ < ⊤ →
      ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s 1 f₀ →
        ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ (-(a : ℝ)) 0 f →
          ∀ t ∈ Icc (-(a : ℝ)) 0,
          tsupport (f t) ⊆ Metric.closedBall 0 R ∧
          ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)
    (hbd : ∃ R B : ℝ, ∀ (a b : ℝ) (f : ℝ → Phase d → ℝ), a ≤ 0 → 0 ≤ b → -h ≤ a → b ≤ h →
      IsSmoothRieszSol s 1 f₀ a b f → ∀ t ∈ Icc a b, tsupport (f t) ⊆ closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) :
    ∃ f, IsSmoothRieszSol s 1 f₀ (-h) 0 f := by
  have hhN : ((h.toNNReal : ℝ≥0) : ℝ) = h := Real.coe_toNNReal _ hh
  rcases le_or_gt (smoothLifespanBwd s 1 f₀) ((h.toNNReal : ℝ≥0) : ℝ≥0∞) with hle | hlt
  · exfalso
    refine hcontB (hle.trans_lt ENNReal.coe_lt_top) ?_
    obtain ⟨R, B, hRB⟩ := hbd
    refine ⟨R, B, fun a ha f hf t ht => hRB (-(a : ℝ)) 0 f (neg_nonpos.2 a.2) le_rfl ?_ hh hf t ht⟩
    have h1 : a < h.toNNReal := ENNReal.coe_lt_coe.1 (ha.trans_le hle)
    have h2 : (a : ℝ) < (h.toNNReal : ℝ) := NNReal.coe_lt_coe.2 h1
    rw [hhN] at h2
    linarith
  · rw [smoothLifespanBwd] at hlt
    obtain ⟨a, ha⟩ := lt_iSup_iff.1 hlt
    obtain ⟨⟨f, hf⟩, hlt'⟩ := lt_iSup_iff.1 ha
    have h1 : (h.toNNReal : ℝ) < (a : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hlt')
    rw [hhN] at h1
    exact ⟨f, IsSmoothRieszSol.restrict hf (by linarith) le_rfl⟩

/-- G4b-5(c): unique smooth solution on `[-h,h]` from the lem_local (1)/(5) shapes and uniform bounds. -/
theorem uniqueSol_of_continuation {s : ℝ} {f₀ : Phase d → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hloc : ∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s 1 f₀ (-τ) τ f)
    (huniq : ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s 1 f₀ a b f →
      IsSmoothRieszSol s 1 f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t)
    (hcontF : smoothLifespanFwd s 1 f₀ < ⊤ →
      ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s 1 f₀ →
        ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
          tsupport (f t) ⊆ Metric.closedBall 0 R ∧
          ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)
    (hcontB : smoothLifespanBwd s 1 f₀ < ⊤ →
      ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s 1 f₀ →
        ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ (-(a : ℝ)) 0 f →
          ∀ t ∈ Icc (-(a : ℝ)) 0,
          tsupport (f t) ⊆ Metric.closedBall 0 R ∧
          ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)
    (hbd : ∃ R B : ℝ, ∀ (a b : ℝ) (f : ℝ → Phase d → ℝ), a ≤ 0 → 0 ≤ b → -h ≤ a → b ≤ h →
      IsSmoothRieszSol s 1 f₀ a b f → ∀ t ∈ Icc a b, tsupport (f t) ⊆ closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) :
    ∃ f, LaneH.IsUniqueSmoothSol s f₀ (-h) h f := by
  obtain ⟨fp, hfp⟩ := exists_sol_fwd_of_bounds hh hcontF hbd
  obtain ⟨fm, hfm⟩ := exists_sol_bwd_of_bounds hh hcontB hbd
  have hg := glue_of_unique hloc huniq (neg_nonpos.2 hh) hh hfm hfp
  exact ⟨glueSol fm fp, hg, fun f' hf' t ht =>
    huniq (-h) h (neg_nonpos.2 hh) hh f' (glueSol fm fp) hf' hg t ht⟩

end KineticRiesz.Impl.LaneH.G4b
