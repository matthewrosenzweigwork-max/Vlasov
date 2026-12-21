module

public import KineticRiesz.Impl.LaneD.LocalContBasic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd

/-!
# lem:local L7: clause (5), the continuation criterion

Interface `Workers/F/shared/L7_interface.lean.txt` (sha cc01561f…), accepted by D.

Proof (source l.9812-9820). Suppose the lifespan `T` is finite and the support and the force
through order six stay bounded by `R, B` below it.
- `hDer` bounds the phase derivatives through order six by `M`, uniformly up to `T`.
- `hLoc(R, M)` gives a uniform local time `τ`.
- Restart close to the endpoint, at `b₁ = max (T/2) (T - τ/2)`. The restarted solution agrees with
  the old one on a nondegenerate overlap, by `hU` after a time shift.
- Gluing then gives a solution on `[0, b₁ + τ]` with `b₁ + τ > T`, contradicting the definition of
  the lifespan.
- When `T = 0`, `hLoc` applied to `f₀` already gives a positive time.

The backward criterion is the mirror image.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalCont

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal SchwartzMap
open KineticRiesz

variable {d : ℕ}

theorem le_lifespanFwd {s κ : ℝ} {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 ≤ b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ 0 b f) :
    ENNReal.ofReal b ≤ smoothLifespanFwd s κ f₀ := by
  rw [ENNReal.ofReal_eq_coe_nnreal hb]
  unfold smoothLifespanFwd
  exact le_iSup₂ (f := fun (b' : ℝ≥0) (_ : ∃ f, IsSmoothRieszSol s κ f₀ 0 b' f) =>
    (b' : ℝ≥0∞)) (⟨b, hb⟩ : ℝ≥0) ⟨f, hf⟩

theorem le_lifespanBwd {s κ : ℝ} {f₀ : Phase d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ (-a) 0 f) :
    ENNReal.ofReal a ≤ smoothLifespanBwd s κ f₀ := by
  rw [ENNReal.ofReal_eq_coe_nnreal ha]
  unfold smoothLifespanBwd
  exact le_iSup₂ (f := fun (a' : ℝ≥0) (_ : ∃ f, IsSmoothRieszSol s κ f₀ (-(a' : ℝ)) 0 f) =>
    (a' : ℝ≥0∞)) (⟨a, ha⟩ : ℝ≥0) ⟨f, hf⟩

theorem exists_sol_of_lt_fwd {s κ : ℝ} {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : ENNReal.ofReal b < smoothLifespanFwd s κ f₀) :
    ∃ f, IsSmoothRieszSol s κ f₀ 0 b f := by
  unfold smoothLifespanFwd at hb
  obtain ⟨b', hb'⟩ := lt_iSup_iff.1 hb
  obtain ⟨⟨f, hf⟩, hlt⟩ := lt_iSup_iff.1 hb'
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hlt
  exact ⟨f, sol_mono hf le_rfl hlt.1.le⟩

theorem exists_sol_of_lt_bwd {s κ : ℝ} {f₀ : Phase d → ℝ} {a : ℝ}
    (ha : ENNReal.ofReal a < smoothLifespanBwd s κ f₀) :
    ∃ f, IsSmoothRieszSol s κ f₀ (-a) 0 f := by
  unfold smoothLifespanBwd at ha
  obtain ⟨a', ha'⟩ := lt_iSup_iff.1 ha
  obtain ⟨⟨f, hf⟩, hlt⟩ := lt_iSup_iff.1 ha'
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hlt
  exact ⟨f, sol_mono hf (by linarith [hlt.1]) le_rfl⟩

/-- Support radius and order-six derivative bound of a smooth compactly supported datum. -/
theorem datum_bounds {g : Phase d → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hcs : HasCompactSupport g) :
    ∃ R B : ℝ, tsupport g ⊆ Metric.closedBall 0 R ∧
      ∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hcs.isCompact.isBounded
  have hC : ∀ j : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ C := fun j =>
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv j)
  choose C hC using hC
  refine ⟨R, ∑ j ∈ Finset.range 7, max (C j) 0, hR, fun j hj z => ?_⟩
  calc ‖iteratedFDeriv ℝ j g z‖ ≤ max (C j) 0 := (hC j z).trans (le_max_left _ _)
    _ ≤ ∑ i ∈ Finset.range 7, max (C i) 0 :=
      Finset.single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_range.2 (by omega))

/-- L7: lem:local clause (5), from uniform local existence, uniqueness and derivative transport. -/
theorem lemLocal_cont {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀)
    (hLoc : ∀ κ R B : ℝ, ∃ τ : ℝ, 0 < τ ∧ ∀ g : Phase d → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → tsupport g ⊆ Metric.closedBall 0 R →
      (∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
      ∃ h : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ g (-τ) τ h)
    (hU : ∀ (g : Phase d → ℝ) (κ a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ),
      IsSmoothRieszSol s κ g a b f → IsSmoothRieszSol s κ g a b f' → ∀ t ∈ Icc a b, f t = f' t)
    (hDer : ∀ (κ : ℝ) (g : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      HasCompactSupport g → ∀ R B T : ℝ, ∃ M : ℝ, ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → b - a ≤ T →
      ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ g a b f →
      (∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) →
      ∀ t ∈ Icc a b, ∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ M) :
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
  intro hcs κ
  have hf0s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := by
    rcases hreg with h | ⟨φ, hφ⟩
    · exact h.1
    · rw [← hφ]; exact φ.smooth ⊤
  obtain ⟨R₀, B₀, hR₀, hB₀⟩ := datum_bounds hf0s hcs
  constructor
  · -- forward
    intro hLt ⟨R, B, hRB⟩
    set L := smoothLifespanFwd s κ f₀ with hLdef
    obtain ⟨T, hT0, hLT⟩ : ∃ T : ℝ, 0 ≤ T ∧ L = ENNReal.ofReal T :=
      ⟨L.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hLt.ne).symm⟩
    rcases hT0.eq_or_lt with hT | hT
    · obtain ⟨τ, hτ, hloc⟩ := hLoc κ R₀ B₀
      obtain ⟨h, hh⟩ := hloc f₀ hf0s hR₀ hB₀
      have := le_lifespanFwd hτ.le (sol_mono hh (by linarith) le_rfl)
      rw [← hLdef, hLT, ← hT, ENNReal.ofReal_le_ofReal_iff le_rfl] at this
      linarith
    · obtain ⟨M, hM⟩ := hDer κ f₀ hf0s hcs R B T
      obtain ⟨τ, hτ, hloc⟩ := hLoc κ R M
      obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = max (T / 2) (T - τ / 2) := ⟨_, rfl⟩
      have hb₁0 : 0 < b₁ := hb₁ ▸ lt_max_of_lt_left (by linarith)
      have hb₁T : b₁ < T := hb₁ ▸ max_lt (by linarith) (by linarith)
      have hb₁τ : T - τ / 2 ≤ b₁ := hb₁ ▸ le_max_right _ _
      have hlt : ENNReal.ofReal b₁ < L := by
        rw [hLT]; exact (ENNReal.ofReal_lt_ofReal_iff hT).2 hb₁T
      obtain ⟨f, hf⟩ := exists_sol_of_lt_fwd hlt
      have hbnd := hRB (Real.toNNReal b₁) hlt
      rw [Real.coe_toNNReal _ hb₁0.le] at hbnd
      specialize hbnd f hf
      have hder := hM 0 b₁ le_rfl hb₁0.le (by linarith) f hf hbnd
      have hmem : b₁ ∈ Icc (0 : ℝ) b₁ := ⟨hb₁0.le, le_rfl⟩
      obtain ⟨h, hh⟩ := hloc (f b₁) (sol_slice_contDiff hf hmem) (hbnd b₁ hmem).1
        (hder b₁ hmem)
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min τ b₁ := ⟨_, rfl⟩
      have hm0 : 0 < m := hm ▸ lt_min hτ hb₁0
      have hmτ : m ≤ τ := hm ▸ min_le_left _ _
      have hmb : m ≤ b₁ := hm ▸ min_le_right _ _
      -- agreement on the overlap
      have hfs := sol_change_data (sol_shift (-b₁) hf) (g' := f b₁) (by simp)
      have hfs' := sol_mono hfs (a' := -m) (b' := 0) (by linarith) (by linarith)
      have hh' := sol_mono hh (a' := -m) (b' := 0) (by linarith) hτ.le
      have hagree := hU (f b₁) κ (-m) 0 (by linarith) le_rfl _ _ hfs' hh'
      have hk := sol_mono (sol_shift b₁ hh) (a' := b₁ - m) (b' := τ + b₁) (by linarith) le_rfl
      have hfk : ∀ t ∈ Icc (b₁ - m) b₁, f t = h (t - b₁) := by
        intro t ht
        have := hagree (t - b₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simpa using this
      have hglue := sol_glue (F := fun t => if t ≤ b₁ then f t else h (t - b₁)) hf hk
        (by linarith) hfk (fun t ht => by simp only [ht, ↓reduceIte]) (fun t ht => by simp only [not_le.2 ht, ↓reduceIte])
      have hF0 : (fun t => if t ≤ b₁ then f t else h (t - b₁)) 0 = f₀ := by
        simp only [hb₁0.le, ↓reduceIte]
        unfold IsSmoothRieszSol at hf
        exact hf.initial
      have := le_lifespanFwd (by linarith) (sol_change_data hglue hF0)
      rw [← hLdef, hLT, ENNReal.ofReal_le_ofReal_iff hT0] at this
      linarith
  · -- backward
    intro hLt ⟨R, B, hRB⟩
    set L := smoothLifespanBwd s κ f₀ with hLdef
    obtain ⟨T, hT0, hLT⟩ : ∃ T : ℝ, 0 ≤ T ∧ L = ENNReal.ofReal T :=
      ⟨L.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hLt.ne).symm⟩
    rcases hT0.eq_or_lt with hT | hT
    · obtain ⟨τ, hτ, hloc⟩ := hLoc κ R₀ B₀
      obtain ⟨h, hh⟩ := hloc f₀ hf0s hR₀ hB₀
      have := le_lifespanBwd hτ.le (sol_mono hh le_rfl hτ.le)
      rw [← hLdef, hLT, ← hT, ENNReal.ofReal_le_ofReal_iff le_rfl] at this
      linarith
    · obtain ⟨M, hM⟩ := hDer κ f₀ hf0s hcs R B T
      obtain ⟨τ, hτ, hloc⟩ := hLoc κ R M
      obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max (T / 2) (T - τ / 2) := ⟨_, rfl⟩
      have ha₁0 : 0 < a₁ := ha₁ ▸ lt_max_of_lt_left (by linarith)
      have ha₁T : a₁ < T := ha₁ ▸ max_lt (by linarith) (by linarith)
      have ha₁τ : T - τ / 2 ≤ a₁ := ha₁ ▸ le_max_right _ _
      have hlt : ENNReal.ofReal a₁ < L := by
        rw [hLT]; exact (ENNReal.ofReal_lt_ofReal_iff hT).2 ha₁T
      obtain ⟨f, hf⟩ := exists_sol_of_lt_bwd hlt
      have hbnd := hRB (Real.toNNReal a₁) hlt
      rw [Real.coe_toNNReal _ ha₁0.le] at hbnd
      specialize hbnd f hf
      have hder := hM (-a₁) 0 (by linarith) le_rfl (by linarith) f hf hbnd
      have hmem : -a₁ ∈ Icc (-a₁) (0 : ℝ) := ⟨le_rfl, by linarith⟩
      obtain ⟨h, hh⟩ := hloc (f (-a₁)) (sol_slice_contDiff hf hmem) (hbnd (-a₁) hmem).1
        (hder (-a₁) hmem)
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min τ a₁ / 2 := ⟨_, rfl⟩
      have hm0 : 0 < m := hm ▸ half_pos (lt_min hτ ha₁0)
      have hmτ : m ≤ τ := hm ▸ by linarith [min_le_left τ a₁, min_le_right τ a₁]
      have hma : m < a₁ := hm ▸ by linarith [min_le_left τ a₁, min_le_right τ a₁]
      -- agreement on the overlap
      have hfs := sol_change_data (sol_shift a₁ hf) (g' := f (-a₁)) (by simp)
      have hfs' := sol_mono hfs (a' := 0) (b' := m) (by linarith) (by linarith)
      have hh' := sol_mono hh (a' := 0) (b' := m) (by linarith) hmτ
      have hagree := hU (f (-a₁)) κ 0 m le_rfl hm0.le _ _ hfs' hh'
      have hk := sol_mono (sol_shift (-a₁) hh) (a' := -τ + -a₁) (b' := -a₁ + m) le_rfl
        (by linarith)
      have hkf : ∀ t ∈ Icc (-a₁) (-a₁ + m), h (t - -a₁) = f t := by
        intro t ht
        have := hagree (t - -a₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [← this]
        congr 1
        ring
      have hglue := sol_glue (F := fun t => if t ≤ -a₁ + m then h (t - -a₁) else f t) hk hf
        (by linarith) hkf (fun t ht => by simp only [ht, ↓reduceIte]) (fun t ht => by simp only [not_le.2 ht, ↓reduceIte])
      have hF0 : (fun t => if t ≤ -a₁ + m then h (t - -a₁) else f t) 0 = f₀ := by
        simp only [show ¬ (0 : ℝ) ≤ -a₁ + m by linarith, ↓reduceIte]
        unfold IsSmoothRieszSol at hf
        exact hf.initial
      have e : -τ + -a₁ = -(τ + a₁) := by ring
      rw [e] at hglue
      have := le_lifespanBwd (by linarith) (sol_change_data hglue hF0)
      rw [← hLdef, hLT, ENNReal.ofReal_le_ofReal_iff hT0] at this
      linarith

end KineticRiesz.Impl.LaneD.LocalCont
