module

public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Lane H checked helper: lem:gavg G4b-4 basics (route-independent pieces of C4)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: `idealMajorant_of_local_stab` (G4b interface), C4 and assembly.
* `exists_tendsto_zero_of_forall` (C4 step (i)): `∀ δ > 0, eventually Q L δ` gives one rate `ε L → 0` with eventually
  `Q L (ε L)`. It turns the contradiction argument's per-`δ` statement into the `ε_L` of IdealMajorant (l.7733-7734:
  "uniformly over the allowed parameters at fixed η, A").
* `IsSmoothRieszSol.restrict`, `IsSmoothCharFlow.restrict` (C's condition C4): restriction from `[a,b]` to a
  sub-interval `[a',b'] ∋ 0`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set Filter Topology KineticRiesz

variable {d : ℕ}

/-- From `∀ δ > 0, ∀ᶠ L, Q L δ` to a single rate `ε → 0` with `∀ᶠ L, Q L (ε L)`. -/
theorem exists_tendsto_zero_of_forall {Q : ℕ → ℝ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ L in atTop, Q L δ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ L in atTop, Q L (ε L) := by
  have h' : ∀ m : ℕ, ∃ N : ℕ, ∀ L ≥ N, Q L (1 / ((m : ℝ) + 1)) := fun m =>
    eventually_atTop.1 (h _ (by positivity))
  choose N hN using h'
  set N' : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup N with hN'def
  have hN' : ∀ m, N m ≤ N' m := fun m => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self m))
  set M : ℕ → ℕ := fun L => Nat.findGreatest (fun m => N' m ≤ L) L with hMdef
  refine ⟨fun L => 1 / ((M L : ℝ) + 1), ?_, ?_⟩
  · have hM : Tendsto M atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro m
      exact ⟨max m (N' m), fun L hL => Nat.le_findGreatest (le_of_max_le_left hL) (le_of_max_le_right hL)⟩
    have h1 : Tendsto (fun L => (M L : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hM)
    have h2 := h1.inv_tendsto_atTop
    refine h2.congr fun L => ?_
    simp only [Pi.inv_apply, one_div]
  · filter_upwards [eventually_ge_atTop (N' 0)] with L hL
    have hspec : N' (M L) ≤ L := Nat.findGreatest_spec (P := fun m => N' m ≤ L) (Nat.zero_le L) hL
    exact hN (M L) L ((hN' _).trans hspec)

/-- C4 (C's condition): restriction of lem:local's class to a sub-interval containing `0`. -/
theorem IsSmoothRieszSol.restrict {s κ : ℝ} {f₀ : Phase d → ℝ} {a b a' b' : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) (ha : a ≤ a') (hb : b' ≤ b) :
    IsSmoothRieszSol s κ f₀ a' b' f := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact
    { smooth := hf'.smooth.mono (prod_mono hsub subset_rfl)
      initial := hf'.initial
      decay := fun k L => (hf'.decay k L).imp fun C hC t ht => hC t (hsub ht)
      density_integrable := fun t ht => hf'.density_integrable t (hsub ht)
      force_integrable := fun t ht => hf'.force_integrable t (hsub ht)
      equation := fun t ht z => (hf'.equation t (hsub ht) z).mono hsub }

/-- C4 (C's condition): restriction of a characteristic flow to a sub-interval. -/
theorem IsSmoothCharFlow.restrict {s κ : ℝ} {f : ℝ → Phase d → ℝ} {a b a' b' : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s κ f a b Φ) (ha : a ≤ a') (hb : b' ≤ b) :
    IsSmoothCharFlow s κ f a' b' Φ := by
  have hΦ' : IsSmoothCharFlowExt s κ (fun _ _ => 0) f a b Φ := hΦ
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨hΦ'.1, fun z t ht => (hΦ'.2 z t (hsub ht)).mono hsub⟩

end KineticRiesz.Impl.LaneH.G4b
