module

public import KineticRiesz.Frozen.Shared.ContiguousTo
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Transfer of two-parameter small-probability estimates along contiguous laws. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter MeasureTheory Topology Set
open scoped ENNReal

namespace KineticRiesz.Pro.Fluct

theorem contiguous_transfer {d : ℕ} {Q P : (N : ℕ) → Measure (Config d N)}
    (hc : ContiguousTo Q P) (A : ℕ → (N : ℕ) → Set (Config d N))
    (hm : ∀ j N, MeasurableSet (A j N))
    {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ j, ∀ᶠ N in atTop, P N (A j N) ≤ b j)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop, Q N (A j N) < δ := by
  classical
  by_contra hn
  have hbad (k : ℕ) : ∃ j N, k ≤ j ∧ k ≤ N ∧ P N (A j N) ≤ b j ∧ δ ≤ Q N (A j N) := by
    push Not at hn
    obtain ⟨j, hj, hj'⟩ := (hn.and_eventually (eventually_ge_atTop k)).exists
    obtain ⟨n, hq, hp', hn'⟩ := (hj.and_eventually ((hp j).and (eventually_ge_atTop k))).exists
    exact ⟨j,n,hj',hn',hp',hq⟩
  choose j n h using hbad
  have hrew (i N : ℕ) (he : n i = N) :
      P N (A (j i) N) ≤ b (j i) ∧ δ ≤ Q N (A (j i) N) := by
    subst N
    exact (h i).2.2
  let B (N : ℕ) : Set (Config d N) :=
    if he : ∃ k, n k = N then A (j he.choose) N else ∅
  have hmB (N : ℕ) : MeasurableSet (B N) := by
    unfold B
    split
    · exact hm _ _
    · exact MeasurableSet.empty
  have hpB : Tendsto (fun N => P N (B N)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
    obtain ⟨K,hK⟩ := eventually_atTop.1 (hb.eventually_lt_const ha)
    filter_upwards [eventually_gt_atTop ((Finset.range K).sup n)] with N hN
    simp only [B]
    split
    next he =>
      have hK' : K ≤ he.choose := by
        by_contra! hlt
        exact hN.not_ge (he.choose_spec ▸ Finset.le_sup (f := n) (Finset.mem_range.mpr hlt))
      exact lt_of_le_of_lt (hrew _ _ he.choose_spec).1
        (hK _ (hK'.trans (h he.choose).1))
    · simpa using ha
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((hc B hmB hpB).eventually_lt_const hδ)
  have hk := hK (n K) (h K).2.1
  have he : ∃ k, n k = n K := ⟨K,rfl⟩
  simp only [B, dif_pos he] at hk
  have hh : δ ≤ Q (n K) (A (j he.choose) (n K)) := (hrew _ _ he.choose_spec).2
  exact hk.not_ge hh

#print axioms contiguous_transfer
end KineticRiesz.Pro.Fluct
