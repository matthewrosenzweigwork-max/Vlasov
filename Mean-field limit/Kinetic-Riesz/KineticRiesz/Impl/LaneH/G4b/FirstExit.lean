module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C4d (first exit, two-sided; l.7758-7762)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: C4 window lemma (`ExitWindow.lean`).
`first_exit` (C's condition C1, first exit attained, over ALL components (C2)): finitely many continuous position maps
`pos i u w` (`w` in a compact set `C i`) start inside `thickening δ₀ K` at `u = 0`. If on every window `[S₁,S₂] ∋ 0`
inside `[T₁,T₂]` "positions in `cthickening δ₀ K`" forces "positions in `thickening δ₀ K`", then the positions stay in
`thickening δ₀ K` on all of `[T₁,T₂]`. Proof: the exit set is compact, `|u|` attains its minimum `τ > 0` there; on the
window `[max T₁ (-τ), min T₂ τ]` the positions are in `cthickening` (open part by minimality, endpoints by continuity),
so the hypothesis puts the minimiser inside `thickening`: contradiction. Purely topological. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set Filter Topology Metric

theorem first_exit {E X : Type*} [PseudoMetricSpace E] [TopologicalSpace X] {L : ℕ} {K : Set E} {δ₀ : ℝ}
    (pos : Fin L → ℝ → X → E) (hpos : ∀ i, Continuous (fun q : ℝ × X => pos i q.1 q.2))
    (C : Fin L → Set X) (hC : ∀ i, IsCompact (C i)) {T₁ T₂ : ℝ} (hT₁ : T₁ ≤ 0) (hT₂ : 0 ≤ T₂)
    (h0 : ∀ i, ∀ w ∈ C i, pos i 0 w ∈ thickening δ₀ K)
    (hcore : ∀ S₁ S₂ : ℝ, T₁ ≤ S₁ → S₁ ≤ 0 → 0 ≤ S₂ → S₂ ≤ T₂ →
      (∀ i, ∀ u ∈ Icc S₁ S₂, ∀ w ∈ C i, pos i u w ∈ cthickening δ₀ K) →
      ∀ i, ∀ u ∈ Icc S₁ S₂, ∀ w ∈ C i, pos i u w ∈ thickening δ₀ K) :
    ∀ i, ∀ u ∈ Icc T₁ T₂, ∀ w ∈ C i, pos i u w ∈ thickening δ₀ K := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, u₁, hu₁, w₁, hw₁, hbad₁⟩ := hcon
  -- the exit set
  set B : Set (ℝ × (Fin L × X)) := (Icc T₁ T₂ ×ˢ ⋃ i, ({i} ×ˢ C i)) ∩
    {q | pos q.2.1 q.1 q.2.2 ∈ (thickening δ₀ K)ᶜ} with hBdef
  have hg : Continuous (fun q : ℝ × (Fin L × X) => pos q.2.1 q.1 q.2.2) := by
    have h1 : Continuous (fun p : Fin L × (ℝ × X) => pos p.1 p.2.1 p.2.2) :=
      continuous_prod_of_discrete_left.2 fun i => hpos i
    exact h1.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  have hBc : IsCompact B := by
    refine IsCompact.inter_right (isCompact_Icc.prod ?_) (isOpen_thickening.isClosed_compl.preimage hg)
    exact isCompact_iUnion fun i => isCompact_singleton.prod (hC i)
  have hBne : B.Nonempty := ⟨(u₁, i₁, w₁), ⟨hu₁, mem_iUnion.2 ⟨i₁, rfl, hw₁⟩⟩, hbad₁⟩
  obtain ⟨q₀, hq₀B, hq₀min⟩ := hBc.exists_isMinOn hBne (continuous_abs.comp continuous_fst).continuousOn
  obtain ⟨⟨hq₀I, hq₀C⟩, hq₀bad⟩ := hq₀B
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hq₀C
  have hq₀i : q₀.2.1 = i₀ := hi₀.1
  have hq₀w : q₀.2.2 ∈ C i₀ := hi₀.2
  set τ := |q₀.1| with hτdef
  -- membership in `B` bounds `|u|` from below
  have hmin : ∀ i, ∀ u ∈ Icc T₁ T₂, ∀ w ∈ C i, |u| < τ → pos i u w ∈ thickening δ₀ K := by
    intro i u hu w hw hlt
    by_contra hnot
    have hmem : ((u, i, w) : ℝ × (Fin L × X)) ∈ B := ⟨⟨hu, mem_iUnion.2 ⟨i, rfl, hw⟩⟩, hnot⟩
    have := hq₀min hmem
    simp only [Function.comp, mem_ofPred_eq] at this
    exact absurd this (not_le.2 hlt)
  have hq₀bad' : pos i₀ q₀.1 q₀.2.2 ∉ thickening δ₀ K := by
    have := hq₀bad
    simp only [mem_ofPred_eq, mem_compl_iff] at this
    rwa [hq₀i] at this
  have hτpos : 0 < τ := by
    rcases (abs_nonneg q₀.1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0' : q₀.1 = 0 := abs_eq_zero.1 h.symm
      rw [h0'] at hq₀bad'
      exact hq₀bad' (h0 i₀ _ hq₀w)
  set S₁ := max T₁ (-τ) with hS₁
  set S₂ := min T₂ τ with hS₂
  have hS₁0 : S₁ ≤ 0 := max_le hT₁ (by linarith)
  have hS₂0 : 0 ≤ S₂ := le_min hT₂ hτpos.le
  have hq₀win : q₀.1 ∈ Icc S₁ S₂ :=
    ⟨max_le hq₀I.1 (neg_abs_le q₀.1), le_min hq₀I.2 (le_abs_self q₀.1)⟩
  have hne : S₁ ≠ S₂ := by
    intro h
    have h1 : S₁ = 0 := le_antisymm hS₁0 (h ▸ hS₂0)
    have h2 : q₀.1 = 0 := le_antisymm (h1 ▸ h ▸ hq₀win.2) (h1 ▸ hq₀win.1)
    rw [hτdef, h2, abs_zero] at hτpos
    exact lt_irrefl _ hτpos
  have hwin : ∀ i, ∀ u ∈ Icc S₁ S₂, ∀ w ∈ C i, pos i u w ∈ cthickening δ₀ K := by
    intro i u hu w hw
    have hZ : IsClosed {u' : ℝ | pos i u' w ∈ cthickening δ₀ K} :=
      isClosed_cthickening.preimage ((hpos i).comp (continuous_id.prodMk continuous_const))
    have hsub : Ioo S₁ S₂ ⊆ {u' : ℝ | pos i u' w ∈ cthickening δ₀ K} := by
      intro u' hu'
      have hT : u' ∈ Icc T₁ T₂ :=
        ⟨(le_max_left _ _).trans hu'.1.le, hu'.2.le.trans (min_le_left _ _)⟩
      have habs : |u'| < τ :=
        abs_lt.2 ⟨lt_of_le_of_lt (le_max_right _ _) hu'.1, lt_of_lt_of_le hu'.2 (min_le_right _ _)⟩
      exact thickening_subset_cthickening _ _ (hmin i u' hT w hw habs)
    have h := closure_minimal hsub hZ
    rw [closure_Ioo hne] at h
    exact h hu
  exact hq₀bad' (hcore S₁ S₂ (le_max_left _ _) hS₁0 hS₂0 (min_le_left _ _) hwin i₀ q₀.1 hq₀win
    q₀.2.2 hq₀w)

end KineticRiesz.Impl.LaneH.G4b
