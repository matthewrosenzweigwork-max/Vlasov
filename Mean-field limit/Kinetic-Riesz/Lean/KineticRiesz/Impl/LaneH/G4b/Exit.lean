module

public import KineticRiesz.Impl.LaneH.G4b.ExitSmall
public import KineticRiesz.Impl.LaneH.G4b.ExitFlow
public import KineticRiesz.Impl.LaneH.G4b.Cutoff
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Lane H CONDITIONAL helper: lem:gavg node G4b-4 sub-node C4 core (no exit; l.7758-7762)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C. CONDITIONAL on `hstab` (RemStability v5
`rem_stability_cutoff`, byte-copied from the G4b interface v2 4a6ea69d): a distinct name, never a provider, no closure
count. Consumer: `idealMajorant_of_local_stab` (G4b-4/5/6).
Route (LANES 38, the simpler route of PRD-42 under v5): the exit test uses supports only; the frame external field is
clamped at the exit window `[T₁,T₂] ∋ 0` (`frameExt2`); clauses 2 and 3 of `hstab` apply on `[aj,bj] = [T₁,T₂]` with
`[a,b] = [-A,A]`, reference `G`, `Φ`; `χ` by smooth Urysohn (`exists_cutoff_ref`, LANES 26, `U = thickening 1 K`).
`noexit_of_stab`: there is `δ₀ > 0` such that for every `δ > 0` and `k`, eventually in `L`, for every centre configuration
on the event of `extField_small_allk`, every window `[T₁,T₂] ∋ 0` inside `[-A,A]` and every total solution with
components (the outputs of `comp_transport`) whose frame components keep their positions in `cthickening δ₀ K` on the
window: each frame component is `δ`-close in `C^k` to `G u` and its support is `δ`-close to `Φ u (tsupport (G 0))`.
Proof by contradiction (C6): a failing sequence along `extraction_of_frequently_atTop`, then clauses 2, 3. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz KineticRiesz.Impl.LaneH.RemStab

variable {d : ℕ}

/-- C4 setup: the cutoff, the margin `δ'` and the radius `R` around a compact reference support `K`. -/
theorem exit_setup {K : Set (Pos d)} (hKc : IsCompact K) :
    ∃ χ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ tsupport χ ⊆ thickening 1 K ∧
      HasCompactSupport χ ∧ ∃ V : Set (Pos d), IsOpen V ∧ K ⊆ V ∧ (∀ x ∈ V, χ x = 1) ∧
      ∃ δ' : ℝ, 0 < δ' ∧ cthickening δ' K ⊆ V ∧ ∃ R : ℝ, 0 ≤ R ∧
        thickening 1 K ⊆ closedBall (0 : Pos d) R ∧ cthickening δ' K ⊆ closedBall (0 : Pos d) R := by
  have hU : IsOpen (thickening 1 K) := isOpen_thickening
  have hKU : K ⊆ thickening 1 K := self_subset_thickening one_pos K
  obtain ⟨χ, hχ, hχU, hχc, V, hV, hKV, hχV⟩ := exists_smooth_cutoff hKc hU hKU
  obtain ⟨δ', hδ', hδ'V⟩ := hKc.exists_cthickening_subset_open hV hKV
  obtain ⟨R₁, hR₁⟩ := hKc.isBounded.subset_closedBall (0 : Pos d)
  have hcthR : ∀ ε, 0 ≤ ε → ε ≤ 1 + δ' →
      cthickening ε K ⊆ closedBall (0 : Pos d) (max R₁ 0 + (1 + δ')) := by
    intro ε hε0 hε x hx
    have h1 : cthickening ε K ⊆ cthickening ε (closedBall (0 : Pos d) (max R₁ 0)) :=
      cthickening_subset_of_subset ε (hR₁.trans (closedBall_subset_closedBall (le_max_left _ _)))
    have h2 := h1 hx
    rw [cthickening_closedBall hε0 (le_max_right _ _)] at h2
    exact closedBall_subset_closedBall (by linarith) h2
  refine ⟨χ, hχ, hχU, hχc, V, hV, hKV, hχV, δ', hδ', hδ'V, max R₁ 0 + (1 + δ'), by positivity,
    (thickening_subset_cthickening 1 K).trans (hcthR 1 zero_le_one (by linarith)),
    hcthR δ' hδ'.le (by linarith)⟩

/-- C4 core, CONDITIONAL on `hstab` (RemStability v5). Not a provider. -/
theorem noexit_of_stab (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → LaneH.IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hstab : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (U : Set (Pos d)) (hU : IsOpen U)
      (hKU : closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ U)
      (χ : Pos d → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχU : tsupport χ ⊆ U)
      (hχc : HasCompactSupport χ)
      (hχ1 : ∃ V : Set (Pos d), IsOpen V ∧
        closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ V ∧ ∀ x ∈ V, χ x = 1)
      (G : ℕ → ℝ → Pos d → Pos d)
      (hGx : ∀ j t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j t) U)
      (hGt : ∀ j, ∀ x ∈ U, Continuous (fun t => G j t x))
      (hGbd : ∀ j k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
      (hG : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ U,
        ‖iteratedFDeriv ℝ k (G j t) x‖ < ε),
      (∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F j t) z - iteratedFDeriv ℝ i (f t) z‖ < ε) ∧
      ∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ (F : ℕ → ℝ → Phase d → ℝ) (Ψ : ℕ → ℝ → Phase d → Phase d),
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        (∀ᶠ j in atTop, IsSmoothCharFlowExt s κ (fun t x => χ x • G j t x) (F j) (aj j) (bj j) (Ψ j)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z ∈ tsupport f₀,
          ‖Ψ j t z - Φ t z‖ < ε)
    {D C₀ R₀ r P : ℝ} (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) (hC₀ : 0 ≤ C₀) (hR₀ : 0 < R₀)
    (hr : 2 * r ≤ R₀) {A : ℝ} (hA : 0 ≤ A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → (∀ j, ‖(ϖ j).1‖ ≤ r) → (∀ j, ‖(ϖ j).2‖ ≤ P) →
      ∀ (T₁ T₂ a b : ℝ) (g₀ : Phase d → ℝ) (f : ℝ → Phase d → ℝ) (comp : Fin L → ℝ → Phase d → ℝ),
      T₁ ≤ 0 → 0 ≤ T₂ → -A ≤ T₁ → T₂ ≤ A → a ≤ T₁ * (L : ℝ) ^ (-1 / s) → T₂ * (L : ℝ) ^ (-1 / s) ≤ b →
      IsSmoothRieszSol s 1 g₀ a b f →
      (∀ t ∈ Icc a b, ∀ z, f t z = (1 / (L : ℝ)) * ∑ i, comp i t z) →
      (∀ i t, IsProbDensity (comp i t)) →
      (∀ i t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp i t)) →
      (∀ i, Continuous (fun q : ℝ × Phase d => comp i q.1 q.2)) →
      (∀ i, ∀ m N : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ i' ≤ m,
        ‖z‖ ^ N * ‖iteratedFDeriv ℝ i' (comp i t) z‖ ≤ C) →
      (∀ i, ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => comp i u z)
        (-(fderiv ℝ (comp i t) z (z.2, rieszFieldSmooth s (f t) z.1))) (Icc a b) t) →
      (∀ i, frameScale ((L : ℝ) ^ (-1 / s)) (ϖ i).1 (ϖ i).2 (comp i) 0 = G 0) →
      (∀ i, ∀ u ∈ Icc T₁ T₂, ∀ z, frameScale ((L : ℝ) ^ (-1 / s)) (ϖ i).1 (ϖ i).2 (comp i) u z ≠ 0 →
        z.1 ∈ cthickening δ₀ (closure {x | ∃ t ∈ Icc (-A) A, ∃ w ∈ tsupport (G 0), (Φ t w).1 = x})) →
      ∀ j, ∀ u ∈ Icc T₁ T₂,
        (∀ z, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (frameScale ((L : ℝ) ^ (-1 / s)) (ϖ j).1 (ϖ j).2 (comp j) u) z -
          iteratedFDeriv ℝ i (G u) z‖ < δ) ∧
        ∀ z, frameScale ((L : ℝ) ^ (-1 / s)) (ϖ j).1 (ϖ j).2 (comp j) u z ≠ 0 →
          ∃ w ∈ tsupport (G 0), ‖z - Φ u w‖ < δ := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  obtain ⟨hGu, hΦ⟩ := hG (-A) A (by linarith) hA
  have hf : IsSmoothRieszSol s 1 (G 0) (-A) A G := hGu.1
  set K : Set (Pos d) := closure {x | ∃ t ∈ Icc (-A) A, ∃ w ∈ tsupport (G 0), (Φ t w).1 = x} with hKdef
  have hKc : IsCompact K := isCompact_refSupport hs' hf hG0.2.1 (by linarith) hA hΦ
  have hU : IsOpen (thickening 1 K) := isOpen_thickening
  have hKU : K ⊆ thickening 1 K := self_subset_thickening one_pos K
  obtain ⟨χ, hχ, hχU, hχc, V, hV, hKV, hχV, δ', hδ', hδ'V, R, hR0, hUR, hWR⟩ := exit_setup hKc
  refine ⟨δ', hδ', fun δ hδ k => ?_⟩
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφm, hφ⟩ := Filter.extraction_of_frequently_atTop hcon
  simp only [not_forall, exists_prop] at hφ
  choose ϖ hEv hc hp T₁ T₂ a b g₀ f comp hT₁ hT₂ hAT₁ hT₂A haT hTb hfs hsum hpd hsm hcc hdec heq h0 hW
    j u hu hbad using hφ
  -- frame data
  have hL1 : ∀ n, 1 ≤ φ n := fun n => Nat.one_le_iff_ne_zero.2 fun h => by
    have := (j n).pos; omega
  set ℓ : ℕ → ℝ := fun n => ((φ n : ℕ) : ℝ) ^ (-1 / s) with hℓdef
  have hℓ : ∀ n, 0 < ℓ n := fun n => Real.rpow_pos_of_pos (by exact_mod_cast hL1 n) _
  have hT : ∀ n, T₁ n ≤ T₂ n := fun n => (hT₁ n).trans (hT₂ n)
  have pkg := fun n => frameExt2_package hs' (hℓ n) (ϖ n (j n)).1 (ϖ n (j n)).2
    (perturbed_of_smooth (hfs n)) (fun t _ => hsm n (j n) t) (hcc n (j n)) (hdec n (j n))
    (heq n (j n)) (hT n) (haT n) (hTb n) (h0 n (j n))
  set Gs : ℕ → ℝ → Pos d → Pos d := fun n =>
    frameExt2 s (ℓ n) (T₁ n) (T₂ n) (ϖ n (j n)).1 (ϖ n (j n)).2 (f n) (comp n (j n)) with hGsdef
  set Fs : ℕ → ℝ → Phase d → ℝ := fun n => frameScale (ℓ n) (ϖ n (j n)).1 (ϖ n (j n)).2 (comp n (j n))
    with hFsdef
  have hGx : ∀ n t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gs n t) (thickening 1 K) := fun n t =>
    ((pkg n).2.1 t).contDiffOn
  have hGt : ∀ n, ∀ x ∈ thickening 1 K, Continuous (fun t => Gs n t x) := fun n x _ => (pkg n).2.2.1 x
  have hGbd : ∀ n (k' : ℕ), ∃ C : ℝ, ∀ t, ∀ x, ‖iteratedFDeriv ℝ k' (Gs n t) x‖ ≤ C := fun n k' =>
    (pkg n).2.2.2 k'
  have hGsmall : ∀ k' : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (-A) A, ∀ x ∈ thickening 1 K,
      ‖iteratedFDeriv ℝ k' (Gs n t) x‖ < ε := by
    intro k' ε hε
    have hev := frameExt2_small_ev (d := d) (by omega) hs hsd hD hDs hC₀ hR₀ hr (P := P) (A := A) hR0 k'
      (ε / 2) (half_pos hε)
    filter_upwards [hφm.tendsto_atTop.eventually hev] with n hn t _ x hx
    refine lt_of_le_of_lt (hn (ϖ n) (hEv n) (hc n) (hp n) (T₁ n) (T₂ n) (a n) (b n) (f n) (comp n) (hT n)
      (hAT₁ n) (hT₂A n) (haT n) (hTb n) (hsum n) (hpd n) (hsm n) (hdec n) (fun i u hu z hz => ?_) (j n) t x
      (hUR hx)) (half_lt_self hε)
    have := hWR (hW n i u hu z hz)
    rwa [mem_closedBall_zero_iff] at this
  -- the frame components are cut-off perturbed solutions
  have hχ1 : ∀ n, ∀ t ∈ Icc (T₁ n) (T₂ n), ∀ z ∈ tsupport (Fs n t), χ z.1 = 1 := by
    intro n t ht z hz
    have hcl : IsClosed {z : Phase d | z.1 ∈ cthickening δ' K} :=
      isClosed_cthickening.preimage continuous_fst
    have hsub : Function.support (Fs n t) ⊆ {z : Phase d | z.1 ∈ cthickening δ' K} :=
      fun z hz => hW n (j n) t ht z hz
    exact hχV _ (hδ'V (closure_minimal hsub hcl hz))
  have hPcut : ∀ n, IsPerturbedRieszSol s 1 (fun t x => χ x • Gs n t x) (G 0) (T₁ n) (T₂ n) (Fs n) :=
    fun n => perturbed_cutoff (pkg n).1 (hχ1 n)
  have hsubI : ∀ n, -A ≤ T₁ n ∧ T₁ n ≤ 0 ∧ 0 ≤ T₂ n ∧ T₂ n ≤ A := fun n =>
    ⟨hAT₁ n, hT₁ n, hT₂ n, hT₂A n⟩
  obtain ⟨hcl2, hcl3⟩ := hstab s hs' 1 (G 0) hG0.2.2 hG0.1 hG0.2.1 (-A) A (by linarith) hA G hf Φ hΦ
    (thickening 1 K) hU hKU χ hχ hχU hχc ⟨V, hV, hKV, hχV⟩ Gs hGx hGt
    (fun n k' => (hGbd n k').imp fun C hC t _ x _ => hC t x) hGsmall
  have hC2 := hcl2 T₁ T₂ hsubI Fs (Eventually.of_forall hPcut) k δ hδ
  -- flows of the frame components
  have hflow := fun n => exists_flow_supp hs' hU hχ hχc hχU (G := Gs n) ⟨hT₁ n, hT₂ n⟩ (hGx n)
    (hGt n) (fun k' => (hGbd n k').imp fun C hC t _ x _ => hC t x) (hPcut n)
  choose Ψ hΨ hΨs using hflow
  have hC3 := hcl3 T₁ T₂ hsubI Fs Ψ (Eventually.of_forall hPcut) (Eventually.of_forall hΨ) δ hδ
  obtain ⟨n, h2, h3⟩ := (hC2.and hC3).exists
  refine hbad n ⟨fun z i hi => h2 (u n) (hu n) z i hi, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hΨs n (u n) (hu n) z hz
  exact ⟨w, hw, h3 (u n) (hu n) w hw⟩

end KineticRiesz.Impl.LaneH.G4b
