module
public import KineticRiesz.Pro.CorEqualSelf
public import KineticRiesz.Impl.LaneA.LemEstCloseEv

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {β : ℝ}

/-- Comparison continuity measured for exactly the common particle counts and
the literal uniformly weighted reference, with no grid-existence constraint. -/
theorem exact_compFlow_close (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ (eΦ : ℕ → ℝ) (N₀ : ℕ), Tendsto eΦ atTop (𝓝 0) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Φ t z - Ψ i 0 t z‖ ≤ eΦ N := by
  obtain ⟨Ac, hA0, hclose⟩ := LemEstCloseRef.compFlow_close_ref hd hs0 hsd hbump hTst hT hΦ
  obtain ⟨e, he, he0, hev⟩ := cutoff_self_equal hq0 hs0 hβ hrate hζ
  set κ : ℝ := Tst * Real.exp (Ac * Tst) with hκ
  have hκt : Tendsto (fun N => e N * κ) atTop (𝓝 0) := by simpa using he.mul_const κ
  have hsmall : ∀ᶠ N in atTop, e N * κ < 1 := hκt.eventually (gt_mem_nhds one_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hev.and hsmall).and (eventually_gt_atTop (0:ℕ)))
  refine ⟨fun N => e N * κ, N₀, hκt, fun N hN Ψ hΨ i t ht z => ?_⟩
  obtain ⟨⟨hS, hs⟩, hNpos⟩ := hN₀ N hN
  have hs' : e N * Tst * Real.exp (Ac * Tst) < 1 := by rw [mul_assoc]; exact hs
  have h1 := hclose N ζ (count β q N) (side β N q) Ψ hζ hΨ (sum_gridWeight hNpos) (e N) (he0 N) hS hs' i t ht z
  have h2 : e N * t * Real.exp (Ac * t) ≤ e N * κ := by
    rw [hκ, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (he0 N))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hA0)) (Real.exp_pos _).le
      (mul_nonneg (he0 N) hT)
  exact h1.trans h2

/-- **LE-9b (1c), conjuncts (K), (R), (M) of TC-2.** For `N ≥ N₀` and every comparison flow, the positivity
set of `μ_{i,t}` has positions in the compact set `K` of the cutoff (where `ζ = 1` and all plane radii are
`≥ δ`) and lies in the ball of radius `R_b`, and `μ_{i,t} ≤ M`. Constants (PRD-67 P-2): `K`, `δ` from `ζ`; `R_b`
from B2's support radius and the margin `r` of the reference trajectories inside `interior K`; `M = sup |f₀|`;
`N₀` from `compFlow_close_ev`. No per-`Ψ` constant. -/
theorem exact_compFlow_KRM (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ (K : Set (Pos d)) (δ Rb M : ℝ) (N₀ : ℕ), IsCompact K ∧ 0 < δ ∧
      (∀ x ∈ K, ζ x = 1 ∧ ∀ l, δ ≤ planeRadius q hq l x) ∧
      ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
        (∀ y : Phase d, compDens f₀ Ψ i t y ≠ 0 → y.1 ∈ K ∧ ‖y‖ ≤ Rb) ∧
        (∀ y : Phase d, compDens f₀ Ψ i t y ≤ M) := by
  have hζ' := hζ
  obtain ⟨-, -, -, ⟨δ, hδ, hζ0⟩, Φ, hΦ, K, hK, hin, hK1⟩ := hζ'
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hf0c : Continuous f₀ := (LaneA.bumpWith_contDiff hbump (n := 0)).continuous
  obtain ⟨Mf, hMf⟩ := hcs.exists_bound_of_continuous hf0c
  obtain ⟨ft, -, -, -, Rf, -, -, -, -, -, hftR, -, hY, -⟩ :=
    LemEstCloseRef.ref_data hd hs0 hsd hbump hTst hΦ
  -- the reference trajectories from the support of `f₀` form a compact set inside `interior K`
  set C : Set (Pos d) :=
    (fun p : ℝ × Phase d => (Function.uncurry Φ p).1) '' (Icc 0 Tst ×ˢ tsupport f₀) with hC
  have hCc : IsCompact C := (isCompact_Icc.prod hcs).image_of_continuousOn
    (continuous_fst.comp_continuousOn
      (hΦ.flow_continuous.mono (prod_mono subset_rfl (subset_univ _))))
  have hCK : C ⊆ interior K := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact hin t ht z hz
  obtain ⟨r, hr, hrK⟩ := hCc.exists_cthickening_subset_open isOpen_interior hCK
  obtain ⟨eΦ, N₁, he, hclose⟩ := exact_compFlow_close hd hs0 hsd hbump hTst hT hΦ hζ hq0 hβ hrate
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hr))
  refine ⟨K, δ, Rf + r, Mf, max N₁ N₂, hK, hδ, fun x hx => ⟨hK1 x hx, fun l => ?_⟩, ?_⟩
  · by_contra hlt
    push Not at hlt
    have := hζ0 x ⟨l, hlt⟩
    rw [hK1 x hx] at this
    exact one_ne_zero this
  intro N hN Ψ hΨ i t ht
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN2 : N₂ ≤ N := le_of_max_le_right hN
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  refine ⟨fun y hy => ?_, fun y => (Real.le_norm_self _).trans (hMf _)⟩
  have hyw : Ψ i 0 t (Ψ i t 0 y) = y := by
    have := congrFun (hΨ.flow_comp i t ht 0 h0 t ht) y
    rw [hΨ.flow_id i t ht] at this
    exact this
  have hfw : f₀ (Ψ i t 0 y) ≠ 0 := hy
  have hgap := hclose N hN1 Ψ hΨ i t ht (Ψ i t 0 y)
  rw [hyw] at hgap
  have hlt : ‖Φ t (Ψ i t 0 y) - y‖ < r := hgap.trans_lt (hN₂ N hN2)
  have hCm : (Φ t (Ψ i t 0 y)).1 ∈ C := ⟨(t, Ψ i t 0 y), ⟨ht, subset_tsupport _ hfw⟩, rfl⟩
  have hd1 : dist y.1 (Φ t (Ψ i t 0 y)).1 ≤ r := by
    rw [dist_eq_norm, ← Prod.fst_sub]
    refine (norm_fst_le _).trans ?_
    rw [norm_sub_rev]
    exact hlt.le
  refine ⟨interior_subset (hrK (Metric.mem_cthickening_of_dist_le _ _ r C hCm hd1)), ?_⟩
  have hR := hftR t ht (Φ t (Ψ i t 0 y)) (by rw [hY t ht]; exact hfw)
  have h3 := norm_add_le (Φ t (Ψ i t 0 y)) (y - Φ t (Ψ i t 0 y))
  rw [add_sub_cancel, norm_sub_rev] at h3
  linarith

end KineticRiesz.Pro.EqualGrid
