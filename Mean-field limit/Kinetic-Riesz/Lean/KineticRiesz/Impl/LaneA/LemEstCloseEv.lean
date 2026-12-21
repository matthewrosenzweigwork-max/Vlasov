module

public import KineticRiesz.Impl.LaneA.LemEstCloseRef
public import KineticRiesz.Impl.LaneA.LemEstSelf
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneF.DyadicMeans

/-!
# lem:est LE-9b, part 1c (author A): the characteristic gap tends to zero, uniformly in the comparison flow

With the grid data of `lem_est` (`hgrid`, `hgrid0`) and a cutoff `ζ ∈ IsCompCutoff`, the cutoff self-force
`ζ S_i` is uniformly `≤ e' N → 0` (LE-6 `lemEst_self` at order `k = 0` on `tsupport ζ`, where every plane radius
is `≥ δ`; PRD-67 P-3), and the grid weights sum to one eventually. With `LemEstCloseRef.compFlow_close_ref`
this gives the (Φ) conjunct of TC-2 (l.4034-4038): `‖Φ_t z - Ψ_{i,0,t} z‖ ≤ e_Φ N → 0` for `N ≥ N₀` and every
comparison flow `Ψ`, with `e_Φ` and `N₀` chosen before `N` and `Ψ`.

Constants (PRD-67 P-2): `e_Φ N = e' N · T_* e^{A T_*}`, with `A` from `compFlow_close_ref` (reference data only)
and `e' N = |sup |ζ|| · |e N|` (`e` from `lemEst_self`); `N₀` depends on these only. No per-`Ψ` constant.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstCloseEv

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- Grid weights sum to one, eventually in `N`. -/
theorem gridWeight_sum_ev {q : ℕ} {β η lam : ℝ} {nG : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    (h : 0 < q → ∃ m, IsGridFamily q β η lam nG m side) (h0 : q = 0 → ∀ N, nG N = N) :
    ∀ᶠ N in atTop, ∑ j, gridWeight N (side N) j = 1 := by
  have key : ∀ᶠ N in atTop, (∑ i, ∏ ℓ, side N i ℓ) = N := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      exact Eventually.of_forall fun N => by simp [h0 rfl N]
    · obtain ⟨m, -, C, hC⟩ := h hq
      filter_upwards [hC] with N hN using hN.2.1
  filter_upwards [key, eventually_ge_atTop 1] with N hN hN1
  simp only [gridWeight_eq]
  rw [← Finset.sum_div]
  have : (∑ i, ∏ ℓ, (side N i ℓ : ℝ)) = (N : ℝ) := by exact_mod_cast hN
  rw [this, div_self (by exact_mod_cast (by omega : N ≠ 0))]

/-- The cutoff self-force is uniformly small along the grid family (LE-6 at `k = 0` on `tsupport ζ`). -/
theorem cutoffSelf_small {s : ℝ} (hs0 : 0 ≤ s) {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {Tst : ℝ} {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ N, 0 ≤ e N) ∧ ∀ᶠ N in atTop, ∀ i : Fin (nG N), ∀ x,
      ‖ζ x • selfForce s q hq N (side N i) x‖ ≤ e N := by
  obtain ⟨hcd, -, hcs, ⟨δ, hδ, hζ0⟩, -⟩ := hζ
  have hK : IsCompact (tsupport ζ) := hcs
  have hrad : ∀ x ∈ tsupport ζ, ∀ l, δ ≤ planeRadius q hq l x := by
    intro x hx l
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : Pos d | planeRadius q hq l y < δ} :=
      isOpen_lt (continuous_planeRadius q hq l) continuous_const
    have hev : ζ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact hζ0 y ⟨l, hy⟩
    exact (notMem_tsupport_iff_eventuallyEq.2 hev) hx
  obtain ⟨e, he, hev⟩ := LemEstSelf.lemEst_self q s hs0 hq p eo β η lam A A' A'' R θ nG side hgrid
    (tsupport ζ) hK δ hδ 0
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcd.continuous
  refine ⟨fun N => |M| * |e N|, ?_, fun N => by positivity, ?_⟩
  · simpa using he.abs.const_mul |M|
  filter_upwards [hev] with N hN i x
  by_cases hx : x ∈ tsupport ζ
  · have h1 := hN i x hx (hrad x hx)
    rw [norm_iteratedFDeriv_zero] at h1
    rw [norm_smul]
    exact mul_le_mul ((hM x).trans (le_abs_self _)) (h1.trans (le_abs_self _)) (norm_nonneg _)
      (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, norm_zero]
    positivity

/-- **LE-9b (1c), conjunct (Φ) of TC-2.** The characteristic gap to the Vlasov flow is `≤ e_Φ N → 0`
for `N ≥ N₀` and every comparison flow, with `e_Φ`, `N₀` chosen before `N` and `Ψ`. -/
theorem compFlow_close_ev (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ (eΦ : ℕ → ℝ) (N₀ : ℕ), Tendsto eΦ atTop (𝓝 0) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Φ t z - Ψ i 0 t z‖ ≤ eΦ N := by
  obtain ⟨Ac, hA0, hclose⟩ := LemEstCloseRef.compFlow_close_ref hd hs0 hsd hbump hTst hT hΦ
  obtain ⟨e, he, he0, hev⟩ := cutoffSelf_small hs0 hζ p eo β η lam A A' A'' R θ nG side hgrid
  set κ : ℝ := Tst * Real.exp (Ac * Tst) with hκ
  have hκt : Tendsto (fun N => e N * κ) atTop (𝓝 0) := by simpa using he.mul_const κ
  have hsmall : ∀ᶠ N in atTop, e N * κ < 1 := hκt.eventually (gt_mem_nhds one_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hev.and hsmall).and (gridWeight_sum_ev (fun hq => (hgrid hq).2) hgrid0))
  refine ⟨fun N => e N * κ, N₀, hκt, fun N hN Ψ hΨ i t ht z => ?_⟩
  obtain ⟨⟨hS, hs⟩, hsum⟩ := hN₀ N hN
  have hs' : e N * Tst * Real.exp (Ac * Tst) < 1 := by rw [mul_assoc]; exact hs
  have h1 := hclose (nG N) ζ N (side N) Ψ hζ hΨ hsum (e N) (he0 N) hS hs' i t ht z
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
theorem compFlow_KRM_ev (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ (K : Set (Pos d)) (δ Rb M : ℝ) (N₀ : ℕ), IsCompact K ∧ 0 < δ ∧
      (∀ x ∈ K, ζ x = 1 ∧ ∀ l, δ ≤ planeRadius q hq l x) ∧
      ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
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
  obtain ⟨eΦ, N₁, he, hclose⟩ := compFlow_close_ev hd hs0 hsd hbump hTst hT hΦ hζ p eo β η lam
    A A' A'' R θ nG side hgrid hgrid0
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

end KineticRiesz.Impl.LaneA.LemEstCloseEv
