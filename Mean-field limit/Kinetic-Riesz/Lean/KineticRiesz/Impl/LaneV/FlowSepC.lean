module

public import KineticRiesz.Impl.LaneV.FlowSepThick

/-!
# [FLOW-CD] node V4: parts (c) of [CHART-PKG], the open patch and `C²` of `fiv5F` on it (lane V)

`U = thickening ((2n)^-4) (fiv5S …)` is open, contains `fiv5S` and the `(2n)^-4`-thickening, and lies (through
`fiv5InE`) in the enlarged set `fiv5SE … K' (R + 1)` (V3b), on which the exact motion is collision-free (V2), so `fiv5F`
is `C²` on `U` (V2 `contDiffAt_fiv5F_of_cf`). `flowCD_patch` also exports the enlarged-set membership for node (d).
Source l.6545-6551. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- **[FLOW-CD] (c) with the enlarged-set export.** -/
theorem flowCD_patch (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 2 ≤ k) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) (R δa : ℝ) :
    ∃ K' : Set (PairParam d), IsCompact K' ∧ (∀ κ ∈ K', IsPairParamDomain 0 κ) ∧ K ⊆ K' ∧
    ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
        IsOpen (Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa)) ∧
        fiv5S hk l σ ρ pr K R δa ⊆ Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa) ∧
        (∀ x ∈ Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa),
          fiv5InE d k hk x ∈ fiv5SE l σ ρ pr K' (R + 1)) ∧
        ContDiffOn ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat)
          (Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa)) := by
  obtain ⟨K', hK', hK'dom, hKK', ε₀, hε₀, p₁, hp₁, hp, hK'm⟩ := exists_Kprime hK hKdom
  obtain ⟨Cst, -, N₀, hM⟩ := chart_motion_E hd hlam hK' hK'dom (R + 1)
  refine ⟨K', hK', hK'dom, hKK', ?_⟩
  filter_upwards [thick_sub_SE hd hk hKdom hKK' hε₀ hp₁ hp hK'm R δa, eventually_ge_atTop (N₀ + 1)]
    with n hthick hn
  intro hkn l _hl σ hσ ρ pr pat
  have hr : (0 : ℝ) < (((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
    have : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
    positivity
  refine ⟨Metric.isOpen_thickening, Metric.self_subset_thickening hr _, hthick l σ hσ ρ pr, ?_⟩
  intro x hx
  have hE := hthick l σ hσ ρ pr x hx
  obtain ⟨xs, hxs, -, -⟩ := hM n (by omega) (by omega) k l σ ρ pr (fiv5InE d k hk x) hE
  exact (contDiffAt_fiv5F_of_cf hlam hkn hk l hσ ρ pr pat hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1
    hxs).contDiffWithinAt

/-- **[FLOW-CD] parts (1)-(4)**: the first four conjuncts of `FlowCDP` (open patch, both inclusions, `C²`). -/
theorem flowCD_c (d : ℕ) :
    2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
    (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa →
    ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
      ∃ U : Set (Fin (2 * d * k) → ℝ),
        IsOpen U ∧ fiv5S hk l σ ρ pr K R δa ⊆ U ∧
        Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa) ⊆ U ∧
        ContDiffOn ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) U := by
  intro hd lam hlam k hk K hK hKdom R δa _hδa
  obtain ⟨K', -, -, -, hev⟩ := flowCD_patch hd hlam hk hK hKdom R δa
  filter_upwards [hev] with n hn
  intro hkn l hl σ hσ ρ pr pat
  obtain ⟨h1, h2, -, h4⟩ := hn hkn l hl σ hσ ρ pr pat
  exact ⟨_, h1, h2, subset_rfl, h4⟩

end KineticRiesz.Impl.LaneV
