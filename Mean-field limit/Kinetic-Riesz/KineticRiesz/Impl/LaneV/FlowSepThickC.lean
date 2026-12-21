module

public import KineticRiesz.Impl.LaneV.FlowSepThick
public import KineticRiesz.Impl.LaneV.FlowSepChartC

/-!
# [FLOW-CD] v2 node THICK-c: the `N^-4`-thickening of `fiv5S` lies in `fiv5SEc` (lane V, PRD-82)

`thick_sub_SEc` has the hypotheses of the staged `thick_sub_SE` and concludes membership in `fiv5SEc`:
`fiv5SE` membership comes from `thick_sub_SE`; `‖c‖ = 1` and `c ⊥ e_σ` are carried from `fiv5SIn` (`pr` is not a
coordinate); and the cap moves by `‖n' − n‖ ≤ 2δ/p₁ ≤ 1/4`, so `‖n' − e_σ‖ ≤ 1/2 + 1/4`. FLOWCD_D_SPLIT_v2 `ThickSEcP`.
Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- **[THICK-c]** The thickening lies in the enlarged set with the cap clause (eventually in `n`). -/
theorem thick_sub_SEc (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k) {K K' : Set (PairParam d)}
    (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) (hKK' : K ⊆ K') {ε₀ p₁ : ℝ} (hε₀ : 0 < ε₀) (hp₁ : 0 < p₁)
    (hp : ∀ κ ∈ K, p₁ ≤ κ.1)
    (hK' : ∀ κ ∈ K, ∀ κ' : PairParam d, ‖κ' - κ‖ ≤ ε₀ → ‖κ'.2.2.1‖ = 1 → ‖κ'.2.2.2.1‖ = 1 →
      inner ℝ κ'.2.2.1 κ'.2.2.2.1 = 0 → κ' ∈ K') (R δa : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : Fin n) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d),
      ∀ x ∈ Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa),
        fiv5InE d k hk x ∈ fiv5SEc l σ ρ pr K' (R + 1) := by
  set M := ‖(fiv5InE d k hk : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5In d k)‖ with hMdef
  set C₁ := max 1 (8 / p₁) with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  have hC₀ : 0 < C₁ := by linarith
  filter_upwards [thick_sub_SE hd hk hKdom hKK' hε₀ hp₁ hp hK' R δa,
    eventually_delta_le (M := M) (norm_nonneg _) hC₁1] with n hSE hn
  intro l σ hσ ρ pr x hx
  refine ⟨hSE l σ hσ ρ pr x hx, ?_⟩
  obtain ⟨-, hδC⟩ := hn
  set δ := M * (((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ)) with hδ
  have hδp : δ ≤ p₁ / 8 := by
    refine hδC.trans ?_
    rw [div_le_div_iff₀ hC₀ (by norm_num)]
    have : 8 / p₁ ≤ C₁ := le_max_right _ _
    rw [div_le_iff₀ hp₁] at this; linarith
  rw [Metric.mem_thickening_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  set z := fiv5InE d k hk y with hz
  set z' := fiv5InE d k hk x with hz'
  have hzz : ‖z' - z‖ ≤ δ := by
    rw [hz, hz', ← map_sub]
    refine ((fiv5InE d k hk : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5In d k).le_opNorm (x - y)).trans ?_
    rw [hδ, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _)
  have hS : z ∈ fiv5SIn hk l σ ρ pr K R δa := hy
  obtain ⟨-, -, -, hc1, hce, hcap, hκ, -, -⟩ := hS
  have hwp : p₁ ≤ ‖z.2.1‖ := hp _ hκ
  have hw0 : z.2.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hp₁ hwp)
  have hww := (w_sub_le z z').trans hzz
  have hnn := v_normalize_sub_le z'.2.1 z.2.1 hw0
  have hnn' : ‖‖z'.2.1‖⁻¹ • z'.2.1 - ‖z.2.1‖⁻¹ • z.2.1‖ ≤ 1 / 4 := by
    refine hnn.trans ?_
    rw [div_le_iff₀ (lt_of_lt_of_le hp₁ hwp)]
    nlinarith
  refine ⟨hc1, hce, ?_⟩
  have h2 := norm_add_le (‖z'.2.1‖⁻¹ • z'.2.1 - ‖z.2.1‖⁻¹ • z.2.1) (‖z.2.1‖⁻¹ • z.2.1 - capRef d σ)
  rw [sub_add_sub_cancel] at h2
  linarith

end KineticRiesz.Impl.LaneV
