module

public import KineticRiesz.Impl.LaneG.FailFiv5VarMotion
public import KineticRiesz.Impl.LaneG.FailFlowE1Inst

/-!
# th:failure (iv), Fiv5 5d, [CHART-VAR] part (3): the pair-0 barrier (lane F)

`M t = 12 c / |y t|²` with `c = λ/N` and `y` the isolated half difference of pair `0` (source l.6550-6566, 6619-6626).
From the per-orbit package of lem:perturb (P3, `pairs_log_pkg`) with `A₀` the motion constant: `ρ_w ≤ 2|y|` gives
`t² M ≤ t² Mint(ρ_w) ≤ 1/4 + K t²τ²/(τ²+t²)²`, and the motion bound keeps the exact pair distance `≥ |y|`, so
`2 |c DK₀(x_{p₀} - x_{p₁}) u| ≤ 6 c |y|⁻² |u| ≤ M |u|`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- Pointwise barrier algebra for one pair. -/
theorem pair_barrier_pt {c ρw yn Mi t Kb τ : ℝ} (hc : 0 ≤ c) (hρw : 0 < ρw) (hρy : ρw ≤ 2 * yn)
    (hMi : Mi = c * 2 * 24 * (ρw ^ 2)⁻¹)
    (hMt : t ^ 2 * Mi ≤ 1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) :
    0 < yn ∧ t ^ 2 * (12 * c / yn ^ 2) ≤ 1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 := by
  have hy : 0 < yn := by linarith
  refine ⟨hy, le_trans ?_ hMt⟩
  rw [hMi]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  rw [div_le_iff₀ (by positivity)]
  have h1 : ρw ^ 2 ≤ 4 * yn ^ 2 := by nlinarith
  have h2 : c * 2 * 24 * (ρw ^ 2)⁻¹ * yn ^ 2 = 48 * c * (yn ^ 2 / ρw ^ 2) := by field_simp; ring
  rw [h2]
  have h3 : (1 / 4 : ℝ) ≤ yn ^ 2 / ρw ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  nlinarith

/-- Internal coefficient of the exact pair. -/
theorem pair_coeff_pt {c yn : ℝ} (hc : 0 ≤ c) (hy : 0 < yn) {D : Pos d} (hD : yn ≤ ‖D‖) (u : Pos d) :
    2 * ‖c • fderiv ℝ (rieszForce 0) D u‖ ≤ (12 * c / yn ^ 2) * ‖u‖ := by
  have hD0 : D ≠ 0 := by
    intro h; rw [h, norm_zero] at hD; linarith
  have h := norm_fderiv_kZero_apply_le hD0 u
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hDp : 0 < ‖D‖ := norm_pos_iff.2 hD0
  have hinv : (‖D‖ ^ 2)⁻¹ ≤ (yn ^ 2)⁻¹ := by
    gcongr
  have hu := norm_nonneg u
  calc 2 * (c * ‖fderiv ℝ (rieszForce 0) D u‖) ≤ 2 * (c * (3 * (‖D‖ ^ 2)⁻¹ * ‖u‖)) := by gcongr
    _ ≤ 2 * (c * (3 * (yn ^ 2)⁻¹ * ‖u‖)) := by gcongr
    _ = 6 * c / yn ^ 2 * ‖u‖ := by field_simp; ring
    _ ≤ 12 * c / yn ^ 2 * ‖u‖ := by gcongr; linarith

/-- The exact pair distance stays above `|y|` under the motion bound. -/
theorem pair_dist_ge {Q x0 x1 y : Pos d} {e : ℝ} (h0 : ‖x0 - (Q + y)‖ ≤ e) (h1 : ‖x1 - (Q + -y)‖ ≤ e)
    (he : 2 * e ≤ ‖y‖) : ‖y‖ ≤ ‖x0 - x1‖ := by
  have hid : x0 - x1 = (2 : ℝ) • y + ((x0 - (Q + y)) - (x1 - (Q + -y))) := by module
  have h2 : ‖(2 : ℝ) • y‖ = 2 * ‖y‖ := by rw [norm_smul, Real.norm_two]
  have h3 := norm_sub_le (x0 - (Q + y)) (x1 - (Q + -y))
  have h4 := norm_add_le ((2 : ℝ) • y + ((x0 - (Q + y)) - (x1 - (Q + -y)))) (-((x0 - (Q + y)) - (x1 - (Q + -y))))
  simp only [add_neg_cancel_right, norm_neg] at h4
  rw [← hid] at h4
  linarith

theorem chartW_zero (lam : ℝ) {n k : ℕ} (hn : 0 < n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) :
    chartW lam σ ρ pr z ⟨0, hn⟩ = I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) := by
  funext t'; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

theorem grpConfig_fst_pair {n : ℕ} (C P : Fin n → Pos d) (W : Fin n → ℝ → Config d 2) (t : ℝ) (a : Fin 2)
    (i : Fin n) : (grpConfig C P W t (finProdFinEquiv (a, i))).1 = (C i + t • P i) + (W i t a).1 := by
  simp only [grpConfig, Equiv.symm_apply_apply]

/-- **[CHART-VAR] (3).** The pair-0 barrier, for any motion obeying the motion bound with constant `Cst`. -/
theorem chart_barrier {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) (R : ℝ) {Cst : ℝ} (hCst : 0 < Cst) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ 2 * n → ∀ hn : 0 < n, ∀ (k : ℕ) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
      (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (δa : ℝ) (z : Fiv5In d k),
      z ∈ fiv5SIn hk l σ ρ pr K R δa → ∀ x : ℝ → Config d (2 * n),
      (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j,
          ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).1‖ ≤
            Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) →
      ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        0 < ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ∧
        t ^ 2 * (12 * (lam / ((2 * n : ℕ) : ℝ)) /
            ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ^ 2) ≤
          1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 ∧
        ∀ u : Pos d,
          2 * ‖(lam / ((2 * n : ℕ) : ℝ)) • fderiv ℝ (rieszForce 0)
              ((x t (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).1 -
                (x t (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).1) u‖ ≤
            (12 * (lam / ((2 * n : ℕ) : ℝ)) /
              ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ^ 2) * ‖u‖ := by
  obtain ⟨Kb, hKb, hP⟩ := Perturb.pairs_log_pkg (ρP := max R 1) (D := 3) hlam rfl hK hKdom
  obtain ⟨N₁, hN₁⟩ := hP Cst hCst
  refine ⟨Kb, hKb, N₁, fun n hN hn k hk l σ ρ pr δa z hz x hx => ?_⟩
  set i0 : Fin n := ⟨0, hn⟩
  obtain ⟨κ, hκK, hκ⟩ := orbits_of_fiv5SIn hlam hn hKdom hz i0
  have hW0 := chartW_zero lam hn σ ρ pr z
  obtain ⟨ρw, τw, hτ, ρmin, hρmin, -, hρlow, hρdist, hMt, hsm, -⟩ := hN₁ (2 * n) hN _ ⟨κ, hκK, hκ⟩
  refine ⟨τw, hτ, fun t ht => ?_⟩
  set w := chartW lam σ ρ pr z i0 with hw
  have hc : (0 : ℝ) ≤ lam / ((2 * n : ℕ) : ℝ) := by positivity
  have hρpos : 0 < ρw t := lt_of_lt_of_le hρmin (hρlow t ht)
  have hρy : ρw t ≤ 2 * ‖(w t 0).1‖ := by
    have := hρdist t ht 0 1 (by decide)
    rwa [Perturb.pair_dist_eq hκ t 0 1 (by decide)] at this
  have hMi : Perturb.Mint 0 lam 2 (2 * n) (ρw t) = lam / ((2 * n : ℕ) : ℝ) * 2 * 24 * (ρw t ^ 2)⁻¹ := by
    rw [Mint_zero_eq' lam 2 (2 * n) hρpos]; push_cast; ring
  obtain ⟨hy, hbar⟩ := pair_barrier_pt hc hρpos hρy hMi (hMt t ht)
  rw [← hW0]
  refine ⟨hy, hbar, fun u => pair_coeff_pt hc hy ?_ u⟩
  -- the exact pair distance
  have hsm' := hsm t ht
  simp only [accelA, ↓reduceIte] at hsm'
  have hE : 1 ≤ Real.exp (Kb / 2) := Real.one_le_exp (by positivity)
  have hN20 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) := by positivity
  have he : 2 * (Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) ≤ ‖(w t 0).1‖ := by
    have h0 : 0 ≤ Cst * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 := by positivity
    nlinarith
  have hx0 := hx t ht (finProdFinEquiv ((0 : Fin 2), i0))
  have hx1 := hx t ht (finProdFinEquiv ((1 : Fin 2), i0))
  rw [grpConfig_fst_pair] at hx0 hx1
  rw [(pair_antisymm hκ t).1] at hx1
  exact pair_dist_ge hx0 hx1 he

end KineticRiesz.Impl.LaneG.FailEnt
