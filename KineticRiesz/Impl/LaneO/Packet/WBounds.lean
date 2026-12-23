module

public import KineticRiesz.Impl.LaneO.Packet.GlobalInverseBound
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Lane O checked helper: lem:packet S-E3 node 4a, bounds on all derivatives of `W` (and of `U = (ξ, W)`)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. `global_inverse` (S-E1, staged) bounds the derivatives of orders `1..m-1` of `V = W - τ⁻¹ (y - ξ)`
for ITS inverse; here the given two-sided inverse `W` of `w ↦ Φ (ξ, w)` is shown to be that inverse (two-sided inverses are unique), and
`W = B + V` with `B` the linear map `p ↦ τ⁻¹ (p.2 - p.1)` (norm `≤ 4` for `τ ≥ 1/2`), so every derivative of `W` of order `1 ≤ j ≤ m-1` is bounded
by `K_V + 4` (order 1 differs from `V` by `B`, orders `≥ 2` coincide). The constants are those of `global_inverse`, quantified before `τ, ε, Φ, W`.
`U_bounds`: for `U p = (p.1, W p)` all derivatives of order `1 ≤ j ≤ N` are bounded by `1 + K` when those of `W` are bounded by `K`.
Mathlib + staged `GlobalInverseBound`. No frozen statement. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz

/-- All derivatives of positive order of a continuous linear map are bounded by its norm. -/
theorem norm_iteratedFDeriv_clm_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {i : ℕ} (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rcases k with _ | k
  · simp [L.fderiv]
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun m => ?_
    have e : (fun y => fderiv ℝ L y) = fun _ => L := funext fun y => L.fderiv
    rw [iteratedFDeriv_succ_apply_right, e,
      congrFun (iteratedFDeriv_const_of_ne (by omega) L) x]
    simp only [Pi.zero_apply, zero_apply, norm_zero]
    positivity

/-- Adding a continuous linear map changes the derivatives of positive order by at most its norm. -/
theorem norm_iteratedFDeriv_clm_add_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : E → F} {i : ℕ} (hi : 1 ≤ i) {x : E}
    (hg : ContDiffAt ℝ i g x) :
    ‖iteratedFDeriv ℝ i (fun y => L y + g y) x‖ ≤ ‖L‖ + ‖iteratedFDeriv ℝ i g x‖ := by
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (f := fun y => L y) (g := g) (x := x)
    L.contDiff.contDiffAt hg
  have h' : iteratedFDeriv ℝ i (fun y => L y + g y) x = iteratedFDeriv ℝ i (⇑L) x + iteratedFDeriv ℝ i g x := h
  rw [h']
  exact (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_clm_le L hi x) le_rfl)

variable {d : ℕ}

/-- **S-E3 node 4a.** Every derivative of orders `1..m-1` of any `C^(m-1)` two-sided inverse `W` is bounded, by a constant depending on `d, m` only. -/
theorem W_bounds (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ ε : ℝ), 1 / 2 ≤ τ → τ < 1 → ε ≤ ε₀ → ∀ Φ : Phase d → Pos d,
      ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun p : Phase d => Φ p - (p.1 + τ • p.2)) →
      (∀ j : ℕ, j ≤ m - 1 → ∀ p : Phase d,
        ‖iteratedFDeriv ℝ j (fun p : Phase d => Φ p - (p.1 + τ • p.2)) p‖ ≤ ε) →
      ∀ W : Phase d → Pos d,
        (∀ ξ w : Pos d, W (ξ, Φ (ξ, w)) = w) → (∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) →
        ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → ∀ p : Phase d, ‖iteratedFDeriv ℝ j W p‖ ≤ K := by
  obtain ⟨ε₀, hε₀, K, hK0, hGI⟩ := global_inverse (d := d) m hm
  refine ⟨ε₀, hε₀, K + 4, by linarith, ?_⟩
  intro τ ε hτ hτ1 hε Φ hecd heB W hWl hWr j hj1 hjm p
  obtain ⟨W₀, -, hl0, hr0, hc0, hcV, hb⟩ := hGI τ ε hτ hτ1 hε Φ hecd heB
  have hWW : W = W₀ := by
    funext q
    obtain ⟨ξ, y⟩ := q
    calc W (ξ, y) = W (ξ, Φ (ξ, W₀ (ξ, y))) := by rw [hr0]
      _ = W₀ (ξ, y) := hWl ξ _
  rw [hWW]
  set Bm : Phase d →L[ℝ] Pos d :=
    τ⁻¹ • (ContinuousLinearMap.snd ℝ (Pos d) (Pos d) - ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) with hBm
  have hBmp : ∀ q : Phase d, Bm q = τ⁻¹ • (q.2 - q.1) := fun q => by simp [hBm]
  have hτ0 : 0 < τ := by linarith
  have hτi : τ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hτ0 (by norm_num)]
    norm_num
    linarith
  have hBn : ‖Bm‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
    rw [hBmp, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ0]
    have h1 : ‖q.2 - q.1‖ ≤ 2 * ‖q‖ := by
      calc ‖q.2 - q.1‖ ≤ ‖q.2‖ + ‖q.1‖ := norm_sub_le _ _
        _ ≤ ‖q‖ + ‖q‖ := add_le_add (norm_snd_le q) (norm_fst_le q)
        _ = 2 * ‖q‖ := by ring
    calc τ⁻¹ * ‖q.2 - q.1‖ ≤ 2 * (2 * ‖q‖) :=
          mul_le_mul hτi h1 (norm_nonneg _) (by norm_num)
      _ = 4 * ‖q‖ := by ring
  have hsplit : W₀ = fun q => Bm q + (W₀ q - τ⁻¹ • (q.2 - q.1)) := by
    funext q
    rw [hBmp]
    abel
  have hcVj : ContDiffAt ℝ (j : ℕ) (fun q : Phase d => W₀ q - τ⁻¹ • (q.2 - q.1)) p :=
    (hcV.contDiffAt (x := p)).of_le (by exact_mod_cast hjm)
  rw [hsplit]
  refine (norm_iteratedFDeriv_clm_add_le Bm hj1 hcVj).trans ?_
  have := hb j hj1 hjm p
  linarith

/-- **S-E3 node 4a'.** Derivatives of `U p = (p.1, W p)` of orders `1..N`. -/
theorem U_bounds {W : Phase d → Pos d} {K : ℝ} {N : ℕ} (hW : ContDiff ℝ (N : WithTop ℕ∞) W)
    (hK : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ p : Phase d, ‖iteratedFDeriv ℝ j W p‖ ≤ K)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) (p : Phase d) :
    ‖iteratedFDeriv ℝ j (fun q : Phase d => (q.1, W q)) p‖ ≤ 1 + K := by
  set L : Phase d →L[ℝ] (Pos d × Pos d) :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) with hL
  set Ri : Pos d →L[ℝ] (Pos d × Pos d) := ContinuousLinearMap.inr ℝ (Pos d) (Pos d) with hRi
  have hLn : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp [hL, Prod.norm_def]
  have hRn : ‖Ri‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by simp [hRi, Prod.norm_def]
  have hsplit : (fun q : Phase d => (q.1, W q)) = fun q => L q + (Ri ∘ W) q := by
    funext q
    simp [hL, hRi]
  have hcd : ContDiffAt ℝ (j : ℕ) (Ri ∘ W) p :=
    (Ri.contDiff.comp hW).contDiffAt.of_le (by exact_mod_cast hjN)
  rw [hsplit]
  refine (norm_iteratedFDeriv_clm_add_le L hj1 hcd).trans ?_
  have h1 : ‖iteratedFDeriv ℝ j (Ri ∘ W) p‖ ≤ ‖Ri‖ * ‖iteratedFDeriv ℝ j W p‖ :=
    Ri.norm_iteratedFDeriv_comp_left (hW.contDiffAt.of_le (by exact_mod_cast hjN)) le_rfl
  have h2 := hK j hj1 hjN p
  have h3 : ‖Ri‖ * ‖iteratedFDeriv ℝ j W p‖ ≤ K := by
    simpa using mul_le_mul hRn h2 (norm_nonneg _) zero_le_one
  linarith

end KineticRiesz.Impl.LaneO.Packet
end
