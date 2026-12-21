module

public import KineticRiesz.Impl.LaneO.Packet.DensityFormula
public import KineticRiesz.Impl.LaneO.Packet.InvDetEq
public import KineticRiesz.Impl.LaneO.Packet.ParamIntegral
public import KineticRiesz.Impl.LaneO.Packet.WBounds
public import KineticRiesz.Impl.LaneO.Packet.QBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Lane O: lem:packet S-E3 `rho_C_m_minus_2` (source l.7381-7386: "the `C^(m-2)` norm is bounded independently of `M`")
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Integration owner: H. Reviewer: Q (independent). Statement of record: Workers/H/notes/P12_P16_SPLIT.txt item S-E3
(`CkB (m-2) K ρ_τ` with `K` independent of `M`), in the form of Workers/O/notes/SE3_PLAN.txt: for all `R₀, B` there are `ε₀ > 0` and `K ≥ 0` such that for all `τ ∈ [1/2, 1)`,
`ε ≤ ε₀`, every `Φ` with `CkB (m-1) ε (Φ - (ξ + τ w))` (inline: `ContDiff` and the order-`0..m-1` bounds by `ε`, exactly as in `global_inverse` / `density_formula`), every `C^(m-1)`
two-sided inverse `W` of `w ↦ Φ (ξ, w)`, and every `C^∞` function `G` on `Phase d` vanishing for `‖p‖ > R₀` (`Phase d` carries the sup norm) with `‖D^j G‖ ≤ B` for `j ≤ m-2`, the density
`H y = ∫ ξ, G (ξ, W (ξ, y)) / |det D_wΦ (ξ, W (ξ, y))|` (eq:Yrho, the integrand exactly as in `density_formula`) is `C^(m-2)` with `‖D^j H‖ ≤ K` for `j ≤ m-2`.
`K` and `ε₀` depend on `d, m, R₀, B` only (they are chosen before `τ, ε, Φ, W, G`), in particular not on `τ, ε, Φ` ("independent of `M`").
Route (no PRD; same statement): `det D_wΦ > 0` (from `density_formula`), `1/det D_wΦ (ξ, W) = det ∂_y W` (`InvDetEq`), so the integrand is `q = (G ∘ U) · det ∂_y W`; derivative bounds of
`q` from `WBounds` (`global_inverse` + uniqueness of two-sided inverses) and `QBounds` (Faà di Bruno + Leibniz, `DetDerivBound`), and differentiation under the integral to order `m-2` from `ParamIntegral`
(`q (ξ, y) = 0` for `‖ξ‖ > R₀`). No lower bound on any determinant is used. No frozen statement. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open MeasureTheory Set Metric KineticRiesz

variable {d : ℕ}

/-- **S-E3 `rho_C_m_minus_2`.** -/
theorem rho_C_m_minus_2 (m : ℕ) (hm : 2 ≤ m) :
    ∀ R0 B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ ε : ℝ), 1 / 2 ≤ τ → τ < 1 → ε ≤ ε₀ →
      ∀ Φ : Phase d → Pos d,
      ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun p : Phase d => Φ p - (p.1 + τ • p.2)) →
      (∀ j : ℕ, j ≤ m - 1 → ∀ p : Phase d,
        ‖iteratedFDeriv ℝ j (fun p : Phase d => Φ p - (p.1 + τ • p.2)) p‖ ≤ ε) →
      ∀ W : Phase d → Pos d,
        (∀ ξ w : Pos d, W (ξ, Φ (ξ, w)) = w) → (∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) →
        ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) W →
        ∀ G : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G →
          (∀ p : Phase d, R0 < ‖p‖ → G p = 0) →
          (∀ j : ℕ, j ≤ m - 2 → ∀ p : Phase d, ‖iteratedFDeriv ℝ j G p‖ ≤ B) →
          ContDiff ℝ ((m - 2 : ℕ) : WithTop ℕ∞) (fun y : Pos d => ∫ ξ,
            G (ξ, W (ξ, y)) / |(fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det|) ∧
          ∀ j : ℕ, j ≤ m - 2 → ∀ y : Pos d, ‖iteratedFDeriv ℝ j (fun y : Pos d => ∫ ξ,
            G (ξ, W (ξ, y)) / |(fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det|) y‖ ≤ K := by
  intro R0 B
  obtain ⟨ε₁, hε₁, hDF⟩ := density_formula (d := d) m hm
  obtain ⟨ε₂, hε₂, K2, hK2, hWB⟩ := W_bounds (d := d) m hm
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 2 := ⟨m - 2, by omega⟩
  obtain ⟨Kq, hKq, hq⟩ := q_bounds d N B K2
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (volume (closedBall (0 : Pos d) R0)).toReal * Kq,
    mul_nonneg ENNReal.toReal_nonneg hKq, ?_⟩
  intro τ ε hτ hτ1 hε Φ hecd heB W hWl hWr hWc G hGc hGs hGB
  have hεd : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hεw : ε ≤ ε₂ := hε.trans (min_le_right _ _)
  have hGcs : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phase d) R0)
      fun p hp => by
        by_contra hn
        exact hp (hGs p (not_le.1 (mem_closedBall_zero_iff.not.1 hn)))
  obtain ⟨hpos, -, -, -⟩ := hDF τ ε hτ hτ1 hεd Φ hecd heB W hWl hWr hWc G hGc hGcs
  have hne : ((N + 2 - 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (show N + 2 - 1 ≠ 0 by omega)
  have hWd : Differentiable ℝ W := hWc.differentiable hne
  have hed : Differentiable ℝ (fun p : Phase d => Φ p - (p.1 + τ • p.2)) := hecd.differentiable hne
  have hΦd : Differentiable ℝ Φ := by
    have : Φ = fun p : Phase d => (Φ p - (p.1 + τ • p.2)) + (p.1 + τ • p.2) := by
      funext p
      simp
    rw [this]
    exact hed.add (differentiable_fst.add (differentiable_snd.const_smul τ))
  have hWb := hWB τ ε hτ hτ1 hεw Φ hecd heB W hWl hWr
  obtain ⟨hqcd, hqb⟩ := hq W G hWc (fun j h1 h2 p => hWb j h1 h2 p) hGc hGB
  have hH : (fun y : Pos d => ∫ ξ, G (ξ, W (ξ, y)) / |(fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det|) =
      fun y => ∫ ξ, (fun p : Phase d => G (p.1, W p) *
        ((fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).det) (ξ, y) := by
    funext y
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    exact div_abs_det_eq hΦd hWd hWr ξ y (hpos ξ (W (ξ, y))) _
  rw [hH]
  refine param_integral R0 N (fun p : Phase d => G (p.1, W p) *
    ((fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).det) Kq hqcd ?_ hqb
  intro p hp
  have hle : ‖p.1‖ ≤ ‖((p.1, W p) : Phase d)‖ := by simp [Prod.norm_def]
  have : G (p.1, W p) = 0 := hGs _ (lt_of_lt_of_le hp hle)
  simp [this]

end KineticRiesz.Impl.LaneO.Packet
end
