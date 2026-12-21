module

public import KineticRiesz.Impl.LaneO.Packet.WBounds
public import KineticRiesz.Impl.LaneO.Packet.DetDerivBound
public import KineticRiesz.Impl.LaneO.Packet.ParamIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.Composition

/-! # Lane O checked helper: lem:packet S-E3 nodes 4b and 5 (`M_bounds`, `q_bounds`)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. With `M := ∂_y W = (D W) ∘ inr` and `q (ξ, y) := G (ξ, W (ξ, y)) · det M (ξ, y)` (by `InvDetEq`,
`q = G (ξ, W) / |det D_wΦ (ξ, W)|` once `det D_wΦ > 0`):
* `M_bounds`: if `W` is `C^(N+1)` with `‖D^j W‖ ≤ K` for `1 ≤ j ≤ N+1`, then `M` is `C^N` and `‖D^i M‖ ≤ K` for `i ≤ N`
  (`D^i M = R (D^i (D W))`, `R f = f ∘ inr`, `‖R‖ ≤ 1`, `‖D^i (D W)‖ = ‖D^(i+1) W‖`).
* `q_bounds`: `q` is `C^N` and `‖D^i q‖ ≤ K_q` for `i ≤ N` on all of `Phase d`, with `K_q` depending only on `d, N, B, K` (chosen before `W, G`):
  Faà di Bruno (`norm_iteratedFDeriv_comp_le`) for `G ∘ U` (`U = (ξ, W)`, `U_bounds`) and for `det ∘ M` (`det_derivs_bounded`), then Leibniz
  (`norm_iteratedFDeriv_mul_le`); `∑ choose = 2^i`. No division, hence no lower bound on a determinant, is needed.
Imports: `WBounds`, `DetDerivBound`, `ParamIntegral` (this lane) + Mathlib. No frozen statement. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz

variable {d : ℕ}

/-- **S-E3 node 4b.** Bounds for `M = ∂_y W`. -/
theorem M_bounds {N : ℕ} {K : ℝ} {W : Phase d → Pos d}
    (hW : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) W)
    (hK : ∀ j : ℕ, 1 ≤ j → j ≤ N + 1 → ∀ p : Phase d, ‖iteratedFDeriv ℝ j W p‖ ≤ K) :
    ContDiff ℝ (N : WithTop ℕ∞)
      (fun p : Phase d => (fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) ∧
    ∀ i : ℕ, i ≤ N → ∀ p : Phase d,
      ‖iteratedFDeriv ℝ i
        (fun p : Phase d => (fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) p‖ ≤ K := by
  obtain ⟨R, hR1, hRf⟩ := exists_inrComp d (Pos d)
  have hn1 : ((N : ℕ) : WithTop ℕ∞) + 1 ≤ ((N + 1 : ℕ) : WithTop ℕ∞) := by push_cast; exact le_rfl
  have hfd : ContDiff ℝ (N : WithTop ℕ∞) (fderiv ℝ W) := hW.fderiv_right hn1
  have hKnn : 0 ≤ K := (norm_nonneg _).trans (hK 1 le_rfl (by omega) 0)
  have hfun : (fun p : Phase d => (fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) =
      R ∘ fderiv ℝ W := funext fun p => (hRf _).symm
  rw [hfun]
  refine ⟨R.contDiff.comp hfd, fun i hi p => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ i (R ∘ fderiv ℝ W) p‖ ≤ ‖R‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ W) p‖ :=
    R.norm_iteratedFDeriv_comp_left hfd.contDiffAt (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_fderiv] at h1
  have h2 := hK (i + 1) (by omega) (by omega) p
  exact h1.trans (by simpa using mul_le_mul hR1 h2 (norm_nonneg _) zero_le_one)

/-- **S-E3 node 5.** Bounds for `q = (G ∘ U) · det M` on all of `Phase d`; the constant is chosen before `W` and `G`. -/
theorem q_bounds (d N : ℕ) (B K : ℝ) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ (W : Phase d → Pos d) (G : Phase d → ℝ),
      ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) W →
      (∀ j : ℕ, 1 ≤ j → j ≤ N + 1 → ∀ p : Phase d, ‖iteratedFDeriv ℝ j W p‖ ≤ K) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G →
      (∀ j : ℕ, j ≤ N → ∀ p : Phase d, ‖iteratedFDeriv ℝ j G p‖ ≤ B) →
      ContDiff ℝ (N : WithTop ℕ∞) (fun p : Phase d =>
        G (p.1, W p) * ((fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).det) ∧
      ∀ i : ℕ, i ≤ N → ∀ p : Phase d, ‖iteratedFDeriv ℝ i (fun p : Phase d =>
        G (p.1, W p) * ((fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).det) p‖ ≤ Kq := by
  obtain ⟨C, hC⟩ := det_derivs_bounded d N (max K 0)
  set Bp : ℝ := max B 0 with hBp
  set Kp : ℝ := max K 0 with hKp
  set Cp : ℝ := max C 0 with hCp
  set D : ℝ := 1 + Kp with hD
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  set c1 : ℝ := (N.factorial : ℝ) * Bp * D ^ N with hc1
  set c2 : ℝ := (N.factorial : ℝ) * Cp * D ^ N with hc2
  have hc1n : 0 ≤ c1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBp0) (pow_nonneg hD0 _)
  have hc2n : 0 ≤ c2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCp0) (pow_nonneg hD0 _)
  refine ⟨2 ^ N * (c1 * c2), mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg hc1n hc2n), ?_⟩
  intro W G hW hK hG hB
  have hNW : ContDiff ℝ (N : WithTop ℕ∞) W := hW.of_le (by exact_mod_cast Nat.le_succ N)
  have hKW : ∀ j : ℕ, 1 ≤ j → j ≤ N + 1 → ∀ p : Phase d, ‖iteratedFDeriv ℝ j W p‖ ≤ Kp :=
    fun j h1 h2 p => (hK j h1 h2 p).trans (le_max_left _ _)
  obtain ⟨hMcd, hMb⟩ := M_bounds hW hKW
  set M : Phase d → (Pos d →L[ℝ] Pos d) :=
    fun p => (fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) with hM
  have hUcd : ContDiff ℝ (N : WithTop ℕ∞) (fun p : Phase d => (p.1, W p)) :=
    contDiff_fst.prodMk hNW
  have hGN : ContDiff ℝ (N : WithTop ℕ∞) G := hG.of_le (by exact_mod_cast le_top)
  have hdet : ContDiff ℝ (N : WithTop ℕ∞)
      (fun f : Pos d →L[ℝ] Pos d => f.det) :=
    (contDiff_det_euclid d).of_le (by exact_mod_cast le_top)
  have hgcd : ContDiff ℝ (N : WithTop ℕ∞) (fun p : Phase d => G (p.1, W p)) := hGN.comp hUcd
  have hhcd : ContDiff ℝ (N : WithTop ℕ∞) (fun p : Phase d => (M p).det) := hdet.comp hMcd
  -- `G ∘ U`
  have hD1pow : ∀ l : ℕ, 1 ≤ l → D ≤ D ^ l := fun l hl => le_self_pow₀ hD1 (by omega)
  have hg : ∀ i : ℕ, i ≤ N → ∀ p : Phase d,
      ‖iteratedFDeriv ℝ i (fun p : Phase d => G (p.1, W p)) p‖ ≤ c1 := by
    intro i hi p
    have h := norm_iteratedFDeriv_comp_le (g := G) (f := fun p : Phase d => (p.1, W p)) (n := i)
      (N := (N : WithTop ℕ∞)) hGN hUcd (by exact_mod_cast hi) p (C := Bp) (D := D)
      (fun j hj => (hB j (hj.trans hi) _).trans (le_max_left _ _))
      (fun j hj1 hj2 => by
        have hu := U_bounds hNW (fun j h1 h2 p => hKW j h1 (by omega) p) hj1 (hj2.trans hi) p
        calc ‖iteratedFDeriv ℝ j (fun q : Phase d => (q.1, W q)) p‖ ≤ 1 + Kp := hu
          _ = D := hD.symm
          _ ≤ D ^ j := hD1pow j hj1)
    refine h.trans ?_
    rw [hc1]
    have hf : (i.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hi
    have hp : D ^ i ≤ D ^ N := pow_le_pow_right₀ hD1 hi
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf hBp0) hp (pow_nonneg hD0 _)
      (mul_nonneg (Nat.cast_nonneg _) hBp0)
  -- `det ∘ M`
  have hMn : ∀ p : Phase d, ‖M p‖ ≤ Kp := fun p => by
    have := hMb 0 (Nat.zero_le _) p
    rwa [norm_iteratedFDeriv_zero] at this
  have hh : ∀ i : ℕ, i ≤ N → ∀ p : Phase d,
      ‖iteratedFDeriv ℝ i (fun p : Phase d => (M p).det) p‖ ≤ c2 := by
    intro i hi p
    have h := norm_iteratedFDeriv_comp_le (g := fun f : Pos d →L[ℝ] Pos d => f.det) (f := M) (n := i)
      (N := (N : WithTop ℕ∞)) hdet hMcd (by exact_mod_cast hi) p (C := Cp) (D := D)
      (fun j hj => (hC j (hj.trans hi) (M p) (hMn p)).trans (le_max_left _ _))
      (fun j hj1 hj2 =>
        ((hMb j (hj2.trans hi) p).trans (by linarith : Kp ≤ D)).trans (hD1pow j hj1))
    refine h.trans ?_
    rw [hc2]
    have hf : (i.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hi
    have hp : D ^ i ≤ D ^ N := pow_le_pow_right₀ hD1 hi
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf hCp0) hp (pow_nonneg hD0 _)
      (mul_nonneg (Nat.cast_nonneg _) hCp0)
  -- Leibniz
  have hq : ∀ i : ℕ, i ≤ N → ∀ p : Phase d,
      ‖iteratedFDeriv ℝ i (fun p : Phase d => G (p.1, W p) * (M p).det) p‖ ≤ 2 ^ N * (c1 * c2) := by
    intro i hi p
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := fun p : Phase d => G (p.1, W p))
      (g := fun p : Phase d => (M p).det) hgcd hhcd p (by exact_mod_cast hi)
    refine hmul.trans ?_
    calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
            ‖iteratedFDeriv ℝ k (fun p : Phase d => G (p.1, W p)) p‖ *
            ‖iteratedFDeriv ℝ (i - k) (fun p : Phase d => (M p).det) p‖
        ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (c1 * c2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hg k (hk'.trans hi) p) (hh (i - k) ((Nat.sub_le _ _).trans hi) p)
              (norm_nonneg _) hc1n) (Nat.cast_nonneg _)
      _ = 2 ^ i * (c1 * c2) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose i
      _ ≤ 2 ^ N * (c1 * c2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg hc1n hc2n)
  exact ⟨hgcd.mul hhcd, hq⟩

end KineticRiesz.Impl.LaneO.Packet
end
