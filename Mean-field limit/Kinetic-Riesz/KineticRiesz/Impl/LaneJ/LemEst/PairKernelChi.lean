module

public import KineticRiesz.Impl.LaneA.LemEstPair

/-!
# 17a-chi (lane J, helper H1 for lem:est, author lane A; coordinator request ahead of LE-19)

Statement: Workers/J/notes/L17a_CHI_STATEMENT.lean.txt (sha256 307c9ac8...). A re-run of the staged
LE-17a `pairKernel_pos_bound` (KineticRiesz.Impl.LaneA.LemEstPair, l.89-103). The uncut score bounds
`‖∇_v log μ‖ ≤ G` are replaced by the cut-score bounds
`|χ(H log n h(Ψ i τ 0 z))| · ‖∇_v log μ_i(z)‖ ≤ Gχ` (and the j version at z′).
Only staged results are used: `centeredKernel_pos_bound` and `gridDist_comm`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.LemEst

namespace KineticRiesz.Impl.LaneJ.LemEst.PairChi

/-- Cut-score bound: the cut factor times the velocity gradient, bounded pointwise by `Gc`,
gives `|cutScore| ≤ Gc ‖k‖`. -/
theorem abs_cutScore_chi_le {d n : ℕ} (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (t : ℝ) (z : Phase d) (Gc : ℝ)
    (hc : |χ (H * Real.log n * h (Ψ i t 0 z))| *
      ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2‖ ≤ Gc)
    (k : Pos d) :
    |cutScore f₀ h χ H Ψ i t z k| ≤ Gc * ‖k‖ := by
  have hGc : 0 ≤ Gc := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hc
  unfold cutScore
  split_ifs with hpos
  · have hL : ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2 k‖ ≤
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2‖ * ‖k‖ :=
      ContinuousLinearMap.le_opNorm _ _
    calc |χ (H * Real.log n * h (Ψ i t 0 z)) *
          fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2 k|
        = |χ (H * Real.log n * h (Ψ i t 0 z))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2 k‖ := by
          rw [abs_mul, Real.norm_eq_abs]
      _ ≤ |χ (H * Real.log n * h (Ψ i t 0 z))| *
            (‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2‖ * ‖k‖) :=
          mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      _ = (|χ (H * Real.log n * h (Ψ i t 0 z))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2‖) * ‖k‖ := by ring
      _ ≤ Gc * ‖k‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · simp only [mul_zero, abs_zero]
    exact mul_nonneg hGc (norm_nonneg _)

theorem pairKernel_pos_bound_chi (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ {n : ℕ} (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
      (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n) (τ : ℝ)
      (z z' : Phase d) (M W Gχ : ℝ), 0 ≤ M →
      (∀ l, (n : ℝ) * gridWeight N side l ≤ W) →
      (∀ l, Measurable (compDens f₀ Ψ l τ)) → (∀ l y, compDens f₀ Ψ l τ y ≤ M) →
      (∀ l y, compDens f₀ Ψ l τ y ≠ 0 → y.1 ∈ K ∧ (∀ k, δ ≤ planeRadius q hq k y.1) ∧ ‖y.2‖ ≤ R) →
      |χ (H * Real.log n * h (Ψ i τ 0 z))| *
          ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (z.1, v))) z.2‖ ≤ Gχ →
      |χ (H * Real.log n * h (Ψ j τ 0 z'))| *
          ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j τ (z'.1, v))) z'.2‖ ≤ Gχ →
      0 < compDens f₀ Ψ i τ z → 0 < compDens f₀ Ψ j τ z' →
      |pairKernel s hq f₀ h χ H φ N side Ψ b i j τ z z'| ≤
        C * Gχ * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hk⟩ := centeredKernel_pos_bound d q s hs0 hq hp K hK δ hδ hφ hφs R
  refine ⟨2 * C, by positivity, fun b hb hb2 n f₀ h χ H N side Ψ i j τ z z' M W Gχ hM hW hmeas
    hfM hfS hGz hGz' hz hz' => ?_⟩
  have hGχ0 : 0 ≤ Gχ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hGz
  have hzS := hfS i z hz.ne'
  have hz'S := hfS j z' hz'.ne'
  have k1 := hk b hb hb2 f₀ N side Ψ j τ z z' M W hM (hW j) (hmeas j) (hfM j) (hfS j) hzS.1 hzS.2.1 hz'
  have k2 := hk b hb hb2 f₀ N side Ψ i τ z' z M W hM (hW i) (hmeas i) (hfM i) (hfS i) hz'S.1 hz'S.2.1 hz
  rw [gridDist_comm q hq z'.1 z.1] at k2
  have hpk : |pairKernel s hq f₀ h χ H φ N side Ψ b i j τ z z'| ≤
      Gχ * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j τ z z'‖ +
        Gχ * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i τ z' z‖ := by
    unfold pairKernel
    exact (abs_add_le _ _).trans (add_le_add
      (abs_cutScore_chi_le f₀ h χ H Ψ i τ z _ hGz _)
      (abs_cutScore_chi_le f₀ h χ H Ψ j τ z' _ hGz' _))
  refine hpk.trans ?_
  set X := C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
    ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ)))
  calc Gχ * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j τ z z'‖ +
        Gχ * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i τ z' z‖
      ≤ Gχ * X + Gχ * X :=
        add_le_add (mul_le_mul_of_nonneg_left k1 hGχ0) (mul_le_mul_of_nonneg_left k2 hGχ0)
    _ = 2 * C * Gχ * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) := by
        simp only [X]; ring

end KineticRiesz.Impl.LaneJ.LemEst.PairChi
