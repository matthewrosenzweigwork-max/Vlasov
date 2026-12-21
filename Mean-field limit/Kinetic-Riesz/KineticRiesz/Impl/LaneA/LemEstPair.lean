module

public import KineticRiesz.Impl.LaneF.DyadicMeans

/-!
# lem:est LE-17a: pointwise bound for the pair kernel `H_{ij,b}` at positivity points (l.4170-4176)

At points of the positivity sets of `μ_{i,τ}` and `μ_{j,τ}`,
  `|H_{ij,b}(z,z')| ≤ C B_χ G W b^{-a} (1_{D(x,x') ≤ 2b} + M b^p)`,
where `|χ| ≤ B_χ`, the scores are bounded by `G` there, `n ω_l ≤ W`, and the densities are `≤ M`, with positions in a
compact `K` with plane radii `≥ δ` and velocities `≤ R`. This is "`|H_{ij,b}[u]| ≲ W b^{-a}(I_u + b^p)`" at the time
`τ = t + u` (the source's weight `W` is split here into the score bound `G` and the grid weight bound).
The constant depends only on `(d, q, s, K, δ, φ, R)`.

The density hypotheses are internal helper hypotheses (ThClassKernelMoment pattern). On the lem:est path they are
discharged by LE-9c (the TC-2 export: (K), (R), (M)), and the score bound by F's `abs_cutScore_le_bump` with TC-2 (H).

Provenance (reused unchanged): F's `dyadicPiece_bound` (DyadicBounds), `dyadicMean_bound`, `norm_centeredKernel_le`,
`abs_pairKernel_le` (DyadicMeans).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneA.LemEst

open MeasureTheory Set
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

theorem gridDist_comm {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) :
    gridDist q hq x x' = gridDist q hq x' x := by
  unfold gridDist
  congr 1
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by ring)
  · exact Finset.sum_congr rfl (fun c _ => by ring)

theorem gridWeight_nonneg {q n : ℕ} (N : ℕ) (side : Fin n → Fin q → ℕ) (l : Fin n) :
    0 ≤ gridWeight N side l := by
  unfold gridWeight; positivity

/-- The centered dyadic kernel at positivity points: `‖k_{ij,b}(z,z')‖ ≤ W (C₀ b^{-a} 1_{D≤2b} + C₁ M b^{p-a})`. -/
theorem centeredKernel_pos_bound (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ {n : ℕ} (f₀ : Phase d → ℝ) (N : ℕ)
      (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (j : Fin n) (τ : ℝ)
      (z z' : Phase d) (M W : ℝ), 0 ≤ M → (n : ℝ) * gridWeight N side j ≤ W →
      Measurable (compDens f₀ Ψ j τ) → (∀ y, compDens f₀ Ψ j τ y ≤ M) →
      (∀ y, compDens f₀ Ψ j τ y ≠ 0 → y.1 ∈ K ∧ (∀ l, δ ≤ planeRadius q hq l y.1) ∧ ‖y.2‖ ≤ R) →
      z.1 ∈ K → (∀ l, δ ≤ planeRadius q hq l z.1) → 0 < compDens f₀ Ψ j τ z' →
      ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j τ z z'‖ ≤
        C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) := by
  obtain ⟨C0, hC0, hJ⟩ := dyadicPiece_bound d q s hs0 hq hp K hK δ hδ hφ.continuous hφs
  obtain ⟨C1, hC1, hJm⟩ := dyadicMean_bound q s hs0 hq hp K hK δ hδ hφ hφs R
  refine ⟨C0 + C1, by positivity, fun b hb hb2 n f₀ N side Ψ j τ z z' M W hM hW hmeas hfM hfS hzK hzr hz' => ?_⟩
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
  set p : ℝ := ((d - q : ℕ) : ℝ)
  have hz'S := hfS z' hz'.ne'
  have hw0 : 0 ≤ (n : ℝ) * gridWeight N side j := mul_nonneg (Nat.cast_nonneg _) (gridWeight_nonneg N side j)
  have hW0 : 0 ≤ W := hw0.trans hW
  have h1 := hJ b hb z.1 hzK z'.1 hz'S.1 hzr hz'S.2.1
  have h2 := (hJm b hb hb2 (compDens f₀ Ψ j τ) M hmeas hM hfM hfS z.1 hzK hzr).2
  have hI0 : 0 ≤ (if gridDist q hq z.1 z'.1 ≤ 2 * b then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hpa : b ^ (p - a) = b ^ (-a) * b ^ p := by
    rw [sub_eq_neg_add, Real.rpow_add hb]
  have hba : 0 ≤ b ^ (-a) := Real.rpow_nonneg hb.le _
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg hb.le _
  refine (norm_centeredKernel_le f₀ N side Ψ _ j τ z z' hw0).trans ?_
  calc (n : ℝ) * gridWeight N side j *
        (‖dyadicPiece s q hq φ b z.1 z'.1‖ +
          ‖∫ y, dyadicPiece s q hq φ b z.1 y.1 ∂(densMeas (compDens f₀ Ψ j τ))‖)
      ≤ W * (C0 * b ^ (-a) * (if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) +
          C1 * M * b ^ (p - a)) :=
        mul_le_mul hW (add_le_add h1 h2) (by positivity) hW0
    _ ≤ (C0 + C1) * W * b ^ (-a) *
          ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ p) := by
        rw [hpa]
        have e1 : C0 * (b ^ (-a) * (if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0)) ≤
            (C0 + C1) * (b ^ (-a) * (if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hba hI0)
        have e2 : C1 * (M * (b ^ (-a) * b ^ p)) ≤ (C0 + C1) * (M * (b ^ (-a) * b ^ p)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM (mul_nonneg hba hbp))
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add e1 e2) hW0]

/-- **LE-17a.** `|H_{ij,b}(z,z')| ≤ C B_χ G W b^{-a} (1_{D(x,x')≤2b} + M b^p)` at positivity points. -/
theorem pairKernel_pos_bound (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ {n : ℕ} (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
      (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n) (τ : ℝ)
      (z z' : Phase d) (M W Bχ G : ℝ), 0 ≤ M → 0 ≤ G → (∀ r, |χ r| ≤ Bχ) →
      (∀ l, (n : ℝ) * gridWeight N side l ≤ W) →
      (∀ l, Measurable (compDens f₀ Ψ l τ)) → (∀ l y, compDens f₀ Ψ l τ y ≤ M) →
      (∀ l y, compDens f₀ Ψ l τ y ≠ 0 → y.1 ∈ K ∧ (∀ k, δ ≤ planeRadius q hq k y.1) ∧ ‖y.2‖ ≤ R) →
      (‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (z.1, v))) z.2‖ ≤ G) →
      (‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j τ (z'.1, v))) z'.2‖ ≤ G) →
      0 < compDens f₀ Ψ i τ z → 0 < compDens f₀ Ψ j τ z' →
      |pairKernel s hq f₀ h χ H φ N side Ψ b i j τ z z'| ≤
        C * Bχ * G * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hk⟩ := centeredKernel_pos_bound d q s hs0 hq hp K hK δ hδ hφ hφs R
  refine ⟨2 * C, by positivity, fun b hb hb2 n f₀ h χ H N side Ψ i j τ z z' M W Bχ G hM hG hχ hW hmeas
    hfM hfS hGz hGz' hz hz' => ?_⟩
  have hB : 0 ≤ Bχ := (abs_nonneg _).trans (hχ 0)
  have hzS := hfS i z hz.ne'
  have hz'S := hfS j z' hz'.ne'
  have k1 := hk b hb hb2 f₀ N side Ψ j τ z z' M W hM (hW j) (hmeas j) (hfM j) (hfS j) hzS.1 hzS.2.1 hz'
  have k2 := hk b hb hb2 f₀ N side Ψ i τ z' z M W hM (hW i) (hmeas i) (hfM i) (hfS i) hz'S.1 hz'S.2.1 hz
  rw [gridDist_comm q hq z'.1 z.1] at k2
  refine (abs_pairKernel_le s hq f₀ h χ H φ N side Ψ b i j τ z z' hχ hG hG
    (fun _ => hGz) (fun _ => hGz')).trans ?_
  set X := C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
    ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ)))
  have hBG : 0 ≤ Bχ * G := mul_nonneg hB hG
  calc Bχ * G * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j τ z z'‖ +
        Bχ * G * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i τ z' z‖
      ≤ Bχ * G * X + Bχ * G * X :=
        add_le_add (mul_le_mul_of_nonneg_left k1 hBG) (mul_le_mul_of_nonneg_left k2 hBG)
    _ = 2 * C * Bχ * G * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((if gridDist q hq z.1 z'.1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) := by
        simp only [X]; ring

end KineticRiesz.Impl.LaneA.LemEst
