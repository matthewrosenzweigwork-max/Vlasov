module

public import KineticRiesz.Impl.LaneP.LemEst.CondPropsE
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Impl.LaneT.LemEst.FlowDer
public import KineticRiesz.Impl.LaneT.LemEst.PairDer
public import KineticRiesz.Impl.LaneJ.LemEst.PairKernelChi
public import KineticRiesz.Impl.LaneJ.LemEst.Le19Arith
public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneA.LemEstPair

/-!
# LE-19 core (lane J, helper H1 for lem:est, author lane A): uniform bounds on `transKernel` and its `v`-derivative

CONDITIONAL helper (never a closure): the only premise beyond the frozen binders is `hscore : Le17bScoreStmtE`
(LE-17b-score, statement of record in `KineticRiesz.Impl.LaneP.LemEst.CondPropsE`). Everything else is staged:
* LE-9c `compFlow_tc2` (support, density bound, regularity of `μ_{l,τ}` for the comparison flow),
* P's `exists_gridW` (`n ω_l ≤ W`) and `compDens_transport` (positivity along the flow),
* T's `compFlow_vel_bounds` (LE-17b-flow, `Cx`, `Cv`), T's `pairKernel_fderiv_bound` (LE-17b v2 derivative bound),
* J's `pairKernel_pos_bound_chi` (17a-chi, value bound with the cut-score constant `Gχ`).

For every `φ` with `C¹` and support in `[1/2, 2]`, every `H ≥ 0`, there are `Ak ≥ 0` and `N₀` such that for all `N ≥ N₀`,
comparison flows `Ψ`, `i j`, `t ∈ [0, Tst]`, `u ≥ 0` with `t + u ≤ Tst` and `b ∈ (0, 1/2]`, at positivity points
`w`, `z'` of `μ_{i,t}`, `μ_{j,t}`:
`|H_{ij,b}[u](w, z')| ≤ Ak (1 + log n)³ b^{-a}`, `v ↦ H_{ij,b}[u]((w.1, v), z')` is differentiable at `w.2`, and
`‖∂_v H_{ij,b}[u]‖ ≤ Ak (1 + log n)³ b^{-a} (1 + u/b)`, with `a = (d - q)/2 + orbitExcess`, `n = nG N`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneJ.LemEst.Le19Core

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneT.LemEst
  KineticRiesz.Impl.LaneP.LemEst

open Classical in
theorem le19_core (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (hscore : Le17bScoreStmtE d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
      f₀ c h hbump T hT) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∀ r : ℝ, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) →
    ∀ H : ℝ, 0 ≤ H →
    ∃ Ak : ℝ, 0 ≤ Ak ∧ ∃ N₀ : ℕ, ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u : ℝ, 0 ≤ u → t + u ≤ Tst →
      ∀ w z' : Phase d, 0 < compDens f₀ Ψ i t w → 0 < compDens f₀ Ψ j t z' →
        |transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u w z'| ≤
            Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
        DifferentiableAt ℝ (fun v : Pos d => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (w.1, v) z')
          w.2 ∧
        ‖fderiv ℝ (fun v : Pos d => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (w.1, v) z') w.2‖ ≤
          Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
            (1 + u / b) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1 φ hφ1 hφs H hH
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hNt⟩ :=
    KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
      nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₁, hW⟩ := exists_gridW s q β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨Cx, Cv, hCx, hCv, N₂, hfl⟩ := compFlow_vel_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A'
    A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨cχ, cG, hcχ, hcG, N₃, hsc⟩ := hscore Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨C0, hC0, hk0⟩ := PairChi.pairKernel_pos_bound_chi d q s hs0 hq hp K hK δ hδ hφ1 hφs Rb
  obtain ⟨C1, hC1, hk1⟩ := pairKernel_fderiv_bound d q s hs0 hq hp K hK δ hδ hφ1 hφs Rb
  obtain ⟨W', hW0, hW'⟩ : ∃ W' : ℝ, 0 ≤ W' ∧ ∀ N : ℕ, N₁ ≤ N → ∀ j : Fin (nG N),
      (nG N : ℝ) * gridWeight N (side N) j ≤ W' :=
    ⟨max W 0, le_max_right _ _, fun N hN j => (hW N hN j).trans (le_max_left _ _)⟩
  obtain ⟨M', hM0, hM'⟩ : ∃ M' : ℝ, 0 ≤ M' ∧ Mb ≤ M' := ⟨max Mb 0, le_max_right _ _, le_max_left _ _⟩
  have hX1 : 0 ≤ C0 * cχ * (2 * H) ^ 2 * W' * (1 + M') := by positivity
  have hX2 : 0 ≤ C1 * W' * (1 + M') *
      (cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv) := by positivity
  refine ⟨C0 * cχ * (2 * H) ^ 2 * W' * (1 + M') + C1 * W' * (1 + M') *
      (cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv), add_nonneg hX1 hX2,
    max (max N₀ N₁) (max N₂ N₃), fun b hb hb2 N hN Ψ hΨ i j t ht u hu0 htu w z' hw hz' => ?_⟩
  have hN0' : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN1' : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN2' : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3' : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
  have hb1 : b ≤ 1 := hb2.trans (by norm_num)
  have tc2 := fun (l : Fin (nG N)) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hNt N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hWN := hW' N hN1'
  have hmeas : ∀ l, Measurable (compDens f₀ Ψ l (t + u)) :=
    fun l => (hreg l (t + u) hτ).1.continuous.measurable
  have hfM : ∀ l y, compDens f₀ Ψ l (t + u) y ≤ M' :=
    fun l y => ((tc2 l (t + u) hτ).2.1 y).trans hM'
  have hfS : ∀ l y, compDens f₀ Ψ l (t + u) y ≠ 0 →
      y.1 ∈ K ∧ (∀ k, δ ≤ planeRadius q hq k y.1) ∧ ‖y.2‖ ≤ Rb :=
    fun l y hy => ⟨((tc2 l (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 l (t + u) hτ).1 y hy).1).2,
      (norm_snd_le y).trans ((tc2 l (t + u) hτ).1 y hy).2⟩
  have hposi : 0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) w) :=
    (compDens_transport hΨ i ht hτ w) ▸ hw
  have hposj : 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') :=
    (compDens_transport hΨ j ht hτ z') ▸ hz'
  have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH _ hposi
  have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH _ hposj
  obtain ⟨DA, hDA, -, hDAn⟩ := hsi.2
  obtain ⟨DY, hDY, hDYx, hDYv⟩ := hfl N hN2' Ψ hΨ i t ht u hu0 htu w
  have hℓ : 0 ≤ Real.log (nG N) := Real.log_natCast_nonneg _
  have hGχ0 : 0 ≤ cχ * (2 * (H * Real.log (nG N))) ^ 2 := by positivity
  have hG10 : 0 ≤ cG * ((2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3) := by positivity
  have hind : ((if gridDist q hq (Ψ i t (t + u) w).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0)) ≤ 1 := by
    split_ifs <;> norm_num
  have h17a := hk0 b hb hb2 f₀ h χ H N (side N) Ψ i j (t + u) (Ψ i t (t + u) w) (Ψ j t (t + u) z') M' W'
    (cχ * (2 * (H * Real.log (nG N))) ^ 2) hM0 hWN hmeas hfM hfS hsi.1.2 hsj.1.2 hposi hposj
  have h17b := hk1 b hb hb2 f₀ h χ H N (side N) Ψ i j t u w z' M' W'
    (cχ * (2 * (H * Real.log (nG N))) ^ 2)
    (cG * ((2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3)) Cx Cv hu0 hM0 hGχ0 hG10 hCx hCv
    hWN hmeas hfM hfS hposi hposj hsi.1.2 hsj.1.2 DA hDA hDAn DY hDY hDYx hDYv
  refine ⟨?_, h17b.1, ?_⟩
  · refine h17a.trans ((Le19Arith.abs_arith hC0 hcχ hW0 hM0 hb hb1 (Nat.cast_nonneg _) hℓ hind).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hX2)
      (by positivity)) (by positivity)
  · refine h17b.2.trans ((Le19Arith.der_arith hC1 hcχ hcG hH hW0 hM0 hCx hCv hb hb1 (Nat.cast_nonneg _) hℓ hu0
      hind).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hX1) (by positivity)) (by positivity)) (by positivity)

end KineticRiesz.Impl.LaneJ.LemEst.Le19Core
