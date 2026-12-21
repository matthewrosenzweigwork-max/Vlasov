module

public import KineticRiesz.Impl.LaneJ.LemEst.Le19Core
public import KineticRiesz.Impl.LaneJ.LemEst.Le19Arith
public import KineticRiesz.Impl.LaneP.LemEst.CondPropsE
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Impl.LaneP.LemEst.LE10Diff

/-!
# LE-19 conditional helper `le19_of_17bScore` (lane J, helper H1 for lem:est, author lane A), source l.4200-4201

Statement of record: `Workers/J/notes/LE19_STATEMENT.lean.txt` v2 (sha256 f6fd9677...): the `eq:linfty` conjunct of the frozen
`lem_est`, for `t ∈ [0, T]`, the scale `b = bst / 2^k`, and the window premise `√b ≤ Tst - T` (the flows `Ψ` live on `[0, Tst]` and
`avgU` evaluates them at `t + u`, `u ∈ [0, √b]`). The outer binders of `lem_est` up to `∃ C` are kept in the frozen order;
`H₀`, `b₀` come from LE-10f (the interval-integrability and measurability inputs of `hasFDerivAt_avgU_of_uniform`).

CONDITIONAL helper (never a closure): its only premise beyond the frozen binders is `hscore : Le17bScoreStmtE`
(LE-17b-score). The window premise is a hypothesis of the conclusion (as in v2); the frozen provider discharges it by taking
`b₀ ≤ (Tst - T)²` (plan LE-21).

Route: `Le19Core.le19_core` gives `|H_{ij,b}[u]| ≤ Ak (1 + ℓ)³ b^{-a}` and `‖∂_v H_{ij,b}[u]‖ ≤ Ak (1 + ℓ)³ b^{-a} (1 + u/b)`;
the first integrates (weight `|1 - u/√b| ≤ 1`) to the `avgU` bound; P's `hasFDerivAt_avgU_of_uniform` identifies `gradL` with
the weighted integral of `∂_v H`, which integrates to the `gradL` bound (`√b (1 + √b/b) ≤ 2`).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneJ.LemEst.Le19Main

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

theorem weight_abs_le {u L : ℝ} (hL : 0 < L) (hu : u ∈ Ioc 0 L) : |1 - u / L| ≤ 1 := by
  rw [abs_le]
  constructor
  · have : u / L ≤ 1 := (div_le_one hL).2 hu.2
    linarith
  · have : 0 ≤ u / L := div_nonneg hu.1.le hL.le
    linarith

open Classical in
theorem le19_of_17bScore (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        Real.sqrt (bst / 2 ^ k) ≤ Tst - T →
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          |avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'| ≤
              C * (1 + Real.log (nG N)) ^ C *
                (bst / 2 ^ k) ^ (1 / 2 - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
            ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
              C * (1 + Real.log (nG N)) ^ C *
                (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨H₁, b₁, hb₁, h10f⟩ := le10f d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid
    hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  have hcore := Le19Core.le19_core d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT hscore Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  refine ⟨max H₁ 0, min b₁ (1 / 2 : ℝ), lt_min hb₁ (by norm_num),
    fun H hH bst hbst hbstle φ φfar hφ => ?_⟩
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH0 : 0 ≤ H := (le_max_right _ _).trans hH
  obtain ⟨N₄, h10fN⟩ := h10f H hH1 bst hbst (hbstle.trans (min_le_left _ _)) φ φfar hφ
  obtain ⟨Ak, hAk0, N₅, hk⟩ := hcore φ (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 H hH0
  refine ⟨max (2 * Ak) 3, max N₄ N₅, fun N hN Ψ hΨ i j hij t ht k hwin z z' hz hz' => ?_⟩
  have hN4 : N₄ ≤ N := (le_max_left _ _).trans hN
  have hN5 : N₅ ≤ N := (le_max_right _ _).trans hN
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  set b : ℝ := bst / 2 ^ k with hbdef
  have hb0 : 0 < b := by positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hbhalf : b ≤ 1 / 2 := hbbst.trans (hbstle.trans (min_le_right _ _))
  set L : ℝ := Real.sqrt b with hLdef
  have hL0 : 0 < L := Real.sqrt_pos.2 hb0
  have hℓ : 0 ≤ Real.log (nG N) := Real.log_natCast_nonneg _
  have hC3 : (3 : ℝ) ≤ max (2 * Ak) 3 := le_max_right _ _
  have hC2 : 2 * Ak ≤ max (2 * Ak) 3 := le_max_left _ _
  have hAC : Ak ≤ max (2 * Ak) 3 := by linarith
  have hBnn : 0 ≤ Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by
    positivity
  have htu : ∀ u ∈ Ioc 0 L, t + u ≤ Tst := fun u hu => by linarith [ht.2, hu.2, hwin]
  -- the value bound
  have habs : ∀ u ∈ Ioc 0 L, ‖(1 - u / L) * transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z'‖ ≤
      Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by
    intro u hu
    have hv := (hk b hb0 hbhalf N hN5 Ψ hΨ i j t htT u hu.1.le (htu u hu) z z' hz hz').1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |1 - u / L| * |transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z'|
        ≤ 1 * (Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) :=
          mul_le_mul (weight_abs_le hL0 hu) hv (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨?_, ?_⟩
  · have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun u => (1 - u / L) * transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z')
      (by rw [Set.uIoc_of_le hL0.le]; exact habs)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL0] at hint
    have hav : |avgU s hq f₀ h χ H φ N (side N) Ψ b i j t z z'| ≤ _ := hint
    exact hav.trans ((mul_comm _ _).le.trans (Le19Arith.avg_main hAk0 hℓ hb0 hAC hC3))
  · -- the gradient bound
    have hopen : IsOpen {v : Pos d | 0 < compDens f₀ Ψ i t (z.1, v)} := by
      obtain ⟨_, _, hreg⟩ := hΨ.regular
      exact isOpen_lt continuous_const ((hreg i t htT).1.continuous.comp
        (Continuous.prodMk continuous_const continuous_id))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z.2
      (show 0 < compDens f₀ Ψ i t (z.1, z.2) from hz)
    have hkey : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball z.2 ε,
        DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') v ∧
        ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') v‖ ≤
          Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
            (1 + L / b) := by
      intro u hu v hv
      have hr := hk b hb0 hbhalf N hN5 Ψ hΨ i j t htT u hu.1.le (htu u hu) (z.1, v) z' (hball hv) hz'
      refine ⟨hr.2.1, hr.2.2.trans (mul_le_mul_of_nonneg_left ?_ hBnn)⟩
      have : u / b ≤ L / b := div_le_div_of_nonneg_right hu.2 hb0.le
      linarith
    have hmeas : ∀ v ∈ ball z.2 ε, AEStronglyMeasurable
        (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z')
        (volume.restrict (Ioc 0 (Real.sqrt b))) := fun v hv =>
      (h10fN N hN4 Ψ hΨ i j hij t ht k (z.1, v) z' (hball hv) hz').1.aestronglyMeasurable
    have hint := h10fN N hN4 Ψ hΨ i j hij t ht k z z' hz hz'
    have hfd := (hasFDerivAt_avgU_of_uniform s hq f₀ h χ H φ N (side N) Ψ hb0 i j t z z' hε hmeas hint
      (fun u hu v hv => (hkey u hu v hv).1) (fun u hu v hv => (hkey u hu v hv).2)).2
    rw [hfd]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun u => (1 - u / L) • fderiv ℝ
        (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') z.2)
      (C := Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
        (1 + L / b))
      (by
        rw [Set.uIoc_of_le hL0.le]
        intro u hu
        rw [norm_smul, Real.norm_eq_abs]
        calc |1 - u / L| * ‖fderiv ℝ
              (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') z.2‖
            ≤ 1 * (Ak * (1 + Real.log (nG N)) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
              (1 + L / b)) :=
              mul_le_mul (weight_abs_le hL0 hu) (hkey u hu z.2 (mem_ball_self hε)).2 (norm_nonneg _)
                zero_le_one
          _ = _ := one_mul _)
    rw [sub_zero, abs_of_pos hL0] at hI
    exact hI.trans (Le19Arith.grad_main hAk0 hℓ hb0 hbhalf hC2 hC3)

end KineticRiesz.Impl.LaneJ.LemEst.Le19Main
