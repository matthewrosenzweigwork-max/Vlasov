module

public import KineticRiesz.Impl.LaneD.LocalLimitTransport
public import KineticRiesz.Impl.LaneA.LocalFlowReg
public import KineticRiesz.Impl.LaneA.LocalFlowLiouville
public import KineticRiesz.Impl.LaneH.MollKernelField
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# lem:local, node L5 (ε → 0), part F: the regularized solutions (lane F)

Source: proof of lem:local, l.9612-9618 (the regularized problem: the field
`-∇(g_s ⋆ χ_ε) ⋆ ρ`, its characteristic flow, and `f^ε_t = f₀ ∘ X_t^{-1}`).

* `mollSeq d n`: normalized bumps with support radius `1 / (n + 1)` (the mollifiers `χ_ε`);
* `exists_approx`: for data `g` (`C^∞`, integrable, with a first moment), every coupling `κ` and
  every `n`, the regularized flow `Φ` and the density `fe = g ∘ Φ_t^{-1}`:
  - satisfy the hypotheses of L4's families;
  - every `fe t` is `C^∞`;
  - `fe` solves `∂_t fe = -D fe · (v, κ F[χ_n ⋆ fe_t])` at every time.

The field identity is H's `mollKernel_field`; the flow is measure preserving by A's
`kinFlow_measurePreserving`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology Metric MeasureTheory KineticRiesz.LaneA.LocalFlow
  KineticRiesz.Impl.LaneH.MollKernel
open scoped ContDiff NNReal

/-- Bumps with radii `1 / (2 (n + 1)) < 1 / (n + 1)`. -/
@[expose] noncomputable def bumpSeq (d n : ℕ) : ContDiffBump (0 : Pos d) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < n + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h]
    linarith

/-- The mollifiers `χ_n`, normalized, supported in `closedBall 0 (1 / (n + 1))`. -/
@[expose] noncomputable def mollSeq (d n : ℕ) : Pos d → ℝ := (bumpSeq d n).normed volume

variable {d : ℕ}

theorem mollSeq_contDiff (n : ℕ) : ContDiff ℝ ∞ (mollSeq d n) := (bumpSeq d n).contDiff_normed

theorem mollSeq_hasCompactSupport (n : ℕ) : HasCompactSupport (mollSeq d n) :=
  (bumpSeq d n).hasCompactSupport_normed

theorem mollSeq_nonneg (n : ℕ) (x : Pos d) : 0 ≤ mollSeq d n x := (bumpSeq d n).nonneg_normed x

theorem mollSeq_integral (n : ℕ) : ∫ x, mollSeq d n x = 1 := (bumpSeq d n).integral_normed

theorem mollSeq_tsupport (n : ℕ) :
    tsupport (mollSeq d n) = closedBall (0 : Pos d) (1 / (n + 1)) :=
  (bumpSeq d n).tsupport_normed_eq

theorem mollSeq_tsupport_one (n : ℕ) : tsupport (mollSeq d n) ⊆ closedBall (0 : Pos d) 1 := by
  rw [mollSeq_tsupport]
  refine closedBall_subset_closedBall ?_
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The regularized solutions. -/
theorem exists_approx {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {g : Phase d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgi : Integrable g) (hgm : Integrable (fun z => g z * ‖z‖))
    (κ : ℝ) (n : ℕ) :
    ∃ Φ : ℝ → Phase d → Phase d, ∃ fe : ℝ → Phase d → ℝ,
      Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) ∧
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', g z' • mollKernel s (mollSeq d n) ((Φ u z).1 - (Φ u z').1))) ∧
      (∀ t z, fe t (Φ t z) = g z) ∧ (∀ t, ContDiff ℝ ∞ (fe t)) ∧
      ∀ t z, HasDerivAt (fun u => fe u z)
        (-(fderiv ℝ (fe t) z (z.2, κ • rieszFieldSmooth s (mollPhase (mollSeq d n) (fe t)) z.1)))
        t := by
  obtain ⟨hW, hWb⟩ := mollKernel_smooth hs (mollSeq_contDiff (d := d) n)
    (mollSeq_hasCompactSupport n)
  obtain ⟨Φ, hΦc, hΦeq, -, hH⟩ := regFlow hW hWb hgi κ
  obtain ⟨Y, Yi, hYeq, hYuniq, hinv, hYs, hYc, hYic, -, -, hYb⟩ := flow_smooth hH
  have hΦY : Φ = Y := funext fun t => funext fun z =>
    hYuniq z (fun t => Φ t z) (hΦc.comp (continuous_id.prodMk continuous_const))
      (fun t => hΦeq t z) t
  subst hΦY
  set W := mollKernel s (mollSeq d n) with hWdef
  set H : ℝ → Phase d → Phase d := fun t p => (p.2, κ • ∫ z', g z' • W (p.1 - (Φ t z').1))
    with hHdef
  have hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) := hH.isJC.continuous
  -- the velocity field `F`
  set F : ℝ → Pos d → Pos d := fun t x => κ • ∫ z', g z' • W (x - (Φ t z').1) with hFdef
  have hFH : ∀ t x, F t x = (H t (x, 0)).2 := fun _ _ => rfl
  have hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2) := by
    simp only [hFH]
    exact continuous_snd.comp (hHc.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)))
  obtain ⟨C1, hC1⟩ := hH.2.2 1 le_rfl
  have hLip : ∀ T : ℝ, ∃ L : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith L (F t) := fun _ =>
    ⟨C1.toNNReal, fun t _ => LipschitzWith.of_dist_le_mul fun x x' => by
      rw [dist_eq_norm, dist_eq_norm, hFH, hFH]
      have h := lipschitz_of_iteratedFDeriv_one (hH.1 t) (hC1 t) (x, 0) (x', 0)
      calc ‖(H t (x, 0)).2 - (H t (x', 0)).2‖ ≤ ‖H t (x, 0) - H t (x', 0)‖ := by
            rw [← Prod.snd_sub]; exact norm_snd_le _
        _ ≤ C1 * ‖(x, (0 : Pos d)) - (x', 0)‖ := h
        _ = C1 * ‖x - x'‖ := by simp [Prod.norm_def]
        _ ≤ C1.toNNReal * ‖x - x'‖ := by
            gcongr; exact Real.le_coe_toNNReal C1⟩
  obtain ⟨C0, hC0'⟩ := hWb 0
  have hC0 : ∀ x, ‖W x‖ ≤ C0 := fun x => by simpa only [norm_iteratedFDeriv_zero] using hC0' x
  have hFb : ∀ T : ℝ, ∃ B : ℝ≥0, ∀ t ∈ Icc (-T) T, ∀ x, ‖F t x‖ ≤ B := fun _ =>
    ⟨(|κ| * ((∫ z, ‖g z‖) * C0)).toNNReal, fun t _ x => by
      have h : ‖∫ z', g z' • W (x - (Φ t z').1)‖ ≤ ∫ z', ‖g z'‖ * C0 :=
        norm_integral_le_of_norm_le (hgi.norm.mul_const C0) (ae_of_all _ fun z' => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hC0 _) (norm_nonneg _))
      rw [integral_mul_const] at h
      calc ‖F t x‖ = |κ| * ‖∫ z', g z' • W (x - (Φ t z').1)‖ := by
            simp only [hFdef, norm_smul, Real.norm_eq_abs]
        _ ≤ |κ| * ((∫ z, ‖g z‖) * C0) := mul_le_mul_of_nonneg_left h (abs_nonneg κ)
        _ ≤ _ := Real.le_coe_toNNReal _⟩
  have hYcz : ∀ z, Continuous (fun t => Φ t z) := fun z =>
    hΦc.comp (continuous_id.prodMk continuous_const)
  have hmp : ∀ t, MeasurePreserving (Φ t) volume volume := fun t =>
    kinFlow_measurePreserving hFc hLip hFb hYcz (fun t z => hYeq t z) t
  refine ⟨Φ, fun t => g ∘ Yi t, hΦc, hΦeq, fun t z => by
    simp only [Function.comp_apply, (hinv t).1 z], fun t => hg.comp (hYs t).2, fun t z => ?_⟩
  have hT := hasDerivAt_of_transport (Y := Φ) (Yi := Yi) (H := H) (u := fun t => g ∘ Yi t)
    (g := g) hYeq hΦc hHc hYic (fun t y => (hinv t).2 y)
    (fun t z => by simp only [Function.comp_apply, (hinv t).1 z]) (t₀ := t) (y := z)
    ((hg.comp (hYs t).2).differentiable (by simp) z)
  -- the moment condition
  have hmom : s = 0 → Integrable (fun z => g z * ‖(Φ t z).1‖) := by
    intro _
    obtain ⟨C, hC⟩ := hYb |t| 1 le_rfl
    have hC' : ∀ y, ‖iteratedFDeriv ℝ 1 (Φ t) y‖ ≤ C := fun y =>
      (hC t ⟨by linarith [neg_abs_le t], le_abs_self t⟩ y).1
    have hlin : ∀ y, ‖(Φ t y).1‖ ≤ ‖Φ t 0‖ + C * ‖y‖ := fun y => by
      have h := lipschitz_of_iteratedFDeriv_one (hYs t).1 hC' y 0
      rw [sub_zero] at h
      calc ‖(Φ t y).1‖ ≤ ‖Φ t y‖ := norm_fst_le _
        _ = ‖(Φ t y - Φ t 0) + Φ t 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖Φ t y - Φ t 0‖ + ‖Φ t 0‖ := norm_add_le _ _
        _ ≤ ‖Φ t 0‖ + C * ‖y‖ := by linarith
    have hcont : Continuous (fun y => g y * ‖(Φ t y).1‖) :=
      hg.continuous.mul (continuous_norm.comp (continuous_fst.comp
        (hΦc.comp (continuous_const.prodMk continuous_id))))
    refine ((hgi.norm.mul_const ‖Φ t 0‖).add (hgm.norm.mul_const C)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hCn : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
    rw [norm_mul, norm_norm, Pi.add_apply, norm_mul, norm_norm]
    calc ‖g y‖ * ‖(Φ t y).1‖ ≤ ‖g y‖ * (‖Φ t 0‖ + C * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hlin y) (norm_nonneg _)
      _ = ‖g y‖ * ‖Φ t 0‖ + ‖g y‖ * ‖y‖ * C := by ring
  have hfield := mollKernel_field (Ψ := Φ t) (Ψi := Yi t) hs (mollSeq_contDiff n)
    (mollSeq_hasCompactSupport n) hgi
    (hmp t) (hYic.comp (continuous_const.prodMk continuous_id)).measurable (hinv t).1 (hinv t).2
    hmom z.1
  have hHz : H t z = (z.2, κ • rieszFieldSmooth s (mollPhase (mollSeq d n) (g ∘ Yi t)) z.1) := by
    simp only [hHdef]
    rw [← hfield]
  rw [hHz] at hT
  exact hT

end KineticRiesz.Impl.LaneD.LocalLimit
