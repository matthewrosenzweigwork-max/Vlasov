module

public import KineticRiesz.Frozen.LaneE.IsRadialCutoff
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.Shared.KernelBounds
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Provider for `KineticRiesz.exists_isSmoothTruncation` (Lane E)

Exports `KineticRiesz.Impl.LaneE.exists_isSmoothTruncation`. Imported only by the frozen anchor.
Route (T-A3, by convolution):
- `H_n = (1 - χ(2^n ·)) K` vanishes on the ball of radius `2^{-n}`. By eq:K (j = 0, 1) away from
  the origin it is bounded and Lipschitz, with constant `L_n`.
- `K_n = ρ_n ⋆ H_n`, with `ρ_n` a normed bump of radius `ε_n = 2^{-n}/(L_n+1)`.
  - It is `C^∞`, and `D^j K_n = (D^j ρ_n) ⋆ H_n` gives bounded derivatives of all orders.
  - `|K_n - H_n| ≤ L_n ε_n ≤ 2^{-n}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff Convolution

namespace KineticRiesz.LaneE.ST

/-- Convolving a bounded measurable function with a smooth compactly supported kernel gives
bounded derivatives of every order. -/
theorem conv_iteratedFDeriv_bounded {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Pos d → F} (hHm : AEStronglyMeasurable H volume) {M : ℝ} (hH : ∀ y, ‖H y‖ ≤ M) :
    ∀ j : ℕ, ∀ {E' G : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [CompleteSpace G] (L : E' →L[ℝ] F →L[ℝ] G) (g : Pos d → E'),
      ContDiff ℝ ∞ g → HasCompactSupport g →
        ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (g ⋆[L, volume] H) x‖ ≤ C := by
  have hHi : LocallyIntegrable H volume := by
    refine fun x => ⟨ball x 1, ball_mem_nhds _ one_pos, ?_⟩
    exact Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne hHm
      (Eventually.of_forall hH)
  intro j
  induction j with
  | zero =>
    intro E' G _ _ _ _ _ L g hg hgc
    refine ⟨‖L‖ * M * ∫ t, ‖g t‖, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
    calc ‖(g ⋆[L, volume] H) x‖ = ‖∫ t, L (g t) (H (x - t))‖ := rfl
      _ ≤ ∫ t, ‖L‖ * M * ‖g t‖ := by
          refine norm_integral_le_of_norm_le (hgi.norm.const_mul _) (Eventually.of_forall fun t => ?_)
          calc ‖L (g t) (H (x - t))‖ ≤ ‖L‖ * ‖g t‖ * ‖H (x - t)‖ := L.le_opNorm₂ _ _
            _ ≤ ‖L‖ * ‖g t‖ * M := by gcongr; exact hH _
            _ = ‖L‖ * M * ‖g t‖ := by ring
      _ = ‖L‖ * M * ∫ t, ‖g t‖ := integral_const_mul _ _
  | succ j ih =>
    intro E' G _ _ _ _ _ L g hg hgc
    have hfd : fderiv ℝ (g ⋆[L, volume] H) = (fderiv ℝ g ⋆[L.precompL (Pos d), volume] H) :=
      funext fun x => (hgc.hasFDerivAt_convolution_left L (hg.of_le (by exact_mod_cast le_top)) hHi x).fderiv
    obtain ⟨C, hC⟩ := ih (L.precompL (Pos d)) (fderiv ℝ g)
      (hg.fderiv_right (m := ∞) (by exact_mod_cast le_top)) (hgc.fderiv ℝ)
    refine ⟨C, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    exact hC x

/-- `‖y‖^e ≤ max 1 (r₀^e)` for `0 < r₀ ≤ ‖y‖ ≤ 1` and any real exponent. -/
theorem rpow_le_max_of_mem {r0 x e : ℝ} (hr0 : 0 < r0) (h1 : r0 ≤ x) (h2 : x ≤ 1) :
    x ^ e ≤ max 1 (r0 ^ e) := by
  rcases le_or_gt 0 e with he | he
  · exact (Real.rpow_le_one (hr0.le.trans h1) h2 he).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hr0 h1 he.le).trans (le_max_right _ _)

/-- Kernel bounds away from the origin: for `‖y‖ ≥ r₀ > 0`, `‖∇^j K(y)‖ ≤ |C_K| max 1 (r₀^{-(1+s+j)})`. -/
theorem kernel_bound_away {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} (hKb : KernelBounds s CK K)
    {j : ℕ} (hj : j ≤ 2) {r0 : ℝ} (hr0 : 0 < r0) (y : Pos d) (hy : r0 ≤ ‖y‖) :
    ‖iteratedFDeriv ℝ j K y‖ ≤ |CK| * max 1 (r0 ^ (-(1 + s + j))) := by
  have hm : 1 ≤ max 1 (r0 ^ (-(1 + s + j))) := le_max_left _ _
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · refine ((hKb j hj).1 y (hr0.trans_le hy) h1).trans ?_
    calc CK * ‖y‖ ^ (-(1 + s + j)) ≤ |CK| * ‖y‖ ^ (-(1 + s + j)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ |CK| * max 1 (r0 ^ (-(1 + s + j))) :=
          mul_le_mul_of_nonneg_left (rpow_le_max_of_mem hr0 hy h1) (abs_nonneg _)
  · refine ((hKb j hj).2 y h1.le).trans ?_
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hm)

/-- The truncation `H_n = (1 - χ(2^n ·)) K` is bounded and Lipschitz. -/
theorem trunc_bounded_lipschitz {d : ℕ} {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) {χ : Pos d → ℝ} (hχ : Fluct.IsRadialCutoff χ) (n : ℕ) :
    ∃ M L : ℝ≥0, (∀ y, ‖(1 - χ ((2 : ℝ) ^ n • y)) • K y‖ ≤ M) ∧
      LipschitzWith L (fun y => (1 - χ ((2 : ℝ) ^ n • y)) • K y) := by
  set c : ℝ := (2 : ℝ) ^ n with hc
  have hc0 : 0 < c := by positivity
  set r0 : ℝ := c⁻¹ with hr0def
  have hr0 : 0 < r0 := inv_pos.2 hc0
  set φ : Pos d → ℝ := fun y => χ (c • y) with hφ
  have hχc : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 2) fun y hy => ?_
    exact hχ.2.2.2 y (by simpa using hy)
  have hφs : ContDiff ℝ ∞ φ := hχ.1.comp (contDiff_const_smul c)
  have hφc : HasCompactSupport φ := hχc.comp_smul hc0.ne'
  obtain ⟨B0, hB0⟩ := hφc.exists_bound_of_continuous hφs.continuous
  obtain ⟨B1, hB1⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous
    (hφs.continuous_fderiv (by simp))
  set A0 : ℝ := |CK| * max 1 (r0 ^ (-(1 + s + (0 : ℕ)))) with hA0
  set A1 : ℝ := |CK| * max 1 (r0 ^ (-(1 + s + (1 : ℕ)))) with hA1
  set H : Pos d → Pos d := fun y => (1 - φ y) • K y with hH
  have hzero : ∀ y, ‖y‖ ≤ r0 → H y = 0 := by
    intro y hy
    have : φ y = 1 := by
      refine hχ.2.2.1 _ ?_
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
      calc c * ‖y‖ ≤ c * r0 := mul_le_mul_of_nonneg_left hy hc0.le
        _ = 1 := mul_inv_cancel₀ hc0.ne'
    simp [hH, this]
  have hK0 : ∀ y, r0 ≤ ‖y‖ → ‖K y‖ ≤ A0 := fun y hy => by
    have := kernel_bound_away hKb (j := 0) (by norm_num) hr0 y hy
    rwa [norm_iteratedFDeriv_zero] at this
  have hK1 : ∀ y, r0 ≤ ‖y‖ → ‖fderiv ℝ K y‖ ≤ A1 := fun y hy => by
    have := kernel_bound_away hKb (j := 1) (by norm_num) hr0 y hy
    rwa [norm_iteratedFDeriv_one] at this
  have hKd : ∀ y, r0 ≤ ‖y‖ → DifferentiableAt ℝ K y := fun y hy => by
    have hy0 : y ∈ ({0}ᶜ : Set (Pos d)) := by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h; rw [h, norm_zero] at hy; linarith
    exact (hK2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hy0)
  -- derivative of `H`
  have hHd : ∀ y, ∃ D : Pos d →L[ℝ] Pos d, HasFDerivAt H D y ∧
      ‖D‖ ≤ (1 + |B0|) * A1 + |B1| * A0 := by
    intro y
    have hR : 0 ≤ (1 + |B0|) * A1 + |B1| * A0 := by
      have : 0 ≤ A0 := mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
      have : 0 ≤ A1 := mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
      positivity
    rcases lt_or_ge ‖y‖ r0 with hy | hy
    · refine ⟨0, ?_, by simpa using hR⟩
      refine (hasFDerivAt_const (0 : Pos d) y).congr_of_eventuallyEq ?_
      have : ball (0 : Pos d) r0 ∈ 𝓝 y := isOpen_ball.mem_nhds (by simpa using hy)
      filter_upwards [this] with z hz
      exact hzero z (by simpa using (mem_ball_zero_iff.1 hz).le)
    · have h1 : HasFDerivAt (fun z => 1 - φ z) (-(fderiv ℝ φ y)) y :=
        ((hφs.differentiable (by simp)) y).hasFDerivAt.const_sub 1
      refine ⟨(1 - φ y) • fderiv ℝ K y + (-(fderiv ℝ φ y)).smulRight (K y),
        h1.smul (hKd y hy).hasFDerivAt, ?_⟩
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        refine mul_le_mul ?_ (hK1 y hy) (norm_nonneg _) (by positivity)
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_one]
        exact add_le_add le_rfl ((hB0 y).trans (le_abs_self _))
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg]
        exact mul_le_mul ((hB1 y).trans (le_abs_self _)) (hK0 y hy) (norm_nonneg _)
          (abs_nonneg _)
  have hDiff : Differentiable ℝ H := fun y => (hHd y).choose_spec.1.differentiableAt
  refine ⟨Real.toNNReal ((1 + |B0|) * A0), Real.toNNReal ((1 + |B0|) * A1 + |B1| * A0),
    fun y => ?_, lipschitzWith_of_nnnorm_fderiv_le hDiff fun y => ?_⟩
  · show ‖H y‖ ≤ _
    rcases lt_or_ge ‖y‖ r0 with hy | hy
    · rw [hzero y hy.le, norm_zero]; exact NNReal.coe_nonneg _
    · refine le_trans ?_ (Real.le_coe_toNNReal _)
      rw [hH, norm_smul]
      refine mul_le_mul ?_ (hK0 y hy) (norm_nonneg _) (by positivity)
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_one]
      exact add_le_add le_rfl ((hB0 y).trans (le_abs_self _))
  · obtain ⟨D, hD, hDn⟩ := hHd y
    rw [hD.fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
    exact hDn.trans (Real.le_coe_toNNReal _)

end KineticRiesz.LaneE.ST

namespace KineticRiesz.Impl.LaneE

open KineticRiesz.Fluct

theorem exists_isSmoothTruncation {d : ℕ} {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl := by
  choose M L hM hL using fun n => KineticRiesz.LaneE.ST.trunc_bounded_lipschitz hK2 hKb hχ n
  set H : ℕ → Pos d → Pos d := fun n y => (1 - χ ((2 : ℝ) ^ n • y)) • K y with hH
  have hε : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ n / ((L n : ℝ) + 1) := fun n => by positivity
  set φ : ℕ → ContDiffBump (0 : Pos d) := fun n =>
    ⟨(1 / 2 : ℝ) ^ n / ((L n : ℝ) + 1) / 2, (1 / 2 : ℝ) ^ n / ((L n : ℝ) + 1),
      half_pos (hε n), half_lt_self (hε n)⟩ with hφ
  have hHm : ∀ n, AEStronglyMeasurable (H n) volume := fun n =>
    (hL n).continuous.aestronglyMeasurable
  have hHi : ∀ n, LocallyIntegrable (H n) volume := fun n =>
    (hL n).continuous.locallyIntegrable
  refine ⟨fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H n,
    fun n => ⟨?_, fun j => ?_, fun y => ?_⟩⟩
  · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed (hHi n)
  · exact KineticRiesz.LaneE.ST.conv_iteratedFDeriv_bounded (hHm n) (hM n) j _ _
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed
  · rw [← dist_eq_norm]
    refine (φ n).dist_normed_convolution_le (hHm n) fun x hx => ?_
    have hxy : dist x y < (1 / 2 : ℝ) ^ n / ((L n : ℝ) + 1) := hx
    calc dist (H n x) (H n y) ≤ L n * dist x y := (hL n).dist_le_mul x y
      _ ≤ ((L n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((L n : ℝ) + 1)) :=
          mul_le_mul (by linarith) hxy.le dist_nonneg (by positivity)
      _ = (1 / 2 : ℝ) ^ n := by field_simp

end KineticRiesz.Impl.LaneE
