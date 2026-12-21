module

public import KineticRiesz.Impl.LaneG.FailFiv5Chart
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# [GLOG] (CHARTPKG_SPLIT v1, part (b)), file 1: the chart `w ↦ (p, A, B)` of `chartK` (lane U)

`chartQ σ e b u₀ c w = (‖w‖, A(w), B(w))` collects the three slots of `chartK σ e b u₀ c w` that vary with `w`
(the `q = (p, A, B)` of I1-C2 (e)). On the cap `‖w/‖w‖ - e‖ ≤ 1/2` (with `‖e‖ = 1`, `‖c‖ = 1`, `|σ| ≤ 1`) it is
differentiable and `‖D chartQ (w)‖ ≤ 1 + 10/‖w‖` (via the pointwise Lipschitz bound and `norm_fderiv_le_of_lip'`).
Source l.6526-6536 ("bounded density in these charts"). Author U.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneU.Glog

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- The varying slots `(p, A, B)` of the chart parameter `chartK σ e b u₀ c w`. -/
def chartQ (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c : Pos d) (w : Pos d) : ℝ × Pos d × Pos d :=
  ((chartK σ e b u₀ c w).1, (chartK σ e b u₀ c w).2.2.1, (chartK σ e b u₀ c w).2.2.2.1)

/-- Normalisation is `2/‖w‖`-Lipschitz at `w` (pointwise form). -/
theorem norm_normalize_sub_le (x w : Pos d) (hw : w ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖w‖⁻¹ • w‖ ≤ 2 * ‖x - w‖ / ‖w‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hwn' : ‖w‖ ≠ 0 := hwn.ne'
  have key : ‖(‖x‖⁻¹ - ‖w‖⁻¹) • x‖ ≤ ‖x - w‖ / ‖w‖ := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [smul_zero, norm_zero]; positivity
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hxn' : ‖x‖ ≠ 0 := hxn.ne'
    rw [norm_smul, Real.norm_eq_abs,
      show ‖x‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖x‖) / (‖x‖ * ‖w‖) by field_simp,
      abs_div, abs_of_pos (mul_pos hxn hwn)]
    calc |‖w‖ - ‖x‖| / (‖x‖ * ‖w‖) * ‖x‖ = |‖w‖ - ‖x‖| / ‖w‖ := by field_simp
      _ ≤ ‖x - w‖ / ‖w‖ := by
        gcongr
        rw [norm_sub_rev]; exact abs_norm_sub_norm_le w x
  have hsplit : ‖x‖⁻¹ • x - ‖w‖⁻¹ • w = ‖w‖⁻¹ • (x - w) + (‖x‖⁻¹ - ‖w‖⁻¹) • x := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖w‖⁻¹ • (x - w)‖ = ‖x - w‖ / ‖w‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [hsplit]
  calc _ ≤ ‖‖w‖⁻¹ • (x - w)‖ + ‖(‖x‖⁻¹ - ‖w‖⁻¹) • x‖ := norm_add_le _ _
    _ ≤ ‖x - w‖ / ‖w‖ + ‖x - w‖ / ‖w‖ := add_le_add h1.le key
    _ = 2 * ‖x - w‖ / ‖w‖ := by ring

/-- Inversion in the unit sphere: `‖m/‖m‖² - m'/‖m'‖²‖ = ‖m - m'‖/(‖m‖ ‖m'‖)`. -/
theorem norm_inversion_sub (m m' : Pos d) (hm : m ≠ 0) (hm' : m' ≠ 0) :
    ‖(‖m‖ ^ 2)⁻¹ • m - (‖m'‖ ^ 2)⁻¹ • m'‖ = ‖m - m'‖ / (‖m‖ * ‖m'‖) := by
  have h := EuclideanGeometry.dist_inversion_inversion (c := (0 : Pos d)) hm hm' 1
  simp only [EuclideanGeometry.inversion, vsub_eq_sub, sub_zero, vadd_eq_add,
    add_zero, dist_eq_norm, one_pow, one_div, inv_pow] at h
  rw [h]
  ring

/-- `hhFrame` through the inversion: `hhFrame e n c = c - (2 ⟪(n+e)/‖n+e‖², c⟫) (n+e)`. -/
theorem hhFrame_eq_inv (e n c : Pos d) :
    hhFrame e n c = c - (2 * inner ℝ ((‖n + e‖ ^ 2)⁻¹ • (n + e)) c) • (n + e) := by
  unfold hhFrame
  rw [real_inner_smul_left]
  congr 2
  ring

/-- The Householder frame is `4`-Lipschitz in `n` where `‖n + e‖ ≥ 1` (pointwise form; `‖c‖ = 1`). -/
theorem norm_hhFrame_sub_le (e c n n' : Pos d) (hc : ‖c‖ = 1) (hm : 1 ≤ ‖n + e‖) (hm' : n' + e ≠ 0) :
    ‖hhFrame e n c - hhFrame e n' c‖ ≤ 4 * ‖n - n'‖ := by
  set m := n + e with hmdef
  set m' := n' + e with hm'def
  have hm0 : m ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hm)
  have hmn : 0 < ‖m‖ := lt_of_lt_of_le one_pos hm
  have hmn' : 0 < ‖m'‖ := norm_pos_iff.2 hm'
  have hmm : m - m' = n - n' := by rw [hmdef, hm'def]; abel
  set s := inner ℝ ((‖m‖ ^ 2)⁻¹ • m) c with hs
  set s' := inner ℝ ((‖m'‖ ^ 2)⁻¹ • m') c with hs'
  have hs1 : |s| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hc, mul_one, norm_smul, norm_inv, norm_pow, norm_norm,
      show (‖m‖ ^ 2)⁻¹ * ‖m‖ = ‖m‖⁻¹ by field_simp]
    exact inv_le_one_of_one_le₀ hm
  have hss : |s - s'| ≤ ‖m - m'‖ / (‖m‖ * ‖m'‖) := by
    rw [hs, hs', ← inner_sub_left, ← norm_inversion_sub m m' hm0 hm']
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hc, mul_one]
  have hdiff : hhFrame e n c - hhFrame e n' c = (2 : ℝ) • ((s' - s) • m' - s • (m - m')) := by
    rw [hhFrame_eq_inv, hhFrame_eq_inv]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_two]
  have h1 : ‖(s' - s) • m'‖ ≤ ‖m - m'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    calc |s - s'| * ‖m'‖ ≤ ‖m - m'‖ / (‖m‖ * ‖m'‖) * ‖m'‖ := by gcongr
      _ = ‖m - m'‖ / ‖m‖ := by field_simp
      _ ≤ ‖m - m'‖ := div_le_self (norm_nonneg _) hm
  have h2 : ‖s • (m - m')‖ ≤ ‖m - m'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖m - m'‖ ≤ 1 * ‖m - m'‖ := by gcongr
      _ = ‖m - m'‖ := one_mul _
  calc 2 * ‖(s' - s) • m' - s • (m - m')‖ ≤ 2 * (‖(s' - s) • m'‖ + ‖s • (m - m')‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 2 * (‖m - m'‖ + ‖m - m'‖) := by gcongr
    _ = 4 * ‖n - n'‖ := by rw [hmm]; ring

/-- Pointwise Lipschitz bound of the chart at `w`. -/
theorem chartQ_sub_le (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c x w : Pos d) (hσ : |σ| ≤ 1) (hc : ‖c‖ = 1)
    (hw : w ≠ 0) (hm : 1 ≤ ‖‖x‖⁻¹ • x + e‖) (hm' : ‖w‖⁻¹ • w + e ≠ 0) :
    ‖chartQ σ e b u₀ c x - chartQ σ e b u₀ c w‖ ≤ (1 + 10 / ‖w‖) * ‖x - w‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hn := norm_normalize_sub_le x w hw
  have hh := norm_hhFrame_sub_le e c (‖x‖⁻¹ • x) (‖w‖⁻¹ • w) hc hm hm'
  set nx := ‖x‖⁻¹ • x
  set nw := ‖w‖⁻¹ • w
  set θ := pairTheta 0 b
  set hx := hhFrame e nx c
  set hw' := hhFrame e nw c
  have hxw : 0 ≤ ‖x - w‖ := norm_nonneg _
  have h10 : 0 ≤ 10 / ‖w‖ * ‖x - w‖ := by positivity
  have hfive : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hcomb : ∀ a₁ a₂ : ℝ, |a₁| ≤ 1 → |a₂| ≤ 1 →
      ‖a₁ • (nx - nw) + a₂ • (hx - hw')‖ ≤ 10 / ‖w‖ * ‖x - w‖ := by
    intro a₁ a₂ ha₁ ha₂
    calc ‖a₁ • (nx - nw) + a₂ • (hx - hw')‖ ≤ |a₁| * ‖nx - nw‖ + |a₂| * ‖hx - hw'‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖nx - nw‖ + 1 * (4 * ‖nx - nw‖) := by gcongr
      _ = 5 * ‖nx - nw‖ := by ring
      _ ≤ 5 * (2 * ‖x - w‖ / ‖w‖) := by gcongr
      _ = 10 / ‖w‖ * ‖x - w‖ := by ring
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · show ‖‖x‖ - ‖w‖‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le x w).trans ?_
    nlinarith
  · show ‖σ • (Real.cos θ • nx - Real.sin θ • hx) - σ • (Real.cos θ • nw - Real.sin θ • hw')‖ ≤ _
    rw [show σ • (Real.cos θ • nx - Real.sin θ • hx) - σ • (Real.cos θ • nw - Real.sin θ • hw') =
      σ • (Real.cos θ • (nx - nw) + (-Real.sin θ) • (hx - hw')) by module, norm_smul, Real.norm_eq_abs]
    have := hcomb (Real.cos θ) (-Real.sin θ) hcos (by rwa [abs_neg])
    calc |σ| * ‖Real.cos θ • (nx - nw) + (-Real.sin θ) • (hx - hw')‖ ≤ 1 * (10 / ‖w‖ * ‖x - w‖) := by
          gcongr
      _ ≤ _ := by nlinarith
  · show ‖(Real.sin θ • nx + Real.cos θ • hx) - (Real.sin θ • nw + Real.cos θ • hw')‖ ≤ _
    rw [show (Real.sin θ • nx + Real.cos θ • hx) - (Real.sin θ • nw + Real.cos θ • hw') =
      Real.sin θ • (nx - nw) + Real.cos θ • (hx - hw') by module]
    have := hcomb (Real.sin θ) (Real.cos θ) hsin hcos
    nlinarith

/-- The chart is differentiable at `w ≠ 0` with `w/‖w‖ + e ≠ 0`. -/
theorem differentiableAt_chartQ (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) (hw : w ≠ 0)
    (hm : ‖w‖⁻¹ • w + e ≠ 0) : DifferentiableAt ℝ (chartQ σ e b u₀ c) w := by
  have h1 : DifferentiableAt ℝ (fun x : Pos d => ‖x‖) w := differentiableAt_id.norm ℝ hw
  have hn : DifferentiableAt ℝ (fun x : Pos d => ‖x‖⁻¹ • x) w :=
    (h1.inv (norm_ne_zero_iff.2 hw)).smul differentiableAt_id
  have hm2 : DifferentiableAt ℝ (fun x : Pos d => ‖x‖⁻¹ • x + e) w := hn.add_const e
  have hin : DifferentiableAt ℝ (fun x : Pos d => 2 * inner ℝ (‖x‖⁻¹ • x + e) c) w :=
    (hm2.inner ℝ (differentiableAt_const c)).const_mul 2
  have hsq : DifferentiableAt ℝ (fun x : Pos d => ‖‖x‖⁻¹ • x + e‖ ^ 2) w := hm2.norm_sq ℝ
  have hq : DifferentiableAt ℝ
      (fun x : Pos d => (2 * inner ℝ (‖x‖⁻¹ • x + e) c) / ‖‖x‖⁻¹ • x + e‖ ^ 2) w :=
by
    simp only [div_eq_mul_inv]
    exact hin.mul (hsq.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hm)))
  have hh : DifferentiableAt ℝ (fun x : Pos d => hhFrame e (‖x‖⁻¹ • x) c) w :=
    (differentiableAt_const c).sub (hq.smul hm2)
  set θ := pairTheta 0 b
  have hA : DifferentiableAt ℝ (fun x : Pos d =>
      σ • (Real.cos θ • (‖x‖⁻¹ • x) - Real.sin θ • hhFrame e (‖x‖⁻¹ • x) c)) w :=
    ((hn.const_smul (Real.cos θ)).sub (hh.const_smul (Real.sin θ))).const_smul σ
  have hB : DifferentiableAt ℝ (fun x : Pos d =>
      Real.sin θ • (‖x‖⁻¹ • x) + Real.cos θ • hhFrame e (‖x‖⁻¹ • x) c) w :=
    (hn.const_smul (Real.sin θ)).add (hh.const_smul (Real.cos θ))
  exact h1.prodMk (hA.prodMk hB)

/-- On the cap, `‖w/‖w‖ + e‖ ≥ 3/2`. -/
theorem cap_add_norm_ge (e w : Pos d) (he : ‖e‖ = 1) (hcap : ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2) :
    3 / 2 ≤ ‖‖w‖⁻¹ • w + e‖ := by
  have h2e : ‖e + e‖ = 2 := by rw [← two_smul ℝ e, norm_smul, he]; norm_num
  have h4 := norm_add_le (‖w‖⁻¹ • w + e) (e - ‖w‖⁻¹ • w)
  rw [show ‖w‖⁻¹ • w + e + (e - ‖w‖⁻¹ • w) = e + e by abel, h2e, ← norm_neg (e - ‖w‖⁻¹ • w),
    neg_sub] at h4
  linarith

/-- Uniform derivative bound of the chart on the cap. -/
theorem norm_fderiv_chartQ_le (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) (hσ : |σ| ≤ 1) (he : ‖e‖ = 1)
    (hc : ‖c‖ = 1) (hw : w ≠ 0) (hcap : ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2) :
    ‖fderiv ℝ (chartQ σ e b u₀ c) w‖ ≤ 1 + 10 / ‖w‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h32 := cap_add_norm_ge e w he hcap
  have hm' : ‖w‖⁻¹ • w + e ≠ 0 := norm_pos_iff.1 (by linarith)
  have hcont : ContinuousAt (fun x : Pos d => ‖‖x‖⁻¹ • x + e‖) w :=
    (((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw)).smul continuousAt_id).add
      continuousAt_const).norm
  have hev : ∀ᶠ x in 𝓝 w, 1 < ‖‖x‖⁻¹ • x + e‖ := hcont.eventually (lt_mem_nhds (by linarith))
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [hev] with x hx
  exact chartQ_sub_le σ e b u₀ c x w hσ hc hw hx.le hm'

end KineticRiesz.Impl.LaneU.Glog
