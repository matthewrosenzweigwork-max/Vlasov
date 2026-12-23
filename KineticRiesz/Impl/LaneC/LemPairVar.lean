module

public import KineticRiesz.Impl.LaneC.LemPairB2
public import KineticRiesz.Impl.LaneC.LemPairG
public import KineticRiesz.Impl.LaneC.LemPairAux
public import KineticRiesz.Frozen.LaneC.Sec2.WithVel

/-!
# lem:pair, row 8: variation of the pair path in the endpoint velocities, and the
pointwise difference bounds for `G_u` (l.1424-1446)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- Varying only the endpoint velocities by `δ`, positions move by at most `2(t-u)|δ|` and
velocities by at most `2|δ|` at time `u` (l.1366-1372 with `δX(t) = 0`). -/
theorem pairPath_vel_var {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t h : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    (zz : Phase d × Phase d) (vv vv' : Pos d × Pos d) {u : ℝ} (hu : u ∈ Icc u₀ t) :
    ‖posPair P (withVel zz vv') u - posPair P (withVel zz vv) u‖ ≤ 2 * (t - u) * ‖vv' - vv‖ ∧
    ‖velPair P (withVel zz vv') u - velPair P (withVel zz vv) u‖ ≤ 2 * ‖vv' - vv‖ := by
  set Λ : ℝ := (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) with hΛdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hΛ : 0 ≤ Λ := add_nonneg L.2 (mul_nonneg zero_le_two (mul_nonneg hc0 LR.2))
  set ζ := withVel zz vv
  set ζ' := withVel zz vv'
  have hd := pairPath_posvel hP ζ
  have hd' := pairPath_posvel hP ζ'
  have hX : ∀ s ∈ Icc u₀ t, HasDerivWithinAt (fun s => posPair P ζ' s - posPair P ζ s)
      (velPair P ζ' s - velPair P ζ s) (Icc u₀ t) s := fun s hs => (hd' s hs).1.sub (hd s hs).1
  have hV : ∀ s ∈ Icc u₀ t, HasDerivWithinAt (fun s => velPair P ζ' s - velPair P ζ s)
      (pairForce K χ f N R s (posPair P ζ' s) - pairForce K χ f N R s (posPair P ζ s))
      (Icc u₀ t) s := fun s hs => (hd' s hs).2.sub (hd s hs).2
  have hA : ∀ s ∈ Icc u₀ t, ‖pairForce K χ f N R s (posPair P ζ' s) -
      pairForce K χ f N R s (posPair P ζ s)‖ ≤ Λ * ‖posPair P ζ' s - posPair P ζ s‖ :=
    fun s hs => pairForce_lip (hF s hs) hKR hN _ _
  have hh0 : 0 ≤ h := (sub_nonneg.2 hut).trans hth
  have htu0 : 0 ≤ t - u := by linarith [hu.2]
  have htu : t - u ≤ h := by linarith [hu.1]
  have hsq : (t - u₀) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by linarith) hth 2
  have hsm : Λ * (t - u₀) ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hsq hΛ; linarith
  obtain ⟨v1, v2⟩ := variation_backward hΛ hut hX hV hA hsm u hu
  have hPt : P ζ t = ζ := (hP ζ).1
  have hPt' : P ζ' t = ζ' := (hP ζ').1
  have hXt : posPair P ζ' t - posPair P ζ t = 0 := by
    unfold posPair; rw [hPt, hPt']; simp [ζ, ζ', withVel]
  have hVt : velPair P ζ' t - velPair P ζ t = vv' - vv := by
    unfold velPair; rw [hPt, hPt']; rfl
  rw [hXt, hVt, norm_zero, zero_add] at v1 v2
  rw [sub_zero] at v1
  set δ := ‖vv' - vv‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  -- `Λ · 2(t-u₀)δ · (t-u) ≤ δ/16`
  have hkey : Λ * (2 * ((t - u₀) * δ)) * (t - u) ≤ δ / 16 := by
    have h1 : (t - u₀) * (t - u) ≤ h ^ 2 := by
      rw [sq]; exact mul_le_mul hth htu htu0 hh0
    have h2 : Λ * ((t - u₀) * (t - u)) ≤ 1 / 32 :=
      (mul_le_mul_of_nonneg_left h1 hΛ).trans hsmall
    have e : Λ * (2 * ((t - u₀) * δ)) * (t - u) = 2 * δ * (Λ * ((t - u₀) * (t - u))) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hδ0)
    linarith
  constructor
  · have hsplit : ‖posPair P ζ' u - posPair P ζ u‖ ≤
        ‖(u - t) • (vv' - vv)‖ + Λ * (2 * ((t - u₀) * δ)) * (t - u) ^ 2 := by
      have := norm_add_le ((u - t) • (vv' - vv))
        (posPair P ζ' u - posPair P ζ u - (u - t) • (vv' - vv))
      rw [add_sub_cancel] at this
      exact this.trans (add_le_add le_rfl v1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2]), neg_sub] at hsplit
    have e : Λ * (2 * ((t - u₀) * δ)) * (t - u) ^ 2 =
        (Λ * (2 * ((t - u₀) * δ)) * (t - u)) * (t - u) := by ring
    rw [e] at hsplit
    have h3 := mul_le_mul_of_nonneg_right hkey htu0
    have e2 : 2 * (t - u) * δ = (t - u) * δ + 16 * (δ / 16 * (t - u)) := by ring
    rw [e2]
    have : 0 ≤ δ / 16 * (t - u) := mul_nonneg (by positivity) htu0
    linarith
  · have hsplit : ‖velPair P ζ' u - velPair P ζ u‖ ≤
        ‖vv' - vv‖ + Λ * (2 * ((t - u₀) * δ)) * (t - u) := by
      have := norm_add_le (vv' - vv) (velPair P ζ' u - velPair P ζ u - (vv' - vv))
      rw [add_sub_cancel] at this
      exact this.trans (add_le_add le_rfl v2)
    linarith

/-- `K_r` is globally Lipschitz with constant `C r^{-2-s}` (smooth annulus cutoff of `K`). -/
theorem lipschitz_Kr (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hs : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      LipschitzWith (Real.toNNReal (C * r ^ (-(2 + s)))) (Kr K χ r) := by
  have hCK : 0 ≤ CK := by
    have hK0 := (hK 0 (Nat.zero_le _)).2
    let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    exact (norm_nonneg _).trans (hK0 e he.ge)
  have hχs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 2) (fun x hx => ?_)
    exact hχ.2.2.2.2 x (by simpa using hx)
  have hχd : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  obtain ⟨Mχ, hMχ⟩ := (hχd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hχs.fderiv (𝕜 := ℝ))
  have hMχ0 : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ 0)
  refine ⟨CK * (1 + 3 * Mχ) * 2 ^ (2 + s), by positivity, fun r hr hr2 => ?_⟩
  set R : ℝ := r / 2 with hRdef
  have hR : 0 < R := by positivity
  have hR1 : R ≤ 1 := by rw [hRdef]; linarith
  set c : Pos d → ℝ := fun y => χ (r⁻¹ • y) - χ ((2 / r) • y) with hc
  have hKr_eq : Kr K χ r = fun y => c y • K y := by
    funext y
    unfold Kr
    split_ifs with hy
    · simp [hc, hy]
    · rfl
  rw [hKr_eq]
  have hcd : ∀ y, HasFDerivAt c ((fderiv ℝ χ (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) -
      (fderiv ℝ χ ((2 / r) • y)).comp ((2 / r) • ContinuousLinearMap.id ℝ (Pos d))) y := by
    intro y
    have h1 : HasFDerivAt (fun y : Pos d => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) y :=
      (hasFDerivAt_id y).const_smul r⁻¹
    have h2 : HasFDerivAt (fun y : Pos d => (2 / r) • y)
        ((2 / r) • ContinuousLinearMap.id ℝ (Pos d)) y := (hasFDerivAt_id y).const_smul (2 / r)
    exact (((hχd.differentiable one_ne_zero) (r⁻¹ • y)).hasFDerivAt.comp y h1).sub
      (((hχd.differentiable one_ne_zero) ((2 / r) • y)).hasFDerivAt.comp y h2)
  have hzero : ∀ y : Pos d, ‖y‖ < R → c y = 0 := by
    intro y hy
    have h1 : χ (r⁻¹ • y) = 1 := hχ.2.2.2.1 _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr, mul_one]
      linarith)
    have h2 : χ ((2 / r) • y) = 1 := hχ.2.2.2.1 _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 / r)]
      rw [div_mul_eq_mul_div, div_lt_one hr]
      linarith)
    simp [hc, h1, h2]
  have hopen : IsOpen {y : Pos d | ‖y‖ < R} := isOpen_lt continuous_norm continuous_const
  have hev : ∀ y : Pos d, ‖y‖ < R → (fun y => c y • K y) =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [hopen.mem_nhds hy] with x hx
    rw [hzero x hx, zero_smul]
  have hKd : ∀ y : Pos d, y ≠ 0 → HasFDerivAt K (fderiv ℝ K y) y := by
    intro y hy
    have hopen0 : IsOpen ({0}ᶜ : Set (Pos d)) := isOpen_compl_singleton
    exact ((hKreg.contDiffAt (hopen0.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : Differentiable ℝ (fun y => c y • K y) := by
    intro y
    by_cases hy : ‖y‖ < R
    · exact ((differentiableAt_const (0 : Pos d)).congr_of_eventuallyEq (hev y hy))
    · have hy0 : y ≠ 0 := by
        intro h; apply hy; rw [h, norm_zero]; exact hR
      exact ((hcd y).smul (hKd y hy0)).differentiableAt
  refine lipschitzWith_of_nnnorm_fderiv_le hdiff (fun y => ?_)
  show ‖fderiv ℝ (fun y => c y • K y) y‖₊ ≤ _
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  have h2s : (0 : ℝ) < 2 ^ (2 + s) := by positivity
  have hrp : 0 ≤ r ^ (-(2 + s)) := by positivity
  by_cases hy : ‖y‖ < R
  · have h0 : fderiv ℝ (fun _ : Pos d => (0 : Pos d)) y = 0 := (hasFDerivAt_const 0 y).fderiv
    rw [(hev y hy).fderiv_eq, h0, norm_zero]
    positivity
  · push Not at hy
    have hy0 : y ≠ 0 := by
      intro h; rw [h, norm_zero] at hy; linarith
    have hfd : HasFDerivAt (fun y => c y • K y) (c y • fderiv ℝ K y +
        ((fderiv ℝ χ (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) -
          (fderiv ℝ χ ((2 / r) • y)).comp
            ((2 / r) • ContinuousLinearMap.id ℝ (Pos d))).smulRight (K y)) y :=
      (hcd y).smul (hKd y hy0)
    rw [hfd.fderiv]
    have hcy : |c y| ≤ 1 := by
      have h1 := radialCutoff_mem_Icc hχ (r⁻¹ • y)
      have h2 := radialCutoff_mem_Icc hχ ((2 / r) • y)
      rw [abs_le]; constructor <;> simp only [hc] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hK0 := kernel_norm_le_of_ge hd hs hK 0 (by norm_num) hR hR1 hy
    have hK1 := kernel_norm_le_of_ge hd hs hK 1 (by norm_num) hR hR1 hy
    rw [norm_iteratedFDeriv_zero] at hK0
    rw [norm_iteratedFDeriv_one] at hK1
    have hsm : ∀ a : ℝ, 0 < a → ‖(fderiv ℝ χ (a • y)).comp (a • ContinuousLinearMap.id ℝ (Pos d))‖ ≤
        Mχ * a := by
      intro a ha
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul (hMχ _) ?_ (norm_nonneg _) hMχ0
      refine (norm_smul_le a (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le
    have hc' : ‖(fderiv ℝ χ (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) -
        (fderiv ℝ χ ((2 / r) • y)).comp ((2 / r) • ContinuousLinearMap.id ℝ (Pos d))‖ ≤
        Mχ * (3 * R⁻¹) := by
      refine (norm_sub_le _ _).trans ?_
      have e1 : r⁻¹ = R⁻¹ / 2 := by rw [hRdef]; field_simp
      have e2 : 2 / r = R⁻¹ := by rw [hRdef]; field_simp
      have hR' : 0 < R⁻¹ := inv_pos.2 hR
      calc _ ≤ Mχ * r⁻¹ + Mχ * (2 / r) := add_le_add (hsm _ (inv_pos.2 hr)) (hsm _ (by positivity))
        _ = Mχ * (R⁻¹ / 2 + R⁻¹) := by rw [e1, e2]; ring
        _ ≤ Mχ * (3 * R⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hMχ0
    have hpow : R⁻¹ * R ^ (-(1 + s + ((0 : ℕ) : ℝ))) = R ^ (-(2 + s)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR]; congr 1; push_cast; ring
    have hpow1 : R ^ (-(1 + s + ((1 : ℕ) : ℝ))) = R ^ (-(2 + s)) := by
      congr 1; push_cast; ring
    rw [hpow1] at hK1
    have hRr : R ^ (-(2 + s)) = 2 ^ (2 + s) * r ^ (-(2 + s)) := by
      rw [hRdef, Real.div_rpow hr.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm]
    calc ‖c y • fderiv ℝ K y + ((fderiv ℝ χ (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) -
            (fderiv ℝ χ ((2 / r) • y)).comp
              ((2 / r) • ContinuousLinearMap.id ℝ (Pos d))).smulRight (K y)‖
        ≤ |c y| * ‖fderiv ℝ K y‖ + (Mχ * (3 * R⁻¹)) * ‖K y‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
      _ ≤ 1 * (CK * R ^ (-(2 + s))) + (Mχ * (3 * R⁻¹)) * (CK * R ^ (-(1 + s + ((0 : ℕ) : ℝ)))) := by
          gcongr
      _ = CK * (1 + 3 * Mχ) * R ^ (-(2 + s)) := by
          rw [← hpow]; ring
      _ = _ := by rw [hRr]; ring

/-- Derivative data of the radial cutoff: bounded derivative, vanishing for `|x| > 2`. -/
theorem chi_data {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ M) ∧
      ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0 := by
  have hχs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 2) (fun x hx => ?_)
    exact hχ.2.2.2.2 x (by simpa using hx)
  have hχd : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (hχd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hχs.fderiv (𝕜 := ℝ))
  refine ⟨M, (norm_nonneg _).trans (hM 0),
    fun x => ((hχd.differentiable one_ne_zero) x).hasFDerivAt, hM, fun x hx => ?_⟩
  have hopen : IsOpen {y : Pos d | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hχ.2.2.2.2 y hy
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_const 0 x).fderiv

theorem chi_sub_le_one {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (x y : Pos d) :
    |χ x - χ y| ≤ 1 := by
  have h1 := radialCutoff_mem_Icc hχ x
  have h2 := radialCutoff_mem_Icc hχ y
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Changing the scale of the velocity cutoff: `|χ(c'W) - χ(cW)| ≤ C |c' - c| / c`. -/
theorem chi_diff_scale {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2 : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0) (W : Pos d) {c c' : ℝ} (hc : 0 < c) :
    |χ (c' • W) - χ (c • W)| ≤ max (4 * M) 2 * (|c' - c| / c) := by
  have hq : 0 ≤ |c' - c| / c := div_nonneg (abs_nonneg _) hc.le
  by_cases hbig : c / 2 ≤ |c' - c|
  · refine (chi_sub_le_one hχ _ _).trans ?_
    have h1 : 1 ≤ 2 * (|c' - c| / c) := by
      rw [le_div_iff₀' hc] at *
      rw [mul_div_assoc', le_div_iff₀ hc]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  · push Not at hbig
    have hcs : c ∈ Ici (c / 2) := by simp only [mem_Ici]; linarith
    have hc's : c' ∈ Ici (c / 2) := by
      simp only [mem_Ici]
      have := neg_abs_le (c' - c); linarith
    have hder : ∀ τ ∈ Ici (c / 2), HasDerivWithinAt (fun τ : ℝ => χ (τ • W))
        (fderiv ℝ χ (τ • W) ((1 : ℝ) • W)) (Ici (c / 2)) τ := fun τ _ =>
      ((hd (τ • W)).comp_hasDerivAt τ ((hasDerivAt_id τ).smul_const W)).hasDerivWithinAt
    have hbd : ∀ τ ∈ Ici (c / 2), ‖fderiv ℝ χ (τ • W) ((1 : ℝ) • W)‖ ≤ 4 * M / c := by
      intro τ hτ
      have hτ0 : 0 < τ := by simp only [mem_Ici] at hτ; linarith
      rw [one_smul]
      by_cases hx : 2 < ‖τ • W‖
      · rw [h2 _ hx]; simp only [ContinuousLinearMap.zero_apply, norm_zero]; positivity
      · push Not at hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0] at hx
        have hW : ‖W‖ ≤ 4 / c := by
          have : ‖W‖ ≤ 2 / τ := by rw [le_div_iff₀ hτ0]; linarith
          refine this.trans ?_
          rw [div_le_div_iff₀ hτ0 hc]; simp only [mem_Ici] at hτ; linarith
        calc ‖fderiv ℝ χ (τ • W) W‖ ≤ M * ‖W‖ := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
          _ ≤ M * (4 / c) := mul_le_mul_of_nonneg_left hW hM0
          _ = 4 * M / c := by ring
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Ici _) hcs hc's
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
    refine key.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq))

/-- Moving the relative velocity inside the velocity cutoff: `|χ(cW') - χ(cW)| ≤ C |W' - W|/|W|`. -/
theorem chi_diff_vec {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2 : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0) {c : ℝ} (hc : 0 < c) {W W' : Pos d}
    (hW : W ≠ 0) :
    |χ (c • W') - χ (c • W)| ≤ max (4 * M) 2 * (‖W' - W‖ / ‖W‖) := by
  have hWp : 0 < ‖W‖ := norm_pos_iff.2 hW
  have hq : 0 ≤ ‖W' - W‖ / ‖W‖ := div_nonneg (norm_nonneg _) hWp.le
  by_cases hbig : ‖W‖ / 2 ≤ ‖W' - W‖
  · refine (chi_sub_le_one hχ _ _).trans ?_
    have h1 : 1 ≤ 2 * (‖W' - W‖ / ‖W‖) := by
      rw [mul_div_assoc', le_div_iff₀ hWp]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  · push Not at hbig
    set B := ball W (‖W‖ / 2) with hB
    have hWs : W ∈ B := mem_ball_self (by positivity)
    have hW's : W' ∈ B := by rw [hB, mem_ball, dist_eq_norm]; exact hbig
    have hder : ∀ X ∈ B, HasFDerivWithinAt (fun X : Pos d => χ (c • X))
        ((fderiv ℝ χ (c • X)).comp (c • ContinuousLinearMap.id ℝ (Pos d))) B X := fun X _ =>
      ((hd (c • X)).comp X ((hasFDerivAt_id X).const_smul c)).hasFDerivWithinAt
    have hbd : ∀ X ∈ B, ‖(fderiv ℝ χ (c • X)).comp (c • ContinuousLinearMap.id ℝ (Pos d))‖ ≤
        4 * M / ‖W‖ := by
      intro X hX
      have hXW : ‖W‖ / 2 < ‖X‖ := by
        rw [hB, mem_ball, dist_eq_norm] at hX
        have := norm_sub_norm_le W X
        rw [norm_sub_rev] at hX; linarith
      have hX0 : 0 < ‖X‖ := by linarith
      have hcomp : ‖(fderiv ℝ χ (c • X)).comp (c • ContinuousLinearMap.id ℝ (Pos d))‖ ≤
          ‖fderiv ℝ χ (c • X)‖ * c := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (norm_smul_le c (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
        rw [Real.norm_eq_abs, abs_of_pos hc]
        exact mul_le_of_le_one_right hc.le ContinuousLinearMap.norm_id_le
      refine hcomp.trans ?_
      by_cases hx : 2 < ‖c • X‖
      · rw [h2 _ hx, norm_zero, zero_mul]; positivity
      · push Not at hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hx
        have hcW : c ≤ 4 / ‖W‖ := by
          have : c ≤ 2 / ‖X‖ := by rw [le_div_iff₀ hX0]; linarith
          refine this.trans ?_
          rw [div_le_div_iff₀ hX0 hWp]; linarith
        calc ‖fderiv ℝ χ (c • X)‖ * c ≤ M * (4 / ‖W‖) := mul_le_mul (hM _) hcW hc.le hM0
          _ = 4 * M / ‖W‖ := by ring
    have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd (convex_ball _ _)
      hWs hW's
    rw [Real.norm_eq_abs] at key
    refine key.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq))

/-- The crude (global Lipschitz) version. -/
theorem chi_diff_vec_crude {χ : Pos d → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M) {c : ℝ}
    (hc : 0 ≤ c) (W W' : Pos d) :
    |χ (c • W') - χ (c • W)| ≤ M * (c * ‖W' - W‖) := by
  have hL : LipschitzWith (Real.toNNReal M) χ :=
    lipschitzWith_of_nnnorm_fderiv_le (fun x => (hd x).differentiableAt) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM0]; exact hM x
  have := hL.dist_le_mul (c • W') (c • W)
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM0, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hc] at this
  exact this

/-- Three-term splitting of the difference of `G = ⟨A, S⟩ φ` with `0 ≤ φ ≤ 1`. -/
theorem inner_mul_sub_le {A A' S S' : Pos d} {φ φ' : ℝ} (hφ' : |φ'| ≤ 1) :
    |inner ℝ A' S' * φ' - inner ℝ A S * φ| ≤
      ‖A' - A‖ * ‖S'‖ + ‖A‖ * ‖S' - S‖ + ‖A‖ * ‖S‖ * |φ' - φ| := by
  have e : inner ℝ A' S' * φ' - inner ℝ A S * φ =
      inner ℝ (A' - A) S' * φ' + inner ℝ A (S' - S) * φ' + inner ℝ A S * (φ' - φ) := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) hφ' (abs_nonneg _)
      (by positivity)).trans (le_of_eq (mul_one _))
  · rw [abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) hφ' (abs_nonneg _)
      (by positivity)).trans (le_of_eq (mul_one _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)

theorem cutoffFactor_abs_le {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (cutoff : Bool) (x : Pos d) :
    |(if cutoff then 1 - χ x else 1)| ≤ 1 := by
  have h := radialCutoff_mem_Icc hχ x
  cases cutoff
  · simp
  · simp only [if_true]; rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- `|G_u(z₁',z₂') - G_u(z₁,z₂)|` split into the kernel, score and cutoff variations. -/
theorem pairG_sub_le {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ)
    (r b lam : ℝ) (cutoff : Bool) (g a : Phase d → ℝ) (z₁ z₂ z₁' z₂' : Phase d) :
    |pairG K χ ψ r b lam cutoff g a z₁' z₂' - pairG K χ ψ r b lam cutoff g a z₁ z₂| ≤
      ‖Kr K χ r (z₁'.1 - z₂'.1) - Kr K χ r (z₁.1 - z₂.1)‖ * ‖ψ (a z₁' / b) • velScore g z₁'‖ +
      ‖Kr K χ r (z₁.1 - z₂.1)‖ *
        ‖ψ (a z₁' / b) • velScore g z₁' - ψ (a z₁ / b) • velScore g z₁‖ +
      ‖Kr K χ r (z₁.1 - z₂.1)‖ * ‖ψ (a z₁ / b) • velScore g z₁‖ *
        |(if cutoff then 1 - χ ((lam * (a z₁' + b)⁻¹)⁻¹ • (z₁'.2 - z₂'.2)) else 1) -
          (if cutoff then 1 - χ ((lam * (a z₁ + b)⁻¹)⁻¹ • (z₁.2 - z₂.2)) else 1)| := by
  unfold pairG
  exact inner_mul_sub_le (cutoffFactor_abs_le hχ cutoff _)

/-- The cutoff variation, fine form: `≤ C (|a' - a|/(a + b) + |W' - W|/|W|)`. -/
theorem cutoff_sub_le_fine {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2 : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0) {lam b α α' : ℝ} (hlam : 0 < lam)
    (hb : 0 < b) (hα : 0 ≤ α) (cutoff : Bool) {W W' : Pos d} (hW : W ≠ 0) :
    |(if cutoff then 1 - χ ((lam * (α' + b)⁻¹)⁻¹ • W') else 1) -
        (if cutoff then 1 - χ ((lam * (α + b)⁻¹)⁻¹ • W) else 1)| ≤
      max (4 * M) 2 * (|α' - α| / (α + b) + ‖W' - W‖ / ‖W‖) := by
  have hK0 : 0 ≤ max (4 * M) 2 := le_max_of_le_right zero_le_two
  have hq : 0 ≤ |α' - α| / (α + b) + ‖W' - W‖ / ‖W‖ := by positivity
  cases cutoff
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]; positivity
  simp only [if_true]
  have hc : (lam * (α + b)⁻¹)⁻¹ = (α + b) / lam := by rw [mul_inv, inv_inv]; ring
  have hc' : (lam * (α' + b)⁻¹)⁻¹ = (α' + b) / lam := by rw [mul_inv, inv_inv]; ring
  rw [hc, hc']
  have hcpos : 0 < (α + b) / lam := div_pos (by linarith) hlam
  have h1 := chi_diff_scale hχ hM0 hd hM h2 W' (c' := (α' + b) / lam) hcpos
  have h3 := chi_diff_vec hχ hM0 hd hM h2 hcpos (W' := W') hW
  have hrat : |(α' + b) / lam - (α + b) / lam| / ((α + b) / lam) = |α' - α| / (α + b) := by
    rw [← sub_div, abs_div, abs_of_pos hlam, div_div_div_cancel_right₀ hlam.ne']
    congr 2; ring
  rw [hrat] at h1
  have e : 1 - χ (((α' + b) / lam) • W') - (1 - χ (((α + b) / lam) • W)) =
      -((χ (((α' + b) / lam) • W') - χ (((α + b) / lam) • W')) +
        (χ (((α + b) / lam) • W') - χ (((α + b) / lam) • W))) := by ring
  rw [e, abs_neg, mul_add]
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

/-- The cutoff variation, crude form: `≤ C |a' - a|/(a + b) + M ((a + b)/λ) |W' - W|`. -/
theorem cutoff_sub_le_crude {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2 : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0) {lam b α α' : ℝ} (hlam : 0 < lam)
    (hb : 0 < b) (hα : 0 ≤ α) (cutoff : Bool) (W W' : Pos d) :
    |(if cutoff then 1 - χ ((lam * (α' + b)⁻¹)⁻¹ • W') else 1) -
        (if cutoff then 1 - χ ((lam * (α + b)⁻¹)⁻¹ • W) else 1)| ≤
      max (4 * M) 2 * (|α' - α| / (α + b)) + M * ((α + b) / lam * ‖W' - W‖) := by
  have hK0 : 0 ≤ max (4 * M) 2 := le_max_of_le_right zero_le_two
  cases cutoff
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
    have : 0 ≤ (α + b) / lam := div_nonneg (by linarith) hlam.le
    positivity
  simp only [if_true]
  have hc : (lam * (α + b)⁻¹)⁻¹ = (α + b) / lam := by rw [mul_inv, inv_inv]; ring
  have hc' : (lam * (α' + b)⁻¹)⁻¹ = (α' + b) / lam := by rw [mul_inv, inv_inv]; ring
  rw [hc, hc']
  have hcpos : 0 < (α + b) / lam := div_pos (by linarith) hlam
  have h1 := chi_diff_scale hχ hM0 hd hM h2 W' (c' := (α' + b) / lam) hcpos
  have h3 := chi_diff_vec_crude hM0 hd hM hcpos.le W W'
  have hrat : |(α' + b) / lam - (α + b) / lam| / ((α + b) / lam) = |α' - α| / (α + b) := by
    rw [← sub_div, abs_div, abs_of_pos hlam, div_div_div_cancel_right₀ hlam.ne']
    congr 2; ring
  rw [hrat] at h1
  have e : 1 - χ (((α' + b) / lam) • W') - (1 - χ (((α + b) / lam) • W)) =
      -((χ (((α' + b) / lam) • W') - χ (((α + b) / lam) • W')) +
        (χ (((α + b) / lam) • W') - χ (((α + b) / lam) • W))) := by ring
  rw [e, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

theorem pairG_eq_zero_of_far {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b lam : ℝ}
    {cutoff : Bool} {g a : Phase d → ℝ} (hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0)
    {z₁ z₂ : Phase d} (hy : 2 * r < ‖z₁.1 - z₂.1‖) :
    pairG K χ ψ r b lam cutoff g a z₁ z₂ = 0 := by
  unfold pairG; rw [hKr0 _ hy, inner_zero_left, zero_mul]

theorem Kr_eq_zero_of_far {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r : ℝ}
    (hr : 0 < r) (y : Pos d) (hy : 2 * r < ‖y‖) : Kr K χ r y = 0 := by
  unfold Kr
  split_ifs with h0
  · rfl
  have h1 : χ (r⁻¹ • y) = 0 := hχ.2.2.2.2 _ (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← div_eq_inv_mul, lt_div_iff₀ hr]
    linarith)
  have h2 : χ ((2 / r) • y) = 0 := hχ.2.2.2.2 _ (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 / r),
      div_mul_eq_mul_div, lt_div_iff₀ hr]
    nlinarith [norm_nonneg y])
  rw [h1, h2, sub_zero, zero_smul]

/-- Pointwise variation of `G_u` (fine form): for endpoint displacements of size `2δ`, relative
position displacement `4τδ ≤ r` and relative velocity displacement `4δ`, with `2δ ≤ b`. -/
theorem pairG_diff_pt {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b lam : ℝ}
    {cutoff : Bool} {g a : Phase d → ℝ} (hχ : IsRadialCutoff χ) {M Kmax Lr CS C La : ℝ}
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0)
    (hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0) (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kmax)
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lr * ‖y' - y‖) (hLr0 : 0 ≤ Lr)
    (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La) (hb : 0 < b) (hlam : 0 < lam)
    (ha0 : ∀ z, 0 ≤ a z) (haL : ∀ z z', |a z' - a z| ≤ La * ‖z' - z‖)
    (hS : ∀ z, ‖ψ (a z / b) • velScore g z‖ ≤ CS * (a z + b)⁻¹)
    (hSl : ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a z' / b) • velScore g z' - ψ (a z / b) • velScore g z‖ ≤
        C * (a z + b)⁻¹ ^ 2 * ‖z' - z‖)
    {Q Q' : Phase d × Phase d} {δ τ : ℝ} (hδ0 : 0 ≤ δ) (hτ0 : 0 ≤ τ)
    (hQ1 : ‖Q'.1 - Q.1‖ ≤ 2 * δ)
    (hY : ‖(Q'.1.1 - Q'.2.1) - (Q.1.1 - Q.2.1)‖ ≤ 4 * τ * δ)
    (hWd : ‖(Q'.1.2 - Q'.2.2) - (Q.1.2 - Q.2.2)‖ ≤ 4 * δ) (hδb : 2 * δ ≤ b)
    (hδr : 4 * τ * δ ≤ r) (hW : Q.1.2 - Q.2.2 ≠ 0) :
    |pairG K χ ψ r b lam cutoff g a Q'.1 Q'.2 - pairG K χ ψ r b lam cutoff g a Q.1 Q.2| ≤
      δ * (closedBall (0 : Pos d) (3 * r)).indicator 1 (Q.1.1 - Q.2.1) *
        ((a Q.1 + b)⁻¹ * (4 * (CS + C) * Lr * τ +
          (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (a Q.1 + b)⁻¹ +
          4 * max (4 * M) 2 * CS * Kmax / ‖Q.1.2 - Q.2.2‖)) := by
  set Sg : ℝ := (a Q.1 + b)⁻¹ with hSgdef
  have hab : 0 < a Q.1 + b := by linarith [ha0 Q.1]
  have hSg0 : 0 < Sg := inv_pos.2 hab
  have hSgab : Sg * (a Q.1 + b) = 1 := inv_mul_cancel₀ hab.ne'
  have hK1 : 0 ≤ max (4 * M) 2 := le_max_of_le_right zero_le_two
  have hKm0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax 0)
  have hWp : 0 < ‖Q.1.2 - Q.2.2‖ := norm_pos_iff.2 hW
  by_cases hY3 : ‖Q.1.1 - Q.2.1‖ ≤ 3 * r
  swap
  · push Not at hY3
    have hfar : 2 * r < ‖Q.1.1 - Q.2.1‖ := by linarith [(norm_nonneg _).trans hY, hδr]
    have hfar' : 2 * r < ‖Q'.1.1 - Q'.2.1‖ := by
      have := norm_sub_norm_le (Q.1.1 - Q.2.1) ((Q.1.1 - Q.2.1) - (Q'.1.1 - Q'.2.1))
      rw [sub_sub_cancel] at this
      rw [norm_sub_rev] at hY
      linarith
    rw [pairG_eq_zero_of_far hKr0 hfar, pairG_eq_zero_of_far hKr0 hfar', sub_zero, abs_zero]
    rw [indicator_of_notMem (by simpa [mem_closedBall, dist_zero_right] using hY3), mul_zero,
      zero_mul]
  rw [indicator_of_mem (by simpa [mem_closedBall, dist_zero_right] using hY3), Pi.one_apply,
    mul_one]
  have hdz : ‖Q'.1 - Q.1‖ ≤ b := hQ1.trans hδb
  have hSd := hSl Q.1 Q'.1 hdz
  have hSQ := hS Q.1
  have hS' : ‖ψ (a Q'.1 / b) • velScore g Q'.1‖ ≤ (CS + C) * Sg := by
    have h1 : C * Sg ^ 2 * ‖Q'.1 - Q.1‖ ≤ C * Sg := by
      have h2 : Sg * ‖Q'.1 - Q.1‖ ≤ 1 := by
        calc Sg * ‖Q'.1 - Q.1‖ ≤ Sg * (a Q.1 + b) :=
              mul_le_mul_of_nonneg_left (hdz.trans (by linarith [ha0 Q.1])) hSg0.le
          _ = 1 := hSgab
      calc C * Sg ^ 2 * ‖Q'.1 - Q.1‖ = C * Sg * (Sg * ‖Q'.1 - Q.1‖) := by ring
        _ ≤ C * Sg * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hSg0.le)
        _ = C * Sg := mul_one _
    have := norm_le_insert' (ψ (a Q'.1 / b) • velScore g Q'.1) (ψ (a Q.1 / b) • velScore g Q.1)
    calc _ ≤ ‖ψ (a Q.1 / b) • velScore g Q.1‖ +
          ‖ψ (a Q'.1 / b) • velScore g Q'.1 - ψ (a Q.1 / b) • velScore g Q.1‖ := this
      _ ≤ CS * Sg + C * Sg := add_le_add hSQ (hSd.trans h1)
      _ = (CS + C) * Sg := by ring
  have hcut := cutoff_sub_le_fine (α' := a Q'.1) hχ hM0 hdχ hMχ h2χ hlam hb (ha0 Q.1) cutoff
    (W' := Q'.1.2 - Q'.2.2) hW
  have haQ : |a Q'.1 - a Q.1| / (a Q.1 + b) ≤ La * (2 * δ) * Sg := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((haL _ _).trans
      (mul_le_mul_of_nonneg_left hQ1 hLa0)) hSg0.le
  have hWq : ‖(Q'.1.2 - Q'.2.2) - (Q.1.2 - Q.2.2)‖ / ‖Q.1.2 - Q.2.2‖ ≤
      4 * δ / ‖Q.1.2 - Q.2.2‖ := div_le_div_of_nonneg_right hWd hWp.le
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_left (add_le_add haQ hWq) hK1)
  refine (pairG_sub_le hχ ψ r b lam cutoff g a Q.1 Q.2 Q'.1 Q'.2).trans ?_
  have t1 : ‖Kr K χ r (Q'.1.1 - Q'.2.1) - Kr K χ r (Q.1.1 - Q.2.1)‖ *
      ‖ψ (a Q'.1 / b) • velScore g Q'.1‖ ≤ (Lr * (4 * τ * δ)) * ((CS + C) * Sg) :=
    mul_le_mul ((hLr _ _).trans (mul_le_mul_of_nonneg_left hY hLr0)) hS' (norm_nonneg _)
      (mul_nonneg hLr0 (by positivity))
  have t2 : ‖Kr K χ r (Q.1.1 - Q.2.1)‖ *
      ‖ψ (a Q'.1 / b) • velScore g Q'.1 - ψ (a Q.1 / b) • velScore g Q.1‖ ≤
      Kmax * (C * Sg ^ 2 * (2 * δ)) :=
    mul_le_mul (hKmax _) (hSd.trans (mul_le_mul_of_nonneg_left hQ1 (by positivity)))
      (norm_nonneg _) hKm0
  have t3 : ‖Kr K χ r (Q.1.1 - Q.2.1)‖ * ‖ψ (a Q.1 / b) • velScore g Q.1‖ *
      |(if cutoff then 1 - χ ((lam * (a Q'.1 + b)⁻¹)⁻¹ • (Q'.1.2 - Q'.2.2)) else 1) -
        (if cutoff then 1 - χ ((lam * (a Q.1 + b)⁻¹)⁻¹ • (Q.1.2 - Q.2.2)) else 1)| ≤
      Kmax * (CS * Sg) * (max (4 * M) 2 * (La * (2 * δ) * Sg + 4 * δ / ‖Q.1.2 - Q.2.2‖)) :=
    mul_le_mul (mul_le_mul (hKmax _) hSQ (norm_nonneg _) hKm0) hcut' (abs_nonneg _)
      (mul_nonneg hKm0 (mul_nonneg hCS hSg0.le))
  refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
  field_simp
  ring

/-- Pointwise variation of `G_u`, crude form (no `1/|W|`), for the local Lipschitz property. -/
theorem pairG_diff_pt_crude {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b lam : ℝ}
    {cutoff : Bool} {g a : Phase d → ℝ} (hχ : IsRadialCutoff χ) {M Kmax Lr CS C La : ℝ}
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0) (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kmax)
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lr * ‖y' - y‖) (hLr0 : 0 ≤ Lr)
    (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La) (hb : 0 < b) (hlam : 0 < lam)
    (ha0 : ∀ z, 0 ≤ a z) (haL : ∀ z z', |a z' - a z| ≤ La * ‖z' - z‖)
    (hS : ∀ z, ‖ψ (a z / b) • velScore g z‖ ≤ CS * (a z + b)⁻¹)
    (hSl : ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a z' / b) • velScore g z' - ψ (a z / b) • velScore g z‖ ≤
        C * (a z + b)⁻¹ ^ 2 * ‖z' - z‖)
    {Q Q' : Phase d × Phase d} {δ τ : ℝ} (hδ0 : 0 ≤ δ) (hτ0 : 0 ≤ τ)
    (hQ1 : ‖Q'.1 - Q.1‖ ≤ 2 * δ)
    (hY : ‖(Q'.1.1 - Q'.2.1) - (Q.1.1 - Q.2.1)‖ ≤ 4 * τ * δ)
    (hWd : ‖(Q'.1.2 - Q'.2.2) - (Q.1.2 - Q.2.2)‖ ≤ 4 * δ) (hδb : 2 * δ ≤ b) :
    |pairG K χ ψ r b lam cutoff g a Q'.1 Q'.2 - pairG K χ ψ r b lam cutoff g a Q.1 Q.2| ≤
      δ * ((a Q.1 + b)⁻¹ * (4 * (CS + C) * Lr * τ +
          (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (a Q.1 + b)⁻¹ +
          4 * CS * Kmax * M * ((a Q.1 + b) / lam))) := by
  set Sg : ℝ := (a Q.1 + b)⁻¹ with hSgdef
  have hab : 0 < a Q.1 + b := by linarith [ha0 Q.1]
  have hSg0 : 0 < Sg := inv_pos.2 hab
  have hSgab : Sg * (a Q.1 + b) = 1 := inv_mul_cancel₀ hab.ne'
  have hK1 : 0 ≤ max (4 * M) 2 := le_max_of_le_right zero_le_two
  have hKm0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax 0)
  have hdz : ‖Q'.1 - Q.1‖ ≤ b := hQ1.trans hδb
  have hSd := hSl Q.1 Q'.1 hdz
  have hSQ := hS Q.1
  have hS' : ‖ψ (a Q'.1 / b) • velScore g Q'.1‖ ≤ (CS + C) * Sg := by
    have h1 : C * Sg ^ 2 * ‖Q'.1 - Q.1‖ ≤ C * Sg := by
      have h2 : Sg * ‖Q'.1 - Q.1‖ ≤ 1 := by
        calc Sg * ‖Q'.1 - Q.1‖ ≤ Sg * (a Q.1 + b) :=
              mul_le_mul_of_nonneg_left (hdz.trans (by linarith [ha0 Q.1])) hSg0.le
          _ = 1 := hSgab
      calc C * Sg ^ 2 * ‖Q'.1 - Q.1‖ = C * Sg * (Sg * ‖Q'.1 - Q.1‖) := by ring
        _ ≤ C * Sg * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hSg0.le)
        _ = C * Sg := mul_one _
    have := norm_le_insert' (ψ (a Q'.1 / b) • velScore g Q'.1) (ψ (a Q.1 / b) • velScore g Q.1)
    calc _ ≤ ‖ψ (a Q.1 / b) • velScore g Q.1‖ +
          ‖ψ (a Q'.1 / b) • velScore g Q'.1 - ψ (a Q.1 / b) • velScore g Q.1‖ := this
      _ ≤ CS * Sg + C * Sg := add_le_add hSQ (hSd.trans h1)
      _ = (CS + C) * Sg := by ring
  have hcut := cutoff_sub_le_crude (α' := a Q'.1) hχ hM0 hdχ hMχ h2χ hlam hb (ha0 Q.1) cutoff
    (Q.1.2 - Q.2.2) (Q'.1.2 - Q'.2.2)
  have haQ : |a Q'.1 - a Q.1| / (a Q.1 + b) ≤ La * (2 * δ) * Sg := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((haL _ _).trans
      (mul_le_mul_of_nonneg_left hQ1 hLa0)) hSg0.le
  have hc0 : 0 ≤ (a Q.1 + b) / lam := div_nonneg hab.le hlam.le
  have hcut' := hcut.trans (add_le_add (mul_le_mul_of_nonneg_left haQ hK1)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWd hc0) hM0))
  refine (pairG_sub_le hχ ψ r b lam cutoff g a Q.1 Q.2 Q'.1 Q'.2).trans ?_
  have t1 : ‖Kr K χ r (Q'.1.1 - Q'.2.1) - Kr K χ r (Q.1.1 - Q.2.1)‖ *
      ‖ψ (a Q'.1 / b) • velScore g Q'.1‖ ≤ (Lr * (4 * τ * δ)) * ((CS + C) * Sg) :=
    mul_le_mul ((hLr _ _).trans (mul_le_mul_of_nonneg_left hY hLr0)) hS' (norm_nonneg _)
      (mul_nonneg hLr0 (by positivity))
  have t2 : ‖Kr K χ r (Q.1.1 - Q.2.1)‖ *
      ‖ψ (a Q'.1 / b) • velScore g Q'.1 - ψ (a Q.1 / b) • velScore g Q.1‖ ≤
      Kmax * (C * Sg ^ 2 * (2 * δ)) :=
    mul_le_mul (hKmax _) (hSd.trans (mul_le_mul_of_nonneg_left hQ1 (by positivity)))
      (norm_nonneg _) hKm0
  have t3 : ‖Kr K χ r (Q.1.1 - Q.2.1)‖ * ‖ψ (a Q.1 / b) • velScore g Q.1‖ *
      |(if cutoff then 1 - χ ((lam * (a Q'.1 + b)⁻¹)⁻¹ • (Q'.1.2 - Q'.2.2)) else 1) -
        (if cutoff then 1 - χ ((lam * (a Q.1 + b)⁻¹)⁻¹ • (Q.1.2 - Q.2.2)) else 1)| ≤
      Kmax * (CS * Sg) * (max (4 * M) 2 * (La * (2 * δ) * Sg) +
        M * ((a Q.1 + b) / lam * (4 * δ))) :=
    mul_le_mul (mul_le_mul (hKmax _) hSQ (norm_nonneg _) hKm0) hcut' (abs_nonneg _)
      (mul_nonneg hKm0 (mul_nonneg hCS hSg0.le))
  refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
  ring

end KineticRiesz.Impl.LaneC.LemPairAux
