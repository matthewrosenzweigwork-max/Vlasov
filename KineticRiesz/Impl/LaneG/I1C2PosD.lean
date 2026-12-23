module

public import KineticRiesz.Impl.LaneG.I1C2TailD

/-!
# I1-C2, node C2-7 (part 9): the time integration route for line 4 of (e) (lane F)

Source l.5965-5966 (PRD-66 route R4): `d/dt ∂_p y(t) = ∂_p y'(t)`, i.e. in the planar profile
`d/dt lposD1 = lvelD1` (with `u = u₀ + t√κ/r`, `du/dt = √κ/r`). Integrating from `0` and splitting the
time interval at `s₀` gives the averaging estimate `avg_deriv_le`, which turns the `(e3)` limit of
`lvelD1` on `[s₀, t]` plus a crude bound on `[0, s₀]` into the `(e4)` limit of `t⁻¹ lposD1`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

/-- `d/dt lposD1 = lvelD1`. -/
theorem hasDerivAt_lposD1_t {b κ u₀ p : ℝ} {Y Y' : ℝ → ℂ} (hY : PairAngle.IsLogPair 1 1 b Y Y')
    (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (fun t => lposD1 Y Y' κ u₀ t p) (lvelD1 Y κ u₀ t p) t := by
  have hu := hasDerivAt_lu_t κ u₀ p t
  have hm := (hu.sub_const u₀).ofReal_comp
  have h1 := (hY.ddz (lu κ u₀ t p)).scomp t hu
  have h2 := (hY.dz (lu κ u₀ t p)).scomp t hu
  have h := ((hm.mul h1).sub h2).const_mul (((p / κ * lr κ p : ℝ)) : ℂ)
  refine h.congr_deriv ?_
  have hr : ((lr κ p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lr_pos κ p).ne'
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hs : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  rw [lvelD1, Complex.real_smul, Complex.real_smul, logField]
  simp only [Function.comp_apply]
  push_cast
  rw [show (κ : ℂ) = ((Real.sqrt κ * Real.sqrt κ : ℝ) : ℂ) by rw [hs]]
  push_cast
  field_simp
  ring

/-- Averaging estimate (forward): if `g' → e` within `ε` on `[s₀, t]` and `‖g'‖ ≤ M` on `[0, s₀]`, then
`‖t⁻¹ g(t) - e‖ ≤ t⁻¹‖g 0‖ + s₀ (M + ‖e‖)/t + ε`. -/
theorem avg_deriv_le {g g' : ℝ → ℂ} {e : ℂ} {s₀ t M ε : ℝ} (hs₀ : 0 ≤ s₀) (hst : s₀ ≤ t)
    (ht : 0 < t) (hg : ∀ s, HasDerivAt g (g' s) s) (hM : ∀ s ∈ Icc 0 s₀, ‖g' s‖ ≤ M)
    (hε : ∀ s ∈ Icc s₀ t, ‖g' s - e‖ ≤ ε) :
    ‖t⁻¹ • g t - e‖ ≤ t⁻¹ * ‖g 0‖ + s₀ * (M + ‖e‖) / t + ε := by
  have hA : ‖g s₀ - g 0‖ ≤ M * (s₀ - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g')
      (fun x _ => (hg x).hasDerivWithinAt) (fun x hx => hM x (Ico_subset_Icc_self hx)) s₀
      ⟨hs₀, le_rfl⟩
  have hB : ‖(g t - (t : ℂ) * e) - (g s₀ - (s₀ : ℂ) * e)‖ ≤ ε * (t - s₀) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => g s - (s : ℂ) * e)
      (f' := fun s => g' s - e) (fun x _ => ?_) (fun x hx => hε x (Ico_subset_Icc_self hx)) t
      ⟨hst, le_rfl⟩
    have := (hg x).sub (((hasDerivAt_id x).ofReal_comp).mul_const e)
    convert this.hasDerivWithinAt using 1
    · funext s; simp
    · simp
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε t ⟨hst, le_rfl⟩)
  have key : t⁻¹ • g t - e = (t⁻¹ : ℂ) * (g 0 + (g s₀ - g 0) +
      ((g t - (t : ℂ) * e) - (g s₀ - (s₀ : ℂ) * e)) - (s₀ : ℂ) * e) := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [key, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hsum : ‖g 0 + (g s₀ - g 0) + ((g t - (t : ℂ) * e) - (g s₀ - (s₀ : ℂ) * e)) - (s₀ : ℂ) * e‖ ≤
      ‖g 0‖ + M * s₀ + ε * (t - s₀) + s₀ * ‖e‖ := by
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl (by simpa using hA))) hB)) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀]
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  calc t⁻¹ * ‖g 0 + (g s₀ - g 0) + ((g t - (t : ℂ) * e) - (g s₀ - (s₀ : ℂ) * e)) - (s₀ : ℂ) * e‖
      ≤ t⁻¹ * (‖g 0‖ + M * s₀ + ε * (t - s₀) + s₀ * ‖e‖) := mul_le_mul_of_nonneg_left hsum hti.le
    _ = t⁻¹ * ‖g 0‖ + s₀ * (M + ‖e‖) / t + ε * ((t - s₀) / t) := by field_simp; ring
    _ ≤ t⁻¹ * ‖g 0‖ + s₀ * (M + ‖e‖) / t + ε := by
        have : (t - s₀) / t ≤ 1 := by rw [div_le_one ht]; linarith
        have := mul_le_mul_of_nonneg_left this hε0
        linarith

/-- At `t = 0`: `‖lposD1(0)‖ = (p/κ) r₀ ‖Y u₀‖`. -/
theorem norm_lposD1_zero {κ u₀ p : ℝ} (Y Y' : ℝ → ℂ) (hκ : 0 < κ) (hp : 0 ≤ p) :
    ‖lposD1 Y Y' κ u₀ 0 p‖ = p / κ * lr κ p * ‖Y u₀‖ := by
  have hu : lu κ u₀ 0 p = u₀ := by simp [lu]
  rw [lposD1, hu, sub_self, Complex.ofReal_zero, zero_mul, zero_sub, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := lr_pos κ p; positivity)]

/-- `e^{-bN} N ≤ η N^{-H}` eventually. -/
theorem eventually_exp_mul_le {b H η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-b * N) * N ≤ η * (N : ℝ) ^ (-H) := by
  have hb2 : 0 < b / 2 := by positivity
  filter_upwards [eventually_exp_sqrt_le_mul (H := H) hb2 hη,
    eventually_exp_sqrt_le_mul (H := 0) hb2 one_pos, eventually_ge_atTop 1] with N h1 h2 hN1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [neg_zero, Real.rpow_zero, mul_one] at h2
  have e : Real.exp (-b * N) * N =
      (Real.exp (-(b / 2) * N) * Real.sqrt N) * (Real.exp (-(b / 2) * N) * Real.sqrt N) := by
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN
    rw [show Real.exp (-b * N) = Real.exp (-(b / 2) * N) * Real.exp (-(b / 2) * N) by
      rw [← Real.exp_add]; ring_nf]
    calc Real.exp (-(b / 2) * N) * Real.exp (-(b / 2) * N) * N =
        Real.exp (-(b / 2) * N) * Real.exp (-(b / 2) * N) * (Real.sqrt N * Real.sqrt N) := by rw [hs]
      _ = _ := by ring
  rw [e]
  have h0 : 0 ≤ Real.exp (-(b / 2) * N) * Real.sqrt N := by positivity
  calc (Real.exp (-(b / 2) * N) * Real.sqrt N) * (Real.exp (-(b / 2) * N) * Real.sqrt N)
      ≤ (η * (N : ℝ) ^ (-H)) * 1 := mul_le_mul h1 h2 h0 (by positivity)
    _ = _ := mul_one _

/-- `√κ N → ∞` along `κ = λ/(2N)`: eventually `X ≤ √κ N`. -/
theorem eventually_sqrt_kappa_mul_ge {lam X : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, X ≤ Real.sqrt (pairKappa 0 lam N) * N := by
  filter_upwards [eventually_ge_atTop ⌈2 * X ^ 2 / lam⌉₊, eventually_ge_atTop 1] with N hN hN1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN' : 2 * X ^ 2 / lam ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have e : Real.sqrt (pairKappa 0 lam N) * N = Real.sqrt (lam * N / 2) := by
    rw [pairKappa_zero_eq, ← Real.sqrt_sq (show (0 : ℝ) ≤ N by positivity), ← Real.sqrt_mul
      (by positivity), Real.sqrt_sq (show (0 : ℝ) ≤ N by positivity)]
    congr 1
    field_simp
  rw [e]
  refine (le_abs_self X).trans (Real.abs_le_sqrt ?_)
  rw [div_le_iff₀ hlam] at hN'
  linarith

/-- Scalar bound of the split term `s₀ (sup ‖∂_p y'‖ + 1)/t` with `s₀ = h/N`. -/
theorem split_term_le {s κ p p₂ M c N ε h t : ℝ} (hs0 : 0 < s) (hss : s * s = κ) (hp : 0 ≤ p)
    (hp2 : p ≤ p₂) (hM : 0 ≤ M) (hc : 0 < c) (hN : 0 < N) (hε : 0 < ε) (hh : 0 < h)
    (ht : c * h ≤ t) (hX : 6 * p₂ * M / (c * ε) ≤ s * N) (hNc : 6 / (c * ε) ≤ N) :
    h / N * (s * (p / κ) * M + 1) / t ≤ ε / 3 := by
  have hκ : 0 < κ := by rw [← hss]; positivity
  have hQ : 0 ≤ s * (p / κ) * M + 1 := by positivity
  have h1 : h / N * (s * (p / κ) * M + 1) / t ≤ h / N * (s * (p / κ) * M + 1) / (c * h) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) ht
  have e1 : h / N * (s * (p / κ) * M + 1) / (c * h) =
      p * M / s / (c * N) + 1 / (c * N) := by
    rw [← hss]; field_simp
  have hce : 0 < c * ε := by positivity
  have hX' := (div_le_iff₀ hce).1 hX
  have hNc' := (div_le_iff₀ hce).1 hNc
  have hpM : p * M ≤ p₂ * M := mul_le_mul_of_nonneg_right hp2 hM
  have h2 : p * M / s / (c * N) ≤ ε / 6 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have h3 : 1 / (c * N) ≤ ε / 6 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Scalar bound of the initial term `t⁻¹ ‖∂_p y(0)‖`. -/
theorem init_term_le {t c h g E a ε x : ℝ} (hc : 0 < c) (hh : 0 < h) (ht : c * h ≤ t)
    (hE : 0 < E) (ha : 0 ≤ a) (hg : g ≤ a * x) (hx : x ≤ ε / 3 / E * h) (haE : a / c ≤ E)
    (hε : 0 < ε) : t⁻¹ * g ≤ ε / 3 := by
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hg' : g ≤ a * (ε / 3 / E * h) := hg.trans (mul_le_mul_of_nonneg_left hx ha)
  rw [inv_mul_le_iff₀ htp]
  have e : a * (ε / 3 / E * h) = (a / c) / E * (ε / 3) * (c * h) := by field_simp
  have hq : (a / c) / E ≤ 1 := by rw [div_le_one hE]; exact haE
  have h1 : (a / c) / E * (ε / 3) * (c * h) ≤ 1 * (ε / 3) * (c * h) := by
    have : 0 ≤ ε / 3 * (c * h) := by positivity
    nlinarith
  have h2 : ε / 3 * (c * h) ≤ ε / 3 * t := mul_le_mul_of_nonneg_left ht (by positivity)
  linarith

/-- Line 4 of (e), scalar form, forward: on `c h ≤ t ≤ h`, `‖t⁻¹ ∂_p y(t) - e^{iθ}‖ ≤ ε`, eventually in
`N`, uniformly on `K` (route R4 of PRD-66: integrate `d/dt lposD1 = lvelD1` from `0`, split at `h/N`). -/
theorem posD_tail_fwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, c * (N : ℝ) ^ (-H) ≤ t → t ≤ (N : ℝ) ^ (-H) →
      ‖t⁻¹ • lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  obtain ⟨M, hM1, hMb⟩ := profile_bounds (b₂ := b₂) hb₁ hU
  obtain ⟨⟨c₀, C₀, hc₀, hcC⟩, -⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  set R₀ := |C₀| * ((1 + U) * Real.sqrt (Real.log (2 + U))) with hR₀
  have hR₀0 : 0 ≤ R₀ := by positivity
  set E := 2 * p₂ * R₀ / lam / c + 1 with hE
  have hE0 : 0 < E := by positivity
  have hε3 : 0 < ε / 3 := by positivity
  have hbe : 0 < p₁ ^ 2 / lam := by positivity
  filter_upwards [velD_tail_fwd hlam hH hK hdom hε3,
    eventually_exp_mul_le (H := H) hbe (show 0 < ε / 3 / E by positivity),
    eventually_sqrt_kappa_mul_ge (X := 6 * p₂ * M / (c * ε)) hlam,
    eventually_ge_atTop ⌈6 / (c * ε)⌉₊, eventually_ge_atTop ⌈1 / c⌉₊, eventually_ge_atTop 1]
    with N hvel hexp hsq hNc hNc1 hN1 k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNc' : 6 / (c * ε) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
  have hNc1' : 1 / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc1)
  have hh : 0 < (N : ℝ) ^ (-H) := Real.rpow_pos_of_pos hNr _
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht1
  obtain ⟨hp, -, hb, -, -, -⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hkp1 := hK1 k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  have hP := isLogPair_logPair (hb rfl)
  have hs0 : 0 < Real.sqrt (pairKappa 0 lam N) := Real.sqrt_pos.2 hκ
  have hss : Real.sqrt (pairKappa 0 lam N) * Real.sqrt (pairKappa 0 lam N) = pairKappa 0 lam N :=
    Real.mul_self_sqrt hκ.le
  have hen : ‖Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hs₀t : (N : ℝ) ^ (-H) / N ≤ t := by
    rw [div_le_iff₀ hNr]
    have hcN : 1 ≤ c * N := by rw [div_le_iff₀ hc] at hNc1'; linarith
    have := mul_le_mul_of_nonneg_left hcN hh.le
    nlinarith
  have hM : ∀ s ∈ Icc 0 ((N : ℝ) ^ (-H) / N),
      ‖lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 s k.1‖ ≤
        Real.sqrt (pairKappa 0 lam N) * (k.1 / pairKappa 0 lam N) * M := by
    intro s _
    have hb5 := hMb k.2.1 hkb (logPair k.2.1).1 (logPair k.2.1).2 hP
      (lu (pairKappa 0 lam N) k.2.2.2.2 s k.1) k.2.2.2.2 hku
    exact (lvel_deriv_bounds (Y' := (logPair k.2.1).2) hκ hp.le (hP.ne _) hb5.2.2.1
      hb5.2.2.2.2).1
  have hεs : ∀ s ∈ Icc ((N : ℝ) ^ (-H) / N) t,
      ‖lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 s k.1 -
        Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ ≤ ε / 3 :=
    fun s hs => hvel k hk s hs.1 (hs.2.trans ht2)
  have avg := avg_deriv_le
    (g := fun s => lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 s k.1)
    (g' := fun s => lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 s k.1)
    (by positivity) hs₀t ht (fun s => hasDerivAt_lposD1_t hP hκ s) hM hεs
  rw [hen] at avg
  -- the split term
  have hB := split_term_le hs0 hss hp.le hkp (by linarith) hc hNr hε hh ht1 hsq hNc'
  -- the initial term
  have hY0 : ‖(logPair k.2.1).1 k.2.2.2.2‖ ≤ R₀ := by
    refine ((hcC k.2.1 hkb _ _ hP k.2.2.2.2).2).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul (by linarith) (Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (by linarith))) (Real.sqrt_nonneg _) (by linarith)
  have hlr := lr_le_exp hlam hN1 hp₁.le hkp1
  have hκe : pairKappa 0 lam N = lam / (2 * N) := pairKappa_zero_eq lam N
  have hpk : k.1 / pairKappa 0 lam N ≤ 2 * p₂ / lam * N := by
    rw [hκe, div_div_eq_mul_div]
    have : k.1 * (2 * N) ≤ p₂ * (2 * N) := mul_le_mul_of_nonneg_right hkp (by positivity)
    rw [div_le_iff₀ hlam]
    field_simp
    nlinarith
  have hg0 : ‖lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 0 k.1‖ ≤
      2 * p₂ * R₀ / lam * (Real.exp (-(p₁ ^ 2 / lam) * N) * N) := by
    rw [norm_lposD1_zero _ _ hκ hp.le]
    have hlr0 := lr_pos (pairKappa 0 lam N) k.1
    calc k.1 / pairKappa 0 lam N * lr (pairKappa 0 lam N) k.1 * ‖(logPair k.2.1).1 k.2.2.2.2‖
        ≤ (2 * p₂ / lam * N) * Real.exp (-(p₁ ^ 2 / lam) * N) * R₀ :=
          mul_le_mul (mul_le_mul hpk hlr hlr0.le (by positivity)) hY0 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hA := init_term_le hc hh ht1 hE0 (by positivity) hg0 hexp
    (by rw [hE]; linarith) hε
  linarith

/-- Line 4 of (e), scalar form, backward: on `c h ≤ -t ≤ h`, `‖t⁻¹ ∂_p y(t) + e^{-iθ}‖ ≤ ε` (the forward
argument applied to `s ↦ -∂_p y(-s)`). -/
theorem posD_tail_bwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, c * (N : ℝ) ^ (-H) ≤ -t → -t ≤ (N : ℝ) ^ (-H) →
      ‖t⁻¹ • lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        -Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  obtain ⟨M, hM1, hMb⟩ := profile_bounds (b₂ := b₂) hb₁ hU
  obtain ⟨⟨c₀, C₀, hc₀, hcC⟩, -⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  set R₀ := |C₀| * ((1 + U) * Real.sqrt (Real.log (2 + U))) with hR₀
  have hR₀0 : 0 ≤ R₀ := by positivity
  set E := 2 * p₂ * R₀ / lam / c + 1 with hE
  have hE0 : 0 < E := by positivity
  have hε3 : 0 < ε / 3 := by positivity
  have hbe : 0 < p₁ ^ 2 / lam := by positivity
  filter_upwards [velD_tail_bwd hlam hH hK hdom hε3,
    eventually_exp_mul_le (H := H) hbe (show 0 < ε / 3 / E by positivity),
    eventually_sqrt_kappa_mul_ge (X := 6 * p₂ * M / (c * ε)) hlam,
    eventually_ge_atTop ⌈6 / (c * ε)⌉₊, eventually_ge_atTop ⌈1 / c⌉₊, eventually_ge_atTop 1]
    with N hvel hexp hsq hNc hNc1 hN1 k hk t' ht1 ht2
  set t := -t' with htdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNc' : 6 / (c * ε) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
  have hNc1' : 1 / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc1)
  have hh : 0 < (N : ℝ) ^ (-H) := Real.rpow_pos_of_pos hNr _
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht1
  obtain ⟨hp, -, hb, -, -, -⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hkp1 := hK1 k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  have hP := isLogPair_logPair (hb rfl)
  have hs0 : 0 < Real.sqrt (pairKappa 0 lam N) := Real.sqrt_pos.2 hκ
  have hss : Real.sqrt (pairKappa 0 lam N) * Real.sqrt (pairKappa 0 lam N) = pairKappa 0 lam N :=
    Real.mul_self_sqrt hκ.le
  have hen : ‖-Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ = 1 := by
    rw [norm_neg, Complex.norm_exp]; simp
  have hs₀t : (N : ℝ) ^ (-H) / N ≤ t := by
    rw [div_le_iff₀ hNr]
    have hcN : 1 ≤ c * N := by rw [div_le_iff₀ hc] at hNc1'; linarith
    have := mul_le_mul_of_nonneg_left hcN hh.le
    nlinarith
  have hM : ∀ s ∈ Icc 0 ((N : ℝ) ^ (-H) / N),
      ‖lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 (-s) k.1‖ ≤
        Real.sqrt (pairKappa 0 lam N) * (k.1 / pairKappa 0 lam N) * M := by
    intro s _
    have hb5 := hMb k.2.1 hkb (logPair k.2.1).1 (logPair k.2.1).2 hP
      (lu (pairKappa 0 lam N) k.2.2.2.2 (-s) k.1) k.2.2.2.2 hku
    exact (lvel_deriv_bounds (Y' := (logPair k.2.1).2) hκ hp.le (hP.ne _) hb5.2.2.1
      hb5.2.2.2.2).1
  have hεs : ∀ s ∈ Icc ((N : ℝ) ^ (-H) / N) t,
      ‖lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 (-s) k.1 -
        -Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ ≤ ε / 3 :=
    fun s hs => hvel k hk (-s) (by rw [neg_neg]; exact hs.1) (by rw [neg_neg]; exact hs.2.trans ht2)
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun s => -lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 (-s) k.1)
      (lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 (-s) k.1) s := by
    intro s
    have h := ((hasDerivAt_lposD1_t (u₀ := k.2.2.2.2) (p := k.1) hP hκ (-s)).scomp s
      (hasDerivAt_neg s)).neg
    refine h.congr_deriv ?_
    simp
  have avg := avg_deriv_le
    (g := fun s => -lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 (-s) k.1)
    (g' := fun s => lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 (-s) k.1)
    (by positivity) hs₀t ht (fun s => hderiv s) hM hεs
  have e1 : t⁻¹ • -lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 (-t) k.1 =
      t'⁻¹ • lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 t' k.1 := by
    rw [htdef, neg_neg, inv_neg, neg_smul, smul_neg, neg_neg]
  rw [hen, e1, neg_zero, norm_neg] at avg
  -- the split term
  have hB := split_term_le hs0 hss hp.le hkp (by linarith) hc hNr hε hh ht1 hsq hNc'
  -- the initial term
  have hY0 : ‖(logPair k.2.1).1 k.2.2.2.2‖ ≤ R₀ := by
    refine ((hcC k.2.1 hkb _ _ hP k.2.2.2.2).2).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul (by linarith) (Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (by linarith))) (Real.sqrt_nonneg _) (by linarith)
  have hlr := lr_le_exp hlam hN1 hp₁.le hkp1
  have hκe : pairKappa 0 lam N = lam / (2 * N) := pairKappa_zero_eq lam N
  have hpk : k.1 / pairKappa 0 lam N ≤ 2 * p₂ / lam * N := by
    rw [hκe, div_div_eq_mul_div]
    have : k.1 * (2 * N) ≤ p₂ * (2 * N) := mul_le_mul_of_nonneg_right hkp (by positivity)
    rw [div_le_iff₀ hlam]
    field_simp
    nlinarith
  have hg0 : ‖lposD1 (logPair k.2.1).1 (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 0 k.1‖ ≤
      2 * p₂ * R₀ / lam * (Real.exp (-(p₁ ^ 2 / lam) * N) * N) := by
    rw [norm_lposD1_zero _ _ hκ hp.le]
    have hlr0 := lr_pos (pairKappa 0 lam N) k.1
    calc k.1 / pairKappa 0 lam N * lr (pairKappa 0 lam N) k.1 * ‖(logPair k.2.1).1 k.2.2.2.2‖
        ≤ (2 * p₂ / lam * N) * Real.exp (-(p₁ ^ 2 / lam) * N) * R₀ :=
          mul_le_mul (mul_le_mul hpk hlr hlr0.le (by positivity)) hY0 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hA := init_term_le hc hh ht1 hE0 (by positivity) hg0 hexp
    (by rw [hE]; linarith) hε
  linarith


/-- Position line of (e), `σ = +`, at one time: frame reduction of `q ↦ t⁻¹ y(t)`. -/
theorem posD_point_pos {d : ℕ} (lam : ℝ) (N : ℕ) {b : ℝ} (hb : 0 < b) (u₀ t : ℝ)
    (hκ : 0 < pairKappa 0 lam N) (x : ℝ × Pos d × Pos d) (hA : ‖x.2.1‖ = 1) (hB : ‖x.2.2‖ = 1) :
    ‖fderiv ℝ (fun q : ℝ × Pos d × Pos d => t⁻¹ • (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).1) x -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNPlus 0 (q.1, b, q.2.1, q.2.2, u₀)) x‖ ≤
      2 * (‖((t⁻¹ : ℝ) : ℂ) * lpos (logPair b).1 (pairKappa 0 lam N) u₀ t x.1 -
            (x.1 : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ +
          ‖((t⁻¹ : ℝ) : ℂ) * lposD1 (logPair b).1 (logPair b).2 (pairKappa 0 lam N) u₀ t x.1 -
            Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖) := by
  have hP := isLogPair_logPair hb
  obtain ⟨h3, -⟩ := IsLogPair.contDiff hP
  set c := Complex.exp (Complex.I * (pairTheta 0 b : ℂ)) with hc
  have hf : ContDiff ℝ 2 (fun p : ℝ => ((t⁻¹ : ℝ) : ℂ) * lpos (logPair b).1 (pairKappa 0 lam N) u₀ t p) :=
    contDiff_const.mul (contDiff_lpos (h3.of_le (by norm_num)) _ u₀ t)
  have e1 : (fun q : ℝ × Pos d × Pos d => t⁻¹ • (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).1) =
      fun q => planeMap q.2.1 q.2.2
        ((fun p : ℝ => ((t⁻¹ : ℝ) : ℂ) * lpos (logPair b).1 (pairKappa 0 lam N) u₀ t p) q.1) := by
    funext q; exact smul_planeMap _ _ _ _
  have e2 : (fun q : ℝ × Pos d × Pos d => q.1 • pairNPlus 0 (q.1, b, q.2.1, q.2.2, u₀)) =
      fun q => planeMap q.2.1 q.2.2 ((fun p : ℝ => (p : ℂ) * c) q.1) := by
    funext q; exact smul_pairNPlus_eq q.1 b q.2.1 q.2.2 u₀
  rw [e1, e2]
  refine (norm_fderiv_planeMap_sub_le hf (contDiff_ofReal_mul c) x hA hB).trans_eq ?_
  rw [((hasDerivAt_lpos_p (u₀ := u₀) (t := t) hP hκ x.1).const_mul ((t⁻¹ : ℝ) : ℂ)).deriv,
    deriv_ofReal_mul]

/-- Position line of (e), `σ = -`, at one time: frame reduction of `q ↦ t⁻¹ y(t)`. -/
theorem posD_point_neg {d : ℕ} (lam : ℝ) (N : ℕ) {b : ℝ} (hb : 0 < b) (u₀ t : ℝ)
    (hκ : 0 < pairKappa 0 lam N) (x : ℝ × Pos d × Pos d) (hA : ‖x.2.1‖ = 1) (hB : ‖x.2.2‖ = 1) :
    ‖fderiv ℝ (fun q : ℝ × Pos d × Pos d => t⁻¹ • (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).1) x -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNMinus 0 (q.1, b, q.2.1, q.2.2, u₀)) x‖ ≤
      2 * (‖((t⁻¹ : ℝ) : ℂ) * lpos (logPair b).1 (pairKappa 0 lam N) u₀ t x.1 -
            (x.1 : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ +
          ‖((t⁻¹ : ℝ) : ℂ) * lposD1 (logPair b).1 (logPair b).2 (pairKappa 0 lam N) u₀ t x.1 -
            -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖) := by
  have hP := isLogPair_logPair hb
  obtain ⟨h3, -⟩ := IsLogPair.contDiff hP
  set c := -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) with hc
  have hf : ContDiff ℝ 2 (fun p : ℝ => ((t⁻¹ : ℝ) : ℂ) * lpos (logPair b).1 (pairKappa 0 lam N) u₀ t p) :=
    contDiff_const.mul (contDiff_lpos (h3.of_le (by norm_num)) _ u₀ t)
  have e1 : (fun q : ℝ × Pos d × Pos d => t⁻¹ • (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).1) =
      fun q => planeMap q.2.1 q.2.2
        ((fun p : ℝ => ((t⁻¹ : ℝ) : ℂ) * lpos (logPair b).1 (pairKappa 0 lam N) u₀ t p) q.1) := by
    funext q; exact smul_planeMap _ _ _ _
  have e2 : (fun q : ℝ × Pos d × Pos d => q.1 • pairNMinus 0 (q.1, b, q.2.1, q.2.2, u₀)) =
      fun q => planeMap q.2.1 q.2.2 ((fun p : ℝ => (p : ℂ) * c) q.1) := by
    funext q; exact smul_pairNMinus_eq q.1 b q.2.1 q.2.2 u₀
  rw [e1, e2]
  refine (norm_fderiv_planeMap_sub_le hf (contDiff_ofReal_mul c) x hA hB).trans_eq ?_
  rw [((hasDerivAt_lpos_p (u₀ := u₀) (t := t) hP hκ x.1).const_mul ((t⁻¹ : ℝ) : ℂ)).deriv,
    deriv_ofReal_mul]

/-- The position profile gap equals the configuration gap (planar isometry), `σ = +`. -/
theorem lpos_gap_pos {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hdom : IsPairParamDomain 0 k) (t : ℝ) :
    ‖((t⁻¹ : ℝ) : ℂ) * lpos (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        (k.1 : ℂ) * Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ =
      ‖t⁻¹ • (Psi lam N k t 0).1 - k.1 • pairNPlus 0 k‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨-, -, -, hA, hB, hAB⟩ := hdom
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).1 =
      planeMap A B (lpos (logPair b).1 (pairKappa 0 lam N) u₀ t p) := rfl
  rw [e1, smul_planeMap, smul_pairNPlus_eq, ← planeMap_sub', norm_planeMap hA hB hAB]

/-- The position profile gap equals the configuration gap (planar isometry), `σ = -`. -/
theorem lpos_gap_neg {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hdom : IsPairParamDomain 0 k) (t : ℝ) :
    ‖((t⁻¹ : ℝ) : ℂ) * lpos (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        (k.1 : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ =
      ‖t⁻¹ • (Psi lam N k t 0).1 - k.1 • pairNMinus 0 k‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨-, -, -, hA, hB, hAB⟩ := hdom
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).1 =
      planeMap A B (lpos (logPair b).1 (pairKappa 0 lam N) u₀ t p) := rfl
  rw [e1, smul_planeMap, smul_pairNMinus_eq, ← planeMap_sub', norm_planeMap hA hB hAB]

/-- `c h ≤ τ` gives `h/N ≤ τ` once `1/c ≤ N`. -/
theorem div_le_of_mul_le {c h τ N : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hN : 0 < N) (hcN : 1 / c ≤ N)
    (hτ : c * h ≤ τ) : h / N ≤ τ := by
  rw [div_le_iff₀ hN]
  have h1 : 1 ≤ c * N := by rw [div_le_iff₀ hc] at hcN; linarith
  have := mul_le_mul_of_nonneg_left h1 hh
  nlinarith

/-- Fourth line of (e), forward. -/
theorem e4_fwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, c * (N : ℝ) ^ (-H) ≤ t → t ≤ (N : ℝ) ^ (-H) →
      ‖fderiv ℝ
          (fun q : ℝ × Pos d × Pos d => t⁻¹ • (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).1)
          (k.1, k.2.2.1, k.2.2.2.1) -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNPlus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2))
          (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [pos_tail_fwd hlam hH hK hdom hε4, posD_tail_fwd hlam hH hK hdom hc hε4,
    eventually_ge_atTop ⌈1 / c⌉₊, eventually_ge_atTop 1] with N h1 h2 hNc hN1 k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNc' : 1 / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
  have hs₀ := div_le_of_mul_le hc (Real.rpow_nonneg hNr.le _) hNr hNc' ht1
  obtain ⟨-, -, hb, hA, hB, -⟩ := hdom k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  refine (posD_point_pos lam N (hb rfl) k.2.2.2.2 t hκ (k.1, k.2.2.1, k.2.2.2.1) hA hB).trans ?_
  have a1 := h1 k hk t hs₀ ht2
  rw [← lpos_gap_pos lam N k (hdom k hk) t] at a1
  have a2 := h2 k hk t ht1 ht2
  rw [Complex.real_smul] at a2
  simp only at a1 a2 ⊢
  linarith

/-- Fourth line of (e), backward. -/
theorem e4_bwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, c * (N : ℝ) ^ (-H) ≤ -t → -t ≤ (N : ℝ) ^ (-H) →
      ‖fderiv ℝ
          (fun q : ℝ × Pos d × Pos d => t⁻¹ • (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).1)
          (k.1, k.2.2.1, k.2.2.2.1) -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNMinus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2))
          (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [pos_tail_bwd hlam hH hK hdom hε4, posD_tail_bwd hlam hH hK hdom hc hε4,
    eventually_ge_atTop ⌈1 / c⌉₊, eventually_ge_atTop 1] with N h1 h2 hNc hN1 k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNc' : 1 / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
  have hs₀ := div_le_of_mul_le hc (Real.rpow_nonneg hNr.le _) hNr hNc' ht1
  obtain ⟨-, -, hb, hA, hB, -⟩ := hdom k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  refine (posD_point_neg lam N (hb rfl) k.2.2.2.2 t hκ (k.1, k.2.2.1, k.2.2.2.1) hA hB).trans ?_
  have a1 := h1 k hk t hs₀ ht2
  rw [← lpos_gap_neg lam N k (hdom k hk) t] at a1
  have a2 := h2 k hk t ht1 ht2
  rw [Complex.real_smul] at a2
  simp only at a1 a2 ⊢
  linarith

/-- Conjunct (e) of I1-C2 for the witness `Psi lam`: the four `C¹` tail lines on `c h ≤ |t| ≤ h`,
target `p n_σ`, `σ = sign t`, eventually in `N`, uniformly on `K`. -/
theorem Psi_tails {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ,
        c * (N : ℝ) ^ (-H) ≤ |t| → |t| ≤ (N : ℝ) ^ (-H) →
        ‖(Psi lam N k t 0).2 - k.1 • (if 0 < t then pairNPlus 0 k else pairNMinus 0 k)‖ ≤ ε ∧
        ‖t⁻¹ • (Psi lam N k t 0).1 - k.1 • (if 0 < t then pairNPlus 0 k else pairNMinus 0 k)‖ ≤ ε ∧
        ‖fderiv ℝ
            (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).2)
            (k.1, k.2.2.1, k.2.2.2.1) -
          fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • (if 0 < t
              then pairNPlus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2)
              else pairNMinus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2)))
            (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ ε ∧
        ‖fderiv ℝ
            (fun q : ℝ × Pos d × Pos d => t⁻¹ • (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).1)
            (k.1, k.2.2.1, k.2.2.2.1) -
          fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • (if 0 < t
              then pairNPlus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2)
              else pairNMinus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2)))
            (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ ε := by
  intro c hc ε hε
  filter_upwards [vel_tail_fwd hlam hH hK hdom hε, vel_tail_bwd hlam hH hK hdom hε,
    pos_tail_fwd hlam hH hK hdom hε, pos_tail_bwd hlam hH hK hdom hε,
    e3_fwd hlam hH hK hdom hε, e3_bwd hlam hH hK hdom hε,
    e4_fwd hlam hH hK hdom hc hε, e4_bwd hlam hH hK hdom hc hε,
    eventually_ge_atTop ⌈1 / c⌉₊, eventually_ge_atTop 1]
    with N v1 v2 p1 p2 d1 d2 q1 q2 hNc hN1 k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNc' : 1 / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
  have hs₀ := div_le_of_mul_le hc (Real.rpow_nonneg hNr.le _) hNr hNc' ht1
  by_cases ht : 0 < t
  · rw [abs_of_pos ht] at ht1 ht2 hs₀
    simp only [ht, ↓reduceIte]
    exact ⟨v1 k hk t hs₀ ht2, p1 k hk t hs₀ ht2, d1 k hk t hs₀ ht2, q1 k hk t ht1 ht2⟩
  · have ht' : t ≤ 0 := not_lt.1 ht
    rw [abs_of_nonpos ht'] at ht1 ht2 hs₀
    simp only [ht, ↓reduceIte]
    exact ⟨v2 k hk t hs₀ ht2, p2 k hk t hs₀ ht2, d2 k hk t hs₀ ht2, q2 k hk t ht1 ht2⟩

end KineticRiesz.Impl.LaneG.I1C2
