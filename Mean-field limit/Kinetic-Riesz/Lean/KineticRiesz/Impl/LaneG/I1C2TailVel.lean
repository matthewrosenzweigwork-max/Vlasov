module

public import KineticRiesz.Impl.LaneG.I1C2TailPos

/-!
# I1-C2, node C2-7 (part 7): the velocity tail of `Psi` (lane F)

First line of (e): `‖y'(t) - p n_σ‖ → 0` on `h/N ≤ |t| ≤ h`, via `vel_tail_core` and
`log R = log u + ½ log(2 log u) + log(ratio)` with `κ log(2 log u) → 0`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

/-- The `log R` error: `|2κ log R - p²| ≤ e + κ(|log κ| + |log a| + |log b|) + 4κ`. -/
theorem vel_e1_le {κ u R p e a b : ℝ} (hκ : 0 < κ) (hu1 : 1 < u) (hR : 0 < R)
    (hρ : |R / (u * Real.sqrt (2 * Real.log u)) - 1| ≤ 1 / 2)
    (hX : |2 * κ * Real.log u - p ^ 2| ≤ e) (ha : 0 < a) (hXa : a ≤ 2 * κ * Real.log u)
    (hXb : 2 * κ * Real.log u ≤ b) :
    |2 * κ * Real.log R - p ^ 2| ≤ e + κ * (|Real.log κ| + (|Real.log a| + |Real.log b|)) + 4 * κ := by
  have h1 := two_kappa_logR_le hκ hu1 hR hρ
  have hlog : 0 < Real.log u := Real.log_pos hu1
  have hX0 : 0 < 2 * κ * Real.log u := by positivity
  have e2 : 2 * Real.log u = 2 * κ * Real.log u / κ := by field_simp
  have h2 : |Real.log (2 * Real.log u)| ≤ |Real.log κ| + (|Real.log a| + |Real.log b|) := by
    rw [e2, Real.log_div hX0.ne' hκ.ne']
    have := abs_log_le_of_mem ha hXa hXb
    have := abs_sub (Real.log (2 * κ * Real.log u)) (Real.log κ)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hκ.le
  have := abs_sub_le (2 * κ * Real.log R) (2 * κ * Real.log u) (p ^ 2)
  linarith

/-- Final arithmetic of the velocity tail. -/
theorem vel_tail_arith {sk B R p p₁ p₂ κ b η e₁ D ε : ℝ} (hp₁ : 0 < p₁) (hp1 : p₁ ≤ p) (hp2 : p ≤ p₂)
    (hη0 : 0 ≤ η) (hη : η * (6 + p₂) ≤ ε) (hs : 0 ≤ sk) (hs1 : sk ≤ 1)
    (hBR : B / R ≤ η) (hκb : κ * b ^ 2 ≤ η * p₁) (he₁ : e₁ ≤ 4 * (η * p₁)) (hD : D ≤ η) :
    sk * (B / R) + (κ * b ^ 2 + e₁) / p + p * D ≤ ε := by
  have hp : 0 < p := hp₁.trans_le hp1
  have hBR0 : sk * (B / R) ≤ η := by
    rcases le_or_gt 0 (B / R) with h | h
    · nlinarith
    · nlinarith
  have a1 : (κ * b ^ 2 + e₁) / p ≤ 5 * η := by
    rw [div_le_iff₀ hp]
    have : η * p₁ ≤ η * p := mul_le_mul_of_nonneg_left hp1 hη0
    linarith
  have a2 : p * D ≤ p₂ * η := by
    have : p * D ≤ p * η := mul_le_mul_of_nonneg_left hD hp.le
    have : p * η ≤ p₂ * η := mul_le_mul_of_nonneg_right hp2 hη0
    linarith
  nlinarith

/-- Window for `X = 2κ log u`: `p₁²/2 ≤ X ≤ p₂² + p₁²`. -/
theorem X_window {X p p₁ p₂ η : ℝ} (hp₁ : 0 < p₁) (hp1 : p₁ ≤ p) (hp2 : p ≤ p₂)
    (hηp : η ≤ p₁ / 2) (hX : |X - p ^ 2| ≤ η * p₁) :
    p₁ ^ 2 / 2 ≤ X ∧ X ≤ p₂ ^ 2 + p₁ ^ 2 := by
  have hp : 0 < p := hp₁.trans_le hp1
  have a1 : p₁ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hp₁.le hp1 2
  have a2 : p ^ 2 ≤ p₂ ^ 2 := pow_le_pow_left₀ hp.le hp2 2
  have a3 : η * p₁ ≤ p₁ / 2 * p₁ := mul_le_mul_of_nonneg_right hηp hp₁.le
  have a4 : p₁ / 2 * p₁ = p₁ ^ 2 / 2 := by ring
  have a5 := (abs_le.1 hX).1
  have a6 := (abs_le.1 hX).2
  have a7 : 0 ≤ p₁ ^ 2 := sq_nonneg _
  constructor <;> linarith

/-- `R ≥ c₀√(log 2) u` from the staged lower bound. -/
theorem R_lower {c₀ u R : ℝ} (hc₀ : 0 < c₀) (hu : 0 < u)
    (h1 : c₀ * ((1 + u) * Real.sqrt (Real.log (2 + u))) ≤ R) :
    c₀ * Real.sqrt (Real.log 2) * u ≤ R := by
  have hs : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (2 + u)) :=
    Real.sqrt_le_sqrt (Real.log_le_log two_pos (by linarith))
  have hs0 : 0 ≤ Real.sqrt (Real.log 2) := Real.sqrt_nonneg _
  have m1 : u * Real.sqrt (Real.log 2) ≤ (1 + u) * Real.sqrt (Real.log (2 + u)) :=
    mul_le_mul (by linarith) hs hs0 (by linarith)
  have m2 := mul_le_mul_of_nonneg_left m1 hc₀.le
  have e : c₀ * Real.sqrt (Real.log 2) * u = c₀ * (u * Real.sqrt (Real.log 2)) := by ring
  linarith

/-- `2b/R ≤ η` once `R ≥ c u`, `u ≥ 2b₂/(η c)`, `b ≤ b₂`. -/
theorem two_b_div_le {b b₂ c u R η : ℝ} (hc : 0 < c) (hη : 0 < η) (hR : 0 < R) (hb : b ≤ b₂)
    (hRu : c * u ≤ R) (hu : 2 * b₂ / (η * c) ≤ u) : 2 * b / R ≤ η := by
  rw [div_le_iff₀ hR]
  have e : η * c * (2 * b₂ / (η * c)) = 2 * b₂ := by field_simp
  have m := mul_le_mul_of_nonneg_left hu (le_of_lt (mul_pos hη hc))
  have m2 := mul_le_mul_of_nonneg_left hRu hη.le
  have e2 : η * c * u = η * (c * u) := by ring
  linarith

/-- The `e₁` budget: `ηp₁ + κ(|log κ| + L) + 4κ ≤ 4ηp₁` when `κ|log κ| ≤ ηp₁` and `κ(L + 4) ≤ ηp₁`. -/
theorem e1_budget {κ L η p₁ : ℝ} (h1 : κ * |Real.log κ| ≤ η * p₁) (h2 : κ * (L + 4) ≤ η * p₁)
    (hη : 0 ≤ η * p₁) :
    η * p₁ + κ * (|Real.log κ| + L) + 4 * κ ≤ 4 * (η * p₁) := by
  have e : κ * (|Real.log κ| + L) + 4 * κ = κ * |Real.log κ| + κ * (L + 4) := by ring
  linarith

/-- Monotonicity of `κ · _` against `κ M`. -/
theorem kappa_mul_le {κ x M : ℝ} (hκ : 0 ≤ κ) (hx : x ≤ M) : κ * x ≤ κ * M :=
  mul_le_mul_of_nonneg_left hx hκ

/-- `κ → 0` along `κ = λ/(2N)`: eventually `κ ≤ δ`. -/
theorem eventually_kappa_le {lam δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, pairKappa 0 lam N ≤ δ := by
  have hT : Tendsto (fun N : ℕ => lam / 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (lam / 2)
  filter_upwards [(tendsto_order.1 hT).2 δ hδ] with N hN
  rw [pairKappa_zero_eq, show lam / (2 * (N : ℝ)) = lam / 2 / N by ring]
  exact hN.le

/-- Forward velocity tail at one time. -/
theorem vel_tail_point {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hdom : IsPairParamDomain 0 k)
    {t e₁ : ℝ} (hκ : 0 < pairKappa 0 lam N) (hu : 0 ≤ lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)
    (hX : |2 * pairKappa 0 lam N *
        Real.log ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ - k.1 ^ 2| ≤ e₁) :
    ‖(Psi lam N k t 0).2 - k.1 • pairNPlus 0 k‖ ≤
      Real.sqrt (pairKappa 0 lam N) *
          (2 * k.2.1 / ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖) +
        (pairKappa 0 lam N * k.2.1 ^ 2 + e₁) / k.1 +
        k.1 * ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) *
            ((‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ : ℂ))⁻¹ -
          Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom
  have hP := isLogPair_logPair (hb rfl)
  simp only at *
  set κ := pairKappa 0 lam N with hκdef
  have core := vel_tail_core hP hκ hp hu hX
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).2 = planeMap A B (lvel (logPair b).2 κ u₀ t p) := rfl
  rw [e1, smul_pairNPlus_eq, ← planeMap_sub', norm_planeMap hA hB hAB, lvel]
  exact core

/-- Forward velocity tail, eventually in `N`, uniformly on `K`, for `h/N ≤ t ≤ h`. -/
theorem vel_tail_fwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ t → t ≤ (N : ℝ) ^ (-H) →
      ‖(Psi lam N k t 0).2 - k.1 • pairNPlus 0 k‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  set η := min (min (1 / 2) (p₁ / 2)) (ε / (6 + p₂)) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hηh : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηp : η ≤ p₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η * (6 + p₂) ≤ ε := by
    have : η ≤ ε / (6 + p₂) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨Cd, hCd, hDir⟩ := dir_pos_le (b₂ := b₂) hb₁
  obtain ⟨⟨c₀, C₀, hc₀, hcC⟩, hRatio⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  obtain ⟨U₂, hU₂⟩ := hRatio η hη0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsl2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hl2
  set a := p₁ ^ 2 / 2 with ha
  set bb := p₂ ^ 2 + p₁ ^ 2 with hbb
  set M := |Real.log a| + |Real.log bb| + 4 + b₂ ^ 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  set W := U + 2 + |U₂| + Cd / η + 2 * b₂ / (η * (c₀ * Real.sqrt (Real.log 2))) with hW
  have hηp₁ : 0 < η * p₁ := mul_pos hη0 hp₁
  filter_upwards [u_asymp (W := W) hlam hH hK hdom hηp₁, eventually_ge_atTop 1,
    (tendsto_order.1 (tendsto_kappa_abs_log hlam)).2 (η * p₁) hηp₁,
    eventually_kappa_le (lam := lam) (lt_min one_pos (div_pos hηp₁ hM0))]
    with N hN hN1 hlogκ hκδ k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht1
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hkp1 := hK1 k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  obtain ⟨hWu, hXu⟩ := hN k hk t (by rwa [abs_of_pos ht]) (by rwa [abs_of_pos ht])
  have hκ1 : pairKappa 0 lam N ≤ 1 := hκδ.trans (min_le_left _ _)
  have hκM : pairKappa 0 lam N * M ≤ η * p₁ := by
    have := hκδ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hM0] at this
  set κ := pairKappa 0 lam N with hκdef
  set u := lu κ k.2.2.2.2 t k.1 with hudef
  have hr := lr_pos κ k.1
  have hdiff : W ≤ u - k.2.2.2.2 := by
    rw [hudef, lu, add_sub_cancel_left, abs_of_pos ht] at *
    rw [le_div_iff₀ hr]; linarith
  have hCdη : 0 ≤ Cd / η := by positivity
  have hBη : 0 ≤ 2 * b₂ / (η * (c₀ * Real.sqrt (Real.log 2))) := by
    have : 0 ≤ b₂ := hb₁.le.trans (hkb.1.trans hkb.2)
    positivity
  have hu0 := (abs_le.1 hku).1
  have hU₂a := le_abs_self U₂
  have hU₂0 := abs_nonneg U₂
  have hu1 : 1 < u := by linarith
  have hu_pos : 0 < u := by linarith
  rw [abs_of_pos hu_pos] at hXu
  have hP := isLogPair_logPair (hb rfl)
  set Y := (logPair k.2.1).1 with hY
  have hR0 : 0 < ‖Y u‖ := norm_pos_iff.2 (hP.ne u)
  have hρ := hU₂ k.2.1 hkb _ _ hP u (by rw [abs_of_pos hu_pos]; linarith)
  rw [abs_of_pos hu_pos] at hρ
  -- the `log R` error
  obtain ⟨hXa, hXb⟩ := X_window hp₁ hkp1 hkp hηp hXu
  have he₁ := vel_e1_le hκ hu1 hR0 (hρ.trans hηh) hXu (by positivity) hXa hXb
  have hlogκ' : κ * |Real.log κ| ≤ η * p₁ := hlogκ.le
  have hab0 : 0 ≤ |Real.log a| + |Real.log bb| := by positivity
  have hLM : κ * ((|Real.log a| + |Real.log bb|) + 4) ≤ η * p₁ :=
    (kappa_mul_le hκ.le (by rw [hM]; linarith [sq_nonneg b₂])).trans hκM
  have he₁' := e1_budget hlogκ' hLM hηp₁.le
  have hpt := vel_tail_point lam N k (hdom k hk) hκ hu_pos.le he₁
  -- remaining scalar pieces
  have hdir := hDir k.2.1 hkb _ _ hP u hu_pos.le
  have hdir' : Cd / (1 + u) ≤ η := by
    refine div_one_add_le hη0 hu_pos.le ?_
    have e : η * (Cd / η) = Cd := by field_simp
    have := mul_le_mul_of_nonneg_left (show Cd / η ≤ u by linarith) hη0.le
    linarith
  have hb2 : k.2.1 ≤ b₂ := hkb.2
  have hb0 : 0 < k.2.1 := hb₁.trans_le hkb.1
  have hκb : κ * k.2.1 ^ 2 ≤ η * p₁ := by
    have : k.2.1 ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ hb0.le hb2 2
    refine (kappa_mul_le hκ.le ?_).trans hκM
    rw [hM]; linarith [abs_nonneg (Real.log a), abs_nonneg (Real.log bb)]
  have h1R := (hcC k.2.1 hkb _ _ hP u).1
  rw [abs_of_pos hu_pos] at h1R
  have hRlow : c₀ * Real.sqrt (Real.log 2) * u ≤ ‖Y u‖ := R_lower hc₀ hu_pos h1R
  have hBR : 2 * k.2.1 / ‖Y u‖ ≤ η :=
    two_b_div_le (u := u) (mul_pos hc₀ hsl2) hη0 hR0 hb2 hRlow (by linarith)
  refine hpt.trans ?_
  exact vel_tail_arith hp₁ hkp1 hkp hη0.le hηε (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr hκ1) hBR hκb he₁' (hdir.trans hdir')


/-- Velocity, backward tail (`u ≤ 0`), by reflection of `vel_tail_core`. -/
theorem vel_tail_core_neg {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y')
    {u κ p e₁ : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hu : u ≤ 0)
    (hX : |2 * κ * Real.log ‖Y u‖ - p ^ 2| ≤ e₁) :
    ‖((Real.sqrt κ : ℝ) : ℂ) * Y' u - (p : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ ≤
      Real.sqrt κ * (2 * b / ‖Y u‖) + (κ * b ^ 2 + e₁) / p +
        p * ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ := by
  have c := vel_tail_core h.reflect (u := -u) hκ hp (by linarith)
    (by simpa only [neg_neg, norm_star] using hX)
  simp only [neg_neg, norm_star] at c
  have e1 : ((Real.sqrt κ : ℝ) : ℂ) * Y' u - (p : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      -star (((Real.sqrt κ : ℝ) : ℂ) * -star (Y' u) -
        (p : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [star_sub, star_mul', star_mul', star_neg, star_star, star_exp_I_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have e2 : Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      star (star (Y u) * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [star_sub, star_mul', star_star, star_exp_I_mul]
    congr 2
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [e1, e2, norm_neg, norm_star, norm_star]
  exact c

/-- Backward velocity tail at one time. -/
theorem vel_tail_point_neg {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hdom : IsPairParamDomain 0 k)
    {t e₁ : ℝ} (hκ : 0 < pairKappa 0 lam N) (hu : lu (pairKappa 0 lam N) k.2.2.2.2 t k.1 ≤ 0)
    (hX : |2 * pairKappa 0 lam N *
        Real.log ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ - k.1 ^ 2| ≤ e₁) :
    ‖(Psi lam N k t 0).2 - k.1 • pairNMinus 0 k‖ ≤
      Real.sqrt (pairKappa 0 lam N) *
          (2 * k.2.1 / ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖) +
        (pairKappa 0 lam N * k.2.1 ^ 2 + e₁) / k.1 +
        k.1 * ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) *
            ((‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ : ℂ))⁻¹ -
          Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom
  have hP := isLogPair_logPair (hb rfl)
  simp only at *
  set κ := pairKappa 0 lam N with hκdef
  have core := vel_tail_core_neg hP hκ hp hu hX
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).2 = planeMap A B (lvel (logPair b).2 κ u₀ t p) := rfl
  rw [e1, smul_pairNMinus_eq, ← planeMap_sub', norm_planeMap hA hB hAB, lvel]
  exact core

/-- Backward velocity tail, eventually in `N`, uniformly on `K`, for `h/N ≤ -t ≤ h`. -/
theorem vel_tail_bwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ -t → -t ≤ (N : ℝ) ^ (-H) →
      ‖(Psi lam N k t 0).2 - k.1 • pairNMinus 0 k‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  set η := min (min (1 / 2) (p₁ / 2)) (ε / (6 + p₂)) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hηh : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηp : η ≤ p₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η * (6 + p₂) ≤ ε := by
    have : η ≤ ε / (6 + p₂) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨Cd, hCd, hDir⟩ := dir_neg_le (b₂ := b₂) hb₁
  obtain ⟨⟨c₀, C₀, hc₀, hcC⟩, hRatio⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  obtain ⟨U₂, hU₂⟩ := hRatio η hη0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsl2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hl2
  set a := p₁ ^ 2 / 2 with ha
  set bb := p₂ ^ 2 + p₁ ^ 2 with hbb
  set M := |Real.log a| + |Real.log bb| + 4 + b₂ ^ 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  set W := U + 2 + |U₂| + Cd / η + 2 * b₂ / (η * (c₀ * Real.sqrt (Real.log 2))) with hW
  have hηp₁ : 0 < η * p₁ := mul_pos hη0 hp₁
  filter_upwards [u_asymp (W := W) hlam hH hK hdom hηp₁, eventually_ge_atTop 1,
    (tendsto_order.1 (tendsto_kappa_abs_log hlam)).2 (η * p₁) hηp₁,
    eventually_kappa_le (lam := lam) (lt_min one_pos (div_pos hηp₁ hM0))]
    with N hN hN1 hlogκ hκδ k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have ht : t < 0 := by
    have : 0 < -t := lt_of_lt_of_le (by positivity) ht1
    linarith
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hkp1 := hK1 k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  obtain ⟨hWu, hXu⟩ := hN k hk t (by rwa [abs_of_neg ht]) (by rwa [abs_of_neg ht])
  have hκ1 : pairKappa 0 lam N ≤ 1 := hκδ.trans (min_le_left _ _)
  have hκM : pairKappa 0 lam N * M ≤ η * p₁ := by
    have := hκδ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hM0] at this
  set κ := pairKappa 0 lam N with hκdef
  set u := lu κ k.2.2.2.2 t k.1 with hudef
  have hr := lr_pos κ k.1
  have hdiff : W ≤ k.2.2.2.2 - u := by
    rw [abs_of_neg ht] at hWu
    have e : k.2.2.2.2 - u = -t * Real.sqrt κ / lr κ k.1 := by rw [hudef, lu]; ring
    rw [e, le_div_iff₀ hr]; linarith
  have hCdη : 0 ≤ Cd / η := by positivity
  have hBη : 0 ≤ 2 * b₂ / (η * (c₀ * Real.sqrt (Real.log 2))) := by
    have : 0 ≤ b₂ := hb₁.le.trans (hkb.1.trans hkb.2)
    positivity
  have hu0 := (abs_le.1 hku).2
  have hU₂a := le_abs_self U₂
  have hU₂0 := abs_nonneg U₂
  have hu1 : 1 < -u := by linarith
  have hu_neg : u < 0 := by linarith
  have hu_pos : 0 < -u := by linarith
  rw [abs_of_neg hu_neg] at hXu
  have hP := isLogPair_logPair (hb rfl)
  set Y := (logPair k.2.1).1 with hY
  have hR0 : 0 < ‖Y u‖ := norm_pos_iff.2 (hP.ne u)
  have hρ := hU₂ k.2.1 hkb _ _ hP u (by rw [abs_of_neg hu_neg]; linarith)
  rw [abs_of_neg hu_neg] at hρ
  -- the `log R` error
  obtain ⟨hXa, hXb⟩ := X_window hp₁ hkp1 hkp hηp hXu
  have he₁ := vel_e1_le hκ hu1 hR0 (hρ.trans hηh) hXu (by positivity) hXa hXb
  have hlogκ' : κ * |Real.log κ| ≤ η * p₁ := hlogκ.le
  have hab0 : 0 ≤ |Real.log a| + |Real.log bb| := by positivity
  have hLM : κ * ((|Real.log a| + |Real.log bb|) + 4) ≤ η * p₁ :=
    (kappa_mul_le hκ.le (by rw [hM]; linarith [sq_nonneg b₂])).trans hκM
  have he₁' := e1_budget hlogκ' hLM hηp₁.le
  have hpt := vel_tail_point_neg lam N k (hdom k hk) hκ hu_neg.le he₁
  -- remaining scalar pieces
  have hdir := hDir k.2.1 hkb _ _ hP u hu_neg.le
  have hdir' : Cd / (1 - u) ≤ η := by
    rw [sub_eq_add_neg]
    refine div_one_add_le hη0 hu_pos.le ?_
    have e : η * (Cd / η) = Cd := by field_simp
    have := mul_le_mul_of_nonneg_left (show Cd / η ≤ -u by linarith) hη0.le
    linarith
  have hb2 : k.2.1 ≤ b₂ := hkb.2
  have hb0 : 0 < k.2.1 := hb₁.trans_le hkb.1
  have hκb : κ * k.2.1 ^ 2 ≤ η * p₁ := by
    have : k.2.1 ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ hb0.le hb2 2
    refine (kappa_mul_le hκ.le ?_).trans hκM
    rw [hM]; linarith [abs_nonneg (Real.log a), abs_nonneg (Real.log bb)]
  have h1R := (hcC k.2.1 hkb _ _ hP u).1
  rw [abs_of_neg hu_neg] at h1R
  have hRlow : c₀ * Real.sqrt (Real.log 2) * -u ≤ ‖Y u‖ := R_lower hc₀ hu_pos h1R
  have hBR : 2 * k.2.1 / ‖Y u‖ ≤ η :=
    two_b_div_le (u := -u) (mul_pos hc₀ hsl2) hη0 hR0 hb2 hRlow (by linarith)
  refine hpt.trans ?_
  exact vel_tail_arith hp₁ hkp1 hkp hη0.le hηε (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr hκ1) hBR hκb he₁' (hdir.trans hdir')


end KineticRiesz.Impl.LaneG.I1C2
