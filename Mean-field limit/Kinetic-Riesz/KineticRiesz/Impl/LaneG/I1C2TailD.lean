module

public import KineticRiesz.Impl.LaneG.I1C2TailVel

/-!
# I1-C2, node C2-7 (part 8): the `C¹` (frame) reduction of the derivative lines of (e) (lane F)

For fixed `(b, u₀, t)`, `q = (p, A, B) ↦ y'(t)` and `q ↦ p n_σ(q)` are both `planeMap A B (f p)` for scalar
profiles `f`, so the difference of their `q`-derivatives is bounded by the profile difference and the
difference of the `p`-derivatives (`norm_fderiv_planeMap_sub_le`). For the velocity, the `p`-derivative is
`lvelD1`, controlled by `velD_tail_core`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

/-- The planar target profile `p ↦ p c` and its derivative. -/
theorem contDiff_ofReal_mul (c : ℂ) : ContDiff ℝ 2 (fun p : ℝ => (p : ℂ) * c) :=
  Complex.ofRealCLM.contDiff.mul contDiff_const

theorem deriv_ofReal_mul (c : ℂ) (p : ℝ) : deriv (fun p : ℝ => (p : ℂ) * c) p = c := by
  have h := ((hasDerivAt_id p).ofReal_comp).mul_const c
  simp only [id, Complex.ofReal_one, one_mul] at h
  exact h.deriv

/-- Velocity line of (e), `σ = +`, at one time: frame reduction. -/
theorem velD_point_pos {d : ℕ} (lam : ℝ) (N : ℕ) {b : ℝ} (hb : 0 < b) (u₀ t : ℝ)
    (hκ : 0 < pairKappa 0 lam N) (x : ℝ × Pos d × Pos d) (hA : ‖x.2.1‖ = 1) (hB : ‖x.2.2‖ = 1) :
    ‖fderiv ℝ (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).2) x -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNPlus 0 (q.1, b, q.2.1, q.2.2, u₀)) x‖ ≤
      2 * (‖lvel (logPair b).2 (pairKappa 0 lam N) u₀ t x.1 -
            (x.1 : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ +
          ‖lvelD1 (logPair b).1 (pairKappa 0 lam N) u₀ t x.1 -
            Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖) := by
  have hP := isLogPair_logPair hb
  obtain ⟨-, h2⟩ := IsLogPair.contDiff hP
  set c := Complex.exp (Complex.I * (pairTheta 0 b : ℂ)) with hc
  have e1 : (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).2) =
      fun q => planeMap q.2.1 q.2.2 (lvel (logPair b).2 (pairKappa 0 lam N) u₀ t q.1) := rfl
  have e2 : (fun q : ℝ × Pos d × Pos d => q.1 • pairNPlus 0 (q.1, b, q.2.1, q.2.2, u₀)) =
      fun q => planeMap q.2.1 q.2.2 ((fun p : ℝ => (p : ℂ) * c) q.1) := by
    funext q; exact smul_pairNPlus_eq q.1 b q.2.1 q.2.2 u₀
  rw [e1, e2]
  refine (norm_fderiv_planeMap_sub_le (contDiff_lvel h2 _ u₀ t) (contDiff_ofReal_mul c) x hA hB).trans_eq ?_
  rw [deriv_lvel hP hκ, deriv_ofReal_mul]

/-- Velocity line of (e), `σ = -`, at one time: frame reduction. -/
theorem velD_point_neg {d : ℕ} (lam : ℝ) (N : ℕ) {b : ℝ} (hb : 0 < b) (u₀ t : ℝ)
    (hκ : 0 < pairKappa 0 lam N) (x : ℝ × Pos d × Pos d) (hA : ‖x.2.1‖ = 1) (hB : ‖x.2.2‖ = 1) :
    ‖fderiv ℝ (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).2) x -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNMinus 0 (q.1, b, q.2.1, q.2.2, u₀)) x‖ ≤
      2 * (‖lvel (logPair b).2 (pairKappa 0 lam N) u₀ t x.1 -
            (x.1 : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ +
          ‖lvelD1 (logPair b).1 (pairKappa 0 lam N) u₀ t x.1 -
            -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖) := by
  have hP := isLogPair_logPair hb
  obtain ⟨-, h2⟩ := IsLogPair.contDiff hP
  set c := -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) with hc
  have e1 : (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).2) =
      fun q => planeMap q.2.1 q.2.2 (lvel (logPair b).2 (pairKappa 0 lam N) u₀ t q.1) := rfl
  have e2 : (fun q : ℝ × Pos d × Pos d => q.1 • pairNMinus 0 (q.1, b, q.2.1, q.2.2, u₀)) =
      fun q => planeMap q.2.1 q.2.2 ((fun p : ℝ => (p : ℂ) * c) q.1) := by
    funext q; exact smul_pairNMinus_eq q.1 b q.2.1 q.2.2 u₀
  rw [e1, e2]
  refine (norm_fderiv_planeMap_sub_le (contDiff_lvel h2 _ u₀ t) (contDiff_ofReal_mul c) x hA hB).trans_eq ?_
  rw [deriv_lvel hP hκ, deriv_ofReal_mul]

/-- Arithmetic of the velocity-derivative tail. -/
theorem velD_arith {p p₁ p₂ η D ε : ℝ} (hp₁ : 0 < p₁) (hp1 : p₁ ≤ p) (hp2 : p ≤ p₂) (hη0 : 0 ≤ η)
    (hε : 0 < ε) (hηa : 8 * η * (1 + p₂) ≤ p₁) (hηb : 16 * η * (1 + p₂) ≤ ε * p₁) (hηc : 2 * η ≤ ε)
    (hD : D ≤ η) :
    4 * (η * p₁ / p) + 2 * p * (η + η) ≤ p / 2 ∧
      2 * (4 * (η * p₁ / p) + 2 * p * (η + η)) / p + D ≤ ε := by
  have hp : 0 < p := hp₁.trans_le hp1
  have a1 : η * p₁ / p ≤ η := by
    rw [div_le_iff₀ hp]; exact mul_le_mul_of_nonneg_left hp1 hη0
  have a0 : 0 ≤ η * p₁ / p := by positivity
  have a2 : p * η ≤ p₂ * η := mul_le_mul_of_nonneg_right hp2 hη0
  have hS : 4 * (η * p₁ / p) + 2 * p * (η + η) ≤ 4 * η * (1 + p₂) := by nlinarith
  have hS0 : 0 ≤ 4 * (η * p₁ / p) + 2 * p * (η + η) := by positivity
  refine ⟨by nlinarith, ?_⟩
  have a3 : ε * p₁ ≤ ε * p := mul_le_mul_of_nonneg_left hp1 hε.le
  have a4 : 2 * (4 * (η * p₁ / p) + 2 * p * (η + η)) / p ≤ ε / 2 := by
    rw [div_le_iff₀ hp]; nlinarith
  linarith

/-- Velocity-derivative tail (the `(e3)` limit), forward, eventually in `N`, uniformly on `K`,
for `h/N ≤ t ≤ h`: `‖∂_p y'(t) - e^{iθ}‖ ≤ ε`. -/
theorem velD_tail_fwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ t → t ≤ (N : ℝ) ^ (-H) →
      ‖lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  set η := min (min 1 (p₁ / (8 * (1 + p₂)))) (min (ε / 2) (ε * p₁ / (16 * (1 + p₂)))) with hηdef
  have hA0 : 0 < 8 * (1 + p₂) := by positivity
  have hB0 : 0 < 16 * (1 + p₂) := by positivity
  have hη0 : 0 < η := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηa : 8 * η * (1 + p₂) ≤ p₁ := by
    have : η ≤ p₁ / (8 * (1 + p₂)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hA0] at this; linarith
  have hηb : 16 * η * (1 + p₂) ≤ ε * p₁ := by
    have : η ≤ ε * p₁ / (16 * (1 + p₂)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hB0] at this; linarith
  have hηc : 2 * η ≤ ε := by
    have : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  obtain ⟨Cd, hCd, hDir⟩ := dir_pos_le (b₂ := b₂) hb₁
  obtain ⟨-, hRatio⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  obtain ⟨U₂, hU₂⟩ := hRatio η hη0
  set W := U + 2 + |U₂| + Cd / η + U / η with hW
  filter_upwards [u_asymp (W := W) hlam hH hK hdom (mul_pos hη0 hp₁), eventually_ge_atTop 1]
    with N hN hN1 k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht1
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hkp1 := hK1 k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  obtain ⟨hWu, hXu⟩ := hN k hk t (by rwa [abs_of_pos ht]) (by rwa [abs_of_pos ht])
  set κ := pairKappa 0 lam N with hκdef
  set u := lu κ k.2.2.2.2 t k.1 with hudef
  have hr := lr_pos κ k.1
  have hdiff : W ≤ u - k.2.2.2.2 := by
    rw [hudef, lu, add_sub_cancel_left, abs_of_pos ht] at *
    rw [le_div_iff₀ hr]; linarith
  have hCdη : 0 ≤ Cd / η := by positivity
  have hUη : 0 ≤ U / η := by positivity
  have hu0 := (abs_le.1 hku).1
  have hU₂a := le_abs_self U₂
  have hU₂0 := abs_nonneg U₂
  have huW : |U₂| + 2 + Cd / η ≤ u := by linarith
  have hu1 : 1 < u := by linarith
  have hu_pos : 0 < u := by linarith
  rw [abs_of_pos hu_pos] at hXu
  have hP := isLogPair_logPair (hb rfl)
  have hρ := hU₂ k.2.1 hkb _ _ hP u (by rw [abs_of_pos hu_pos]; linarith)
  rw [abs_of_pos hu_pos] at hρ
  have hq : |u / (u - k.2.2.2.2) - 1| ≤ η := by
    refine ratio_shift_le (by linarith) hku ?_
    have e : η * (U / η) = U := by field_simp
    have := mul_le_mul_of_nonneg_left (show U / η ≤ u - k.2.2.2.2 by linarith) hη0.le
    linarith
  have hdir := hDir k.2.1 hkb _ _ hP u hu_pos.le
  have hdir' : Cd / (1 + u) ≤ η := by
    refine div_one_add_le hη0 hu_pos.le ?_
    have e : η * (Cd / η) = Cd := by field_simp
    have := mul_le_mul_of_nonneg_left (show Cd / η ≤ u by linarith) hη0.le
    linarith
  obtain ⟨hsmall, hfin⟩ := velD_arith hp₁ hkp1 hkp hη0.le hε hηa hηb hηc (hdir.trans hdir')
  have core := velD_tail_core hP hκ hp hu1 (by linarith) hXu hρ hq hη1 hη1 hsmall
  rw [lvelD1]
  exact core.trans (by linarith [hdir.trans hdir'])

/-- `logField` commutes with conjugation. -/
theorem logField_star (w : ℂ) : logField 1 (star w) = star (logField 1 w) := by
  rw [logField, logField, norm_star, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- Velocity-derivative core, backward tail (`u < -1`), by reflection of `velD_tail_core`. -/
theorem velD_tail_core_neg {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y')
    {u u₀ κ p e₁ e₂ e₃ : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hu1 : 1 < -u) (hpos : 0 < u₀ - u)
    (hX : |2 * κ * Real.log (-u) - p ^ 2| ≤ e₁)
    (hρ : |‖Y u‖ / (-u * Real.sqrt (2 * Real.log (-u))) - 1| ≤ e₂)
    (hq : |-u / (u₀ - u) - 1| ≤ e₃) (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1)
    (hsmall : 4 * (e₁ / p) + 2 * p * (e₂ + e₃) ≤ p / 2) :
    ‖((Real.sqrt κ * (p / κ) * (u - u₀) : ℝ) : ℂ) * logField 1 (Y u) -
        -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ ≤
      2 * (4 * (e₁ / p) + 2 * p * (e₂ + e₃)) / p +
        ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ := by
  have hden : -u - -u₀ = u₀ - u := by ring
  have c := velD_tail_core h.reflect (u := -u) (u₀ := -u₀) hκ hp hu1 (by rw [hden]; exact hpos) hX
    (by simpa only [neg_neg, norm_star] using hρ) (by rw [hden]; exact hq) he₂ he₃ hsmall
  simp only [neg_neg, norm_star] at c
  rw [hden, logField_star] at c
  have e1 : ((Real.sqrt κ * (p / κ) * (u - u₀) : ℝ) : ℂ) * logField 1 (Y u) -
      -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      -star (((Real.sqrt κ * (p / κ) * (u₀ - u) : ℝ) : ℂ) * star (logField 1 (Y u)) -
        Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [star_sub, star_mul', star_star, star_exp_I_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have e2 : Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      star (star (Y u) * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [star_sub, star_mul', star_star, star_exp_I_mul]
    congr 2
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [e1, e2, norm_neg, norm_star, norm_star]
  exact c

/-- Velocity-derivative tail (the `(e3)` limit), backward, eventually in `N`, uniformly on `K`,
for `h/N ≤ -t ≤ h`: `‖∂_p y'(t) + e^{-iθ}‖ ≤ ε`. -/
theorem velD_tail_bwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ -t → -t ≤ (N : ℝ) ^ (-H) →
      ‖lvelD1 (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        -Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  set η := min (min 1 (p₁ / (8 * (1 + p₂)))) (min (ε / 2) (ε * p₁ / (16 * (1 + p₂)))) with hηdef
  have hA0 : 0 < 8 * (1 + p₂) := by positivity
  have hB0 : 0 < 16 * (1 + p₂) := by positivity
  have hη0 : 0 < η := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηa : 8 * η * (1 + p₂) ≤ p₁ := by
    have : η ≤ p₁ / (8 * (1 + p₂)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hA0] at this; linarith
  have hηb : 16 * η * (1 + p₂) ≤ ε * p₁ := by
    have : η ≤ ε * p₁ / (16 * (1 + p₂)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hB0] at this; linarith
  have hηc : 2 * η ≤ ε := by
    have : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  obtain ⟨Cd, hCd, hDir⟩ := dir_neg_le (b₂ := b₂) hb₁
  obtain ⟨-, hRatio⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  obtain ⟨U₂, hU₂⟩ := hRatio η hη0
  set W := U + 2 + |U₂| + Cd / η + U / η with hW
  filter_upwards [u_asymp (W := W) hlam hH hK hdom (mul_pos hη0 hp₁), eventually_ge_atTop 1]
    with N hN hN1 k hk t ht1 ht2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have ht : t < 0 := by
    have : 0 < -t := lt_of_lt_of_le (by positivity) ht1
    linarith
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hkp1 := hK1 k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  obtain ⟨hWu, hXu⟩ := hN k hk t (by rwa [abs_of_neg ht]) (by rwa [abs_of_neg ht])
  set κ := pairKappa 0 lam N with hκdef
  set u := lu κ k.2.2.2.2 t k.1 with hudef
  have hr := lr_pos κ k.1
  have hdiff : W ≤ k.2.2.2.2 - u := by
    rw [abs_of_neg ht] at hWu
    have e : k.2.2.2.2 - u = -t * Real.sqrt κ / lr κ k.1 := by rw [hudef, lu]; ring
    rw [e, le_div_iff₀ hr]; linarith
  have hCdη : 0 ≤ Cd / η := by positivity
  have hUη : 0 ≤ U / η := by positivity
  have hu0 := (abs_le.1 hku).2
  have hU₂a := le_abs_self U₂
  have hU₂0 := abs_nonneg U₂
  have huW : |U₂| + 2 + Cd / η ≤ -u := by linarith
  have hu1 : 1 < -u := by linarith
  have hu_neg : u < 0 := by linarith
  have hu_pos : 0 < -u := by linarith
  rw [abs_of_neg hu_neg] at hXu
  have hP := isLogPair_logPair (hb rfl)
  have hρ := hU₂ k.2.1 hkb _ _ hP u (by rw [abs_of_neg hu_neg]; linarith)
  rw [abs_of_neg hu_neg] at hρ
  have hq : |-u / (k.2.2.2.2 - u) - 1| ≤ η := by
    have hpos : 0 < k.2.2.2.2 - u := by linarith
    have e : -u / (k.2.2.2.2 - u) - 1 = -k.2.2.2.2 / (k.2.2.2.2 - u) := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
    have e2 : η * (U / η) = U := by field_simp
    have := mul_le_mul_of_nonneg_left (show U / η ≤ k.2.2.2.2 - u by linarith) hη0.le
    linarith
  have hdir := hDir k.2.1 hkb _ _ hP u hu_neg.le
  have hdir' : Cd / (1 - u) ≤ η := by
    rw [sub_eq_add_neg]
    refine div_one_add_le hη0 hu_pos.le ?_
    have e : η * (Cd / η) = Cd := by field_simp
    have := mul_le_mul_of_nonneg_left (show Cd / η ≤ -u by linarith) hη0.le
    linarith
  obtain ⟨hsmall, hfin⟩ := velD_arith hp₁ hkp1 hkp hη0.le hε hηa hηb hηc (hdir.trans hdir')
  have core := velD_tail_core_neg hP hκ hp hu1 (by linarith) hXu hρ hq hη1 hη1 hsmall
  rw [lvelD1]
  exact core.trans (by linarith [hdir.trans hdir'])

/-- The velocity profile gap equals the configuration gap (planar isometry), `σ = +`. -/
theorem lvel_gap_pos {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hdom : IsPairParamDomain 0 k) (t : ℝ) :
    ‖lvel (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        (k.1 : ℂ) * Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ =
      ‖(Psi lam N k t 0).2 - k.1 • pairNPlus 0 k‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨-, -, -, hA, hB, hAB⟩ := hdom
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).2 =
      planeMap A B (lvel (logPair b).2 (pairKappa 0 lam N) u₀ t p) := rfl
  rw [e1, smul_pairNPlus_eq, ← planeMap_sub', norm_planeMap hA hB hAB]

/-- The velocity profile gap equals the configuration gap (planar isometry), `σ = -`. -/
theorem lvel_gap_neg {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hdom : IsPairParamDomain 0 k) (t : ℝ) :
    ‖lvel (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 t k.1 -
        (k.1 : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ =
      ‖(Psi lam N k t 0).2 - k.1 • pairNMinus 0 k‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨-, -, -, hA, hB, hAB⟩ := hdom
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).2 =
      planeMap A B (lvel (logPair b).2 (pairKappa 0 lam N) u₀ t p) := rfl
  rw [e1, smul_pairNMinus_eq, ← planeMap_sub', norm_planeMap hA hB hAB]

/-- Third line of (e), forward: the `q`-derivative of the velocity converges in `C¹`. -/
theorem e3_fwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ t → t ≤ (N : ℝ) ^ (-H) →
      ‖fderiv ℝ
          (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).2)
          (k.1, k.2.2.1, k.2.2.2.1) -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNPlus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2))
          (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [vel_tail_fwd hlam hH hK hdom hε4, velD_tail_fwd hlam hH hK hdom hε4,
    eventually_ge_atTop 1] with N h1 h2 hN1 k hk t ht1 ht2
  obtain ⟨-, -, hb, hA, hB, -⟩ := hdom k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  refine (velD_point_pos lam N (hb rfl) k.2.2.2.2 t hκ (k.1, k.2.2.1, k.2.2.2.1) hA hB).trans ?_
  have a1 := h1 k hk t ht1 ht2
  rw [← lvel_gap_pos lam N k (hdom k hk) t] at a1
  have a2 := h2 k hk t ht1 ht2
  simp only at a1 a2 ⊢
  linarith

/-- Third line of (e), backward. -/
theorem e3_bwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ -t → -t ≤ (N : ℝ) ^ (-H) →
      ‖fderiv ℝ
          (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).2)
          (k.1, k.2.2.1, k.2.2.2.1) -
        fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • pairNMinus 0 (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2))
          (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [vel_tail_bwd hlam hH hK hdom hε4, velD_tail_bwd hlam hH hK hdom hε4,
    eventually_ge_atTop 1] with N h1 h2 hN1 k hk t ht1 ht2
  obtain ⟨-, -, hb, hA, hB, -⟩ := hdom k hk
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN1
  refine (velD_point_neg lam N (hb rfl) k.2.2.2.2 t hκ (k.1, k.2.2.1, k.2.2.2.1) hA hB).trans ?_
  have a1 := h1 k hk t ht1 ht2
  rw [← lvel_gap_neg lam N k (hdom k hk) t] at a1
  have a2 := h2 k hk t ht1 ht2
  simp only at a1 a2 ⊢
  linarith

end KineticRiesz.Impl.LaneG.I1C2
