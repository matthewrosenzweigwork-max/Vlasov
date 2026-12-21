module

public import KineticRiesz.Impl.LaneG.I1C2Tails
public import KineticRiesz.Impl.LaneG.I1C2Frame
public import KineticRiesz.Impl.LaneG.I1C2Rate

/-!
# I1-C2, node C2-7 (part 6): the position tail of `Psi` at one time (lane F)

Pointwise form of the second line of (e) for `t > 0`: `‖t⁻¹ y(t) - p n₊‖` is bounded by the scalar errors of
`pos_tail_core` at `u = u₀ + t√κ/r₀`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

/-- Real scaling commutes with the planar map. -/
theorem smul_planeMap {d : ℕ} (A B : Pos d) (a : ℝ) (z : ℂ) :
    a • planeMap A B z = planeMap A B ((a : ℂ) * z) := by
  simp only [planeMap, Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_add, smul_smul]

/-- Forward position tail at one time. -/
theorem pos_tail_point {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hdom : IsPairParamDomain 0 k)
    {t e₁ e₂ e₃ : ℝ} (ht : 0 < t) (hκ : 0 < pairKappa 0 lam N)
    (hu1 : 1 < lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)
    (hX : |2 * pairKappa 0 lam N * Real.log (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) - k.1 ^ 2| ≤ e₁)
    (hρ : |‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ /
        (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1 *
          Real.sqrt (2 * Real.log (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1))) - 1| ≤ e₂)
    (hq : |lu (pairKappa 0 lam N) k.2.2.2.2 t k.1 /
        (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1 - k.2.2.2.2) - 1| ≤ e₃)
    (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1) :
    ‖t⁻¹ • (Psi lam N k t 0).1 - k.1 • pairNPlus 0 k‖ ≤
      4 * (e₁ / k.1) + 2 * k.1 * (e₂ + e₃) +
        k.1 * ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) *
            ((‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ : ℂ))⁻¹ -
          Complex.exp (Complex.I * (pairTheta 0 k.2.1 : ℂ))‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom
  have hP := isLogPair_logPair (hb rfl)
  simp only at *
  set κ := pairKappa 0 lam N with hκdef
  have hpos : 0 < lu κ u₀ t p - u₀ := by
    rw [lu, add_sub_cancel_left]; have := lr_pos κ p; positivity
  have core := pos_tail_core hP hκ hp hu1 hpos hX hρ hq he₂ he₃
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).1 = planeMap A B (lpos (logPair b).1 κ u₀ t p) := rfl
  rw [e1, smul_pairNPlus_eq, smul_planeMap, tinv_lpos_eq _ hκ ht.ne', ← planeMap_sub',
    norm_planeMap hA hB hAB]
  exact core

/-- `|u/(u-u₀) - 1| ≤ η` once `|u₀| ≤ U ≤ η (u - u₀)`. -/
theorem ratio_shift_le {u u₀ U η : ℝ} (hpos : 0 < u - u₀) (hU : |u₀| ≤ U) (hUη : U ≤ η * (u - u₀)) :
    |u / (u - u₀) - 1| ≤ η := by
  have e : u / (u - u₀) - 1 = u₀ / (u - u₀) := by field_simp; ring
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith

/-- `C/(1+u) ≤ η` once `C ≤ η u`, `0 < η`, `0 ≤ u`. -/
theorem div_one_add_le {C u η : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (hC : C ≤ η * u) :
    C / (1 + u) ≤ η := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Final arithmetic of the forward position tail. -/
theorem pos_tail_arith {p p₁ p₂ η D ε : ℝ} (hp₁ : 0 < p₁) (hp1 : p₁ ≤ p) (hp2 : p ≤ p₂)
    (hη0 : 0 ≤ η) (hη : η * (4 + 5 * p₂) ≤ ε) (hD : D ≤ η) :
    4 * (η * p₁ / p) + 2 * p * (η + η) + p * D ≤ ε := by
  have hp : 0 < p := hp₁.trans_le hp1
  have a1 : η * p₁ / p ≤ η := by
    rw [div_le_iff₀ hp]; exact mul_le_mul_of_nonneg_left hp1 hη0
  have a2 : p * D ≤ p₂ * η := by
    have : p * D ≤ p * η := mul_le_mul_of_nonneg_left hD hp.le
    have : p * η ≤ p₂ * η := mul_le_mul_of_nonneg_right hp2 hη0
    linarith
  have a3 : 2 * p * (η + η) ≤ 4 * (p₂ * η) := by
    have : p * η ≤ p₂ * η := mul_le_mul_of_nonneg_right hp2 hη0
    linarith
  nlinarith

/-- Forward position tail, eventually in `N`, uniformly on `K`, for `h/N ≤ t ≤ h`. -/
theorem pos_tail_fwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ t → t ≤ (N : ℝ) ^ (-H) →
      ‖t⁻¹ • (Psi lam N k t 0).1 - k.1 • pairNPlus 0 k‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  set η := min 1 (ε / (4 + 5 * p₂)) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (4 + 5 * p₂) ≤ ε := by
    have : η ≤ ε / (4 + 5 * p₂) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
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
  have hρ := hU₂ k.2.1 hkb _ _ (isLogPair_logPair (hb rfl)) u (by rw [abs_of_pos hu_pos]; linarith)
  rw [abs_of_pos hu_pos] at hρ
  have hq : |u / (u - k.2.2.2.2) - 1| ≤ η := by
    refine ratio_shift_le (by linarith) hku ?_
    have e : η * (U / η) = U := by field_simp
    have := mul_le_mul_of_nonneg_left (show U / η ≤ u - k.2.2.2.2 by linarith) hη0.le
    linarith
  have hpt := pos_tail_point lam N k (hdom k hk) ht hκ hu1 hXu hρ hq hη1 hη1
  have hdir := hDir k.2.1 hkb _ _ (isLogPair_logPair (hb rfl)) u hu_pos.le
  have hdir' : Cd / (1 + u) ≤ η := by
    refine div_one_add_le hη0 hu_pos.le ?_
    have e : η * (Cd / η) = Cd := by field_simp
    have := mul_le_mul_of_nonneg_left (show Cd / η ≤ u by linarith) hη0.le
    linarith
  refine hpt.trans ?_
  exact pos_tail_arith hp₁ hkp1 hkp hη0.le hηε (hdir.trans hdir')

/-- `star (e^{iθ}) = e^{-iθ}`. -/
theorem star_exp_I_mul (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

/-- Position over time, backward tail (`u < -1`), by reflection of `pos_tail_core`. -/
theorem pos_tail_core_neg {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y')
    {u u₀ κ p e₁ e₂ e₃ : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hu1 : 1 < -u) (hpos : 0 < u₀ - u)
    (hX : |2 * κ * Real.log (-u) - p ^ 2| ≤ e₁)
    (hρ : |‖Y u‖ / (-u * Real.sqrt (2 * Real.log (-u))) - 1| ≤ e₂)
    (hq : |-u / (u₀ - u) - 1| ≤ e₃) (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1) :
    ‖((Real.sqrt κ / (u - u₀) : ℝ) : ℂ) * Y u -
        (p : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ ≤
      4 * (e₁ / p) + 2 * p * (e₂ + e₃) +
        p * ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ := by
  have hden : -u - -u₀ = u₀ - u := by ring
  have c := pos_tail_core h.reflect (u := -u) (u₀ := -u₀) hκ hp hu1 (by rw [hden]; exact hpos) hX
    (by simpa only [neg_neg, norm_star] using hρ) (by rw [hden]; exact hq) he₂ he₃
  simp only [neg_neg, norm_star] at c
  rw [hden] at c
  have hd : u - u₀ ≠ 0 := by linarith
  have e1 : ((Real.sqrt κ / (u - u₀) : ℝ) : ℂ) * Y u -
      (p : ℂ) * -Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      -star (((Real.sqrt κ / (u₀ - u) : ℝ) : ℂ) * star (Y u) -
        (p : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [star_sub, star_mul', star_mul', star_star, star_exp_I_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [show u₀ - u = -(u - u₀) by ring, div_neg]
    push_cast; ring
  have e2 : Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      star (star (Y u) * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [star_sub, star_mul', star_star, star_exp_I_mul]
    congr 2
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [e1, e2, norm_neg, norm_star, norm_star]
  exact c

/-- Backward position tail at one time (`t < 0`). -/
theorem pos_tail_point_neg {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d)
    (hdom : IsPairParamDomain 0 k) {t e₁ e₂ e₃ : ℝ} (ht : t < 0) (hκ : 0 < pairKappa 0 lam N)
    (hu1 : 1 < -lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)
    (hX : |2 * pairKappa 0 lam N * Real.log (-lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) - k.1 ^ 2| ≤ e₁)
    (hρ : |‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ /
        (-lu (pairKappa 0 lam N) k.2.2.2.2 t k.1 *
          Real.sqrt (2 * Real.log (-lu (pairKappa 0 lam N) k.2.2.2.2 t k.1))) - 1| ≤ e₂)
    (hq : |-lu (pairKappa 0 lam N) k.2.2.2.2 t k.1 /
        (k.2.2.2.2 - lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) - 1| ≤ e₃)
    (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1) :
    ‖t⁻¹ • (Psi lam N k t 0).1 - k.1 • pairNMinus 0 k‖ ≤
      4 * (e₁ / k.1) + 2 * k.1 * (e₂ + e₃) +
        k.1 * ‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) *
            ((‖(logPair k.2.1).1 (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1)‖ : ℂ))⁻¹ -
          Complex.exp (-(Complex.I * (pairTheta 0 k.2.1 : ℂ)))‖ := by
  obtain ⟨p, b, A, B, u₀⟩ := k
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom
  have hP := isLogPair_logPair (hb rfl)
  simp only at *
  set κ := pairKappa 0 lam N with hκdef
  have hpos : 0 < u₀ - lu κ u₀ t p := by
    rw [lu]; have := lr_pos κ p
    have : t * Real.sqrt κ / lr κ p < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht (Real.sqrt_pos.2 hκ)) this
    linarith
  have core := pos_tail_core_neg hP hκ hp hu1 hpos hX hρ hq he₂ he₃
  have e1 : (Psi lam N (p, b, A, B, u₀) t 0).1 = planeMap A B (lpos (logPair b).1 κ u₀ t p) := rfl
  rw [e1, smul_pairNMinus_eq, smul_planeMap, tinv_lpos_eq _ hκ ht.ne, ← planeMap_sub',
    norm_planeMap hA hB hAB]
  exact core

/-- Backward position tail, eventually in `N`, uniformly on `K`, for `h/N ≤ -t ≤ h`. -/
theorem pos_tail_bwd {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ -t → -t ≤ (N : ℝ) ^ (-H) →
      ‖t⁻¹ • (Psi lam N k t 0).1 - k.1 • pairNMinus 0 k‖ ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  set η := min 1 (ε / (4 + 5 * p₂)) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (4 + 5 * p₂) ≤ ε := by
    have : η ≤ ε / (4 + 5 * p₂) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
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
  rw [abs_of_neg hu_neg] at hXu
  have hρ := hU₂ k.2.1 hkb _ _ (isLogPair_logPair (hb rfl)) u (by rw [abs_of_neg hu_neg]; linarith)
  rw [abs_of_neg hu_neg] at hρ
  have hq : |-u / (k.2.2.2.2 - u) - 1| ≤ η := by
    have hpos : 0 < k.2.2.2.2 - u := by linarith
    have e : -u / (k.2.2.2.2 - u) - 1 = -k.2.2.2.2 / (k.2.2.2.2 - u) := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
    have e2 : η * (U / η) = U := by field_simp
    have := mul_le_mul_of_nonneg_left (show U / η ≤ k.2.2.2.2 - u by linarith) hη0.le
    linarith
  have hpt := pos_tail_point_neg lam N k (hdom k hk) ht hκ hu1 hXu hρ hq hη1 hη1
  have hdir := hDir k.2.1 hkb _ _ (isLogPair_logPair (hb rfl)) u hu_neg.le
  have hdir' : Cd / (1 - u) ≤ η := by
    rw [sub_eq_add_neg]
    refine div_one_add_le hη0 (by linarith) ?_
    have e : η * (Cd / η) = Cd := by field_simp
    have := mul_le_mul_of_nonneg_left (show Cd / η ≤ -u by linarith) hη0.le
    linarith
  refine hpt.trans ?_
  exact pos_tail_arith hp₁ hkp1 hkp hη0.le hηε (hdir.trans hdir')

end KineticRiesz.Impl.LaneG.I1C2
