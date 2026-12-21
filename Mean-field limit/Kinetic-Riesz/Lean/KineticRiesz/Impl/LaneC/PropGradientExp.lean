module

public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Exponents.Table34
public import KineticRiesz.Exponents.Dim5
public import KineticRiesz.Exponents.Perturb
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open Real KineticRiesz.Exponents

/-- G9b, algebra of eq:Qbound (l.2496, eq:gradpowers l.8554-8557): with `r = N^{-c}`, `h = h₀ r^a`,
`H = N^{-q}`, `M = N^{-m₀}` and `0 < h₀ ≤ 1`, the bound `D(Λ + B + r H^e)` is at most `5 N^{-m}` when the
first five entries of eq:gradpowers are `≤ -m`. -/
theorem grad_bound_le (d : ℕ) (e a q m₀ c h₀ m N : ℝ) (hN : 1 < N) (hh₀ : 0 < h₀) (hh₀1 : h₀ ≤ 1)
    (hpow : ∀ i : Fin 6, i.val < 5 → gradPowers d e a q m₀ c i ≤ -m) :
    let r : ℝ := N ^ (-c)
    let h : ℝ := h₀ * r ^ a
    let H : ℝ := N ^ (-q)
    let M : ℝ := N ^ (-m₀)
    let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
      Real.sqrt (h * H / (N * r))
    let Zp : ℝ := N ^ (-(1 / 2 : ℝ)) * H ^ (-e)
    let Bp : ℝ := N ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
    let Dp : ℝ := Acal d e N r * h ^ 2 * Zp / r
    Dp * (Λ + Bp + r * H ^ e) ≤ 5 * N ^ (-m) := by
  intro r h H M Λ Zp Bp Dp
  obtain ⟨L, rfl⟩ : ∃ L, N = exp L := ⟨log N, (exp_log (by linarith)).symm⟩
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, h₀ = exp ℓ := ⟨log h₀, (exp_log hh₀).symm⟩
  have hL : 0 < L := by rwa [← exp_lt_exp, exp_zero]
  have hℓ : ℓ ≤ 0 := by rwa [← exp_le_exp, exp_zero]
  have ep : ∀ x y : ℝ, exp x ^ y = exp (x * y) := fun x y => (exp_mul x y).symm
  have es : ∀ x : ℝ, Real.sqrt (exp x) = exp (x / 2) := fun x => by
    rw [Real.sqrt_eq_rpow, ep]; ring_nf
  have hr : r = exp (L * -c) := ep _ _
  have hH : H = exp (L * -q) := ep _ _
  have hM : M = exp (L * -m₀) := ep _ _
  have hh : h = exp (ℓ + L * -c * a) := by
    show exp ℓ * r ^ a = _; rw [hr, ep, ← exp_add]
  have hΛ : Λ = exp (-(L + L * -c * ((d - 1) / 2) + (ℓ + L * -c * a) / 2)) + exp (-(L / 2)) +
      exp ((ℓ + L * -c * a + L * -q - (L + L * -c)) / 2) := by
    show 1 / (exp L * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt (exp L) +
      Real.sqrt (h * H / (exp L * r)) = _
    rw [hr, hh, hH, ep, es, es, ← exp_add, ← exp_add, one_div, ← exp_neg, one_div, ← exp_neg,
      ← exp_add]
    rw [← exp_add L, ← exp_sub, es]
  have hB : Bp = exp (L * -(1 / 2) + L * -q * (3 / 2) + L * -m₀ * -(1 - xStar e)) := by
    show exp L ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e)) = _
    rw [hH, hM, ep, ep, ep, ← exp_add, ← exp_add]
  have hD : Dp = exp (L + L * -c * rho d e + 2 * (ℓ + L * -c * a) + (L * -(1 / 2) + L * -q * -e)
      - L * -c) := by
    show exp L * r ^ rho d e * h ^ 2 * (exp L ^ (-(1 / 2 : ℝ)) * H ^ (-e)) / r = _
    rw [hh, hr, hH, ep, ep, ep, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
      ← exp_sub]
    push_cast; ring_nf
  have hT : r * H ^ e = exp (L * -c + L * -q * e) := by rw [hr, hH, ep, ← exp_add]
  rw [hΛ, hB, hD, hT, ep]
  have g : ∀ i : Fin 6, i.val < 5 → gradPowers d e a q m₀ c i * L ≤ -m * L := fun i hi =>
    mul_le_mul_of_nonneg_right (hpow i hi) hL.le
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide)
  have g3 := g 3 (by decide); have g4 := g 4 (by decide)
  simp only [gradPowers, wExp, vExp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g0 g1 g2 g3 g4
  set A := L + L * -c * rho d e + 2 * (ℓ + L * -c * a) + (L * -(1 / 2) + L * -q * -e) - L * -c
  have k : ∀ x : ℝ, A + x ≤ L * -m → exp A * exp x ≤ exp (L * -m) := fun x hx => by
    rw [← exp_add]; exact exp_le_exp.2 hx
  have e0 := k (-(L + L * -c * ((d - 1) / 2) + (ℓ + L * -c * a) / 2)) (by simp only [A]; linarith)
  have e1 := k (-(L / 2)) (by simp only [A]; linarith)
  have e2 := k ((ℓ + L * -c * a + L * -q - (L + L * -c)) / 2) (by simp only [A]; linarith)
  have e3 := k (L * -(1 / 2) + L * -q * (3 / 2) + L * -m₀ * -(1 - xStar e)) (by simp only [A]; linarith)
  have e4 := k (L * -c + L * -q * e) (by simp only [A]; linarith)
  have hx : ∀ x0 x1 x2 x3 x4 : ℝ, exp A * (x0 + x1 + x2 + x3 + x4) =
      exp A * x0 + exp A * x1 + exp A * x2 + exp A * x3 + exp A * x4 := fun _ _ _ _ _ => by ring
  rw [hx]
  linarith

/-- G9a (eq:gradpowers tables, l.8568ff): in the second range (`c ≤ c₁`) of a `d ∈ {3,4,5}` row, the first
five entries of eq:gradpowers are `≤ -m` for a fixed `m > 0` (`d = 5` needs `xs < 1/1000`). -/
theorem grad_table (d : ℕ) (hd35 : 3 ≤ d ∧ d ≤ 5) {e₂ xs ε e a c₀ c₁ c₂ : ℝ}
    (row : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) (hxs : d = 5 → 0 < xs ∧ xs < 1 / 1000) :
    ∃ m > 0, ∀ c q m₀ : ℝ, IsParamsRow d xs c₀ c₁ c q m₀ → c ≤ c₁ →
      ∀ i : Fin 6, i.val < 5 → gradPowers d e a q m₀ c i ≤ -m := by
  rcases row with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, ha, rfl, rfl, rfl⟩ | ⟨hd6, -⟩
  · omega
  · refine ⟨0.00048, by norm_num, fun c q m₀ hp hc i _ => ?_⟩
    rcases hp with ⟨h0, -, hr⟩ | ⟨hlt, -⟩
    · rcases hr with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact (d3_second_range c ⟨h0, hc⟩).2.2.2.1 i
      all_goals norm_num at h
    · exact absurd hc (not_le.2 hlt)
  · refine ⟨0.00042, by norm_num, fun c q m₀ hp hc i _ => ?_⟩
    rcases hp with ⟨h0, -, hr⟩ | ⟨hlt, -⟩
    · rcases hr with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
      · norm_num at h
      · exact (d4_second_range c ⟨h0, hc⟩).2.2.2.1 i
      · norm_num at h
    · exact absurd hc (not_le.2 hlt)
  · obtain ⟨hx0, hx1⟩ := hxs rfl
    refine ⟨xs / 40, by positivity, fun c q m₀ hp hc i _ => ?_⟩
    rcases hp with ⟨h0, -, hr⟩ | ⟨hlt, -⟩
    · rcases hr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩
      · norm_num at h
      · norm_num at h
      · rw [ha]; exact d5_grad xs c hx0 hx1 h0 hc i
    · exact absurd hc (not_le.2 hlt)
  · omega

/-- `N^{-c} = r` for `c = -log r / log N` (the scale exponent of the frozen statement). -/
theorem rpow_neg_logRatio {N r : ℝ} (hN : 1 < N) (hr : 0 < r) :
    N ^ (-(-Real.log r / Real.log N)) = r := by
  have hl : 0 < Real.log N := Real.log_pos hN
  rw [Real.rpow_def_of_pos (by linarith), neg_div, neg_neg, mul_div_cancel₀ _ hl.ne', exp_log hr]

/-- G9c: `5 N^{-m} ≤ N^{-m/2}` for all large `N`. -/
theorem eventually_five_mul_le {m : ℝ} (hm : 0 < m) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 5 * (N : ℝ) ^ (-m) ≤ (N : ℝ) ^ (-(m / 2)) := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(m / 2))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))).and
      (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast h2
  have hsplit : (N : ℝ) ^ (-m) = (N : ℝ) ^ (-(m / 2)) * (N : ℝ) ^ (-(m / 2)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  rw [hsplit]
  have hp : 0 ≤ (N : ℝ) ^ (-(m / 2)) := Real.rpow_nonneg hNpos.le _
  nlinarith

/-- G10b, algebra of eq:Tbound (l.2497-2498, eq:finepowers l.8564-8567): third range `H = h`,
`r = N^{-c}`, `h = h₀ r^a`, `b = bb d e κ N r`. If every entry of `tboundPowsP d e a κ 0 c` is `≤ -γ`, then
`𝒜(Λ + h² + b^{3/2}) ≤ 6 h₀^{-1/2} N^{-γ}`. -/
theorem fine_bound_le (d : ℕ) (e a κ c h₀ γ N : ℝ) (hN : 1 < N) (hh₀ : 0 < h₀) (hh₀1 : h₀ ≤ 1)
    (hpow : ∀ i, tboundPowsP d e a κ 0 c i ≤ -γ) :
    let r : ℝ := N ^ (-c)
    let h : ℝ := h₀ * r ^ a
    let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
      Real.sqrt (h * h / (N * r))
    Acal d e N r * (Λ + h ^ 2 + bb d e κ N r ^ (3 / 2 : ℝ)) ≤ 6 * h₀ ^ (-(1 / 2 : ℝ)) * N ^ (-γ) := by
  intro r h Λ
  obtain ⟨L, rfl⟩ : ∃ L, N = exp L := ⟨log N, (exp_log (by linarith)).symm⟩
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, h₀ = exp ℓ := ⟨log h₀, (exp_log hh₀).symm⟩
  have hL : 0 < L := by rwa [← exp_lt_exp, exp_zero]
  have hℓ : ℓ ≤ 0 := by rwa [← exp_le_exp, exp_zero]
  have ep : ∀ x y : ℝ, exp x ^ y = exp (x * y) := fun x y => (exp_mul x y).symm
  have es : ∀ x : ℝ, Real.sqrt (exp x) = exp (x / 2) := fun x => by
    rw [Real.sqrt_eq_rpow, ep]; ring_nf
  have hr : r = exp (L * -c) := ep _ _
  have hh : h = exp (ℓ + L * -c * a) := by
    show exp ℓ * r ^ a = _; rw [hr, ep, ← exp_add]
  have hΛ : Λ = exp (-(L + L * -c * ((d - 1) / 2) + (ℓ + L * -c * a) / 2)) + exp (-(L / 2)) +
      exp ((ℓ + L * -c * a + (ℓ + L * -c * a) - (L + L * -c)) / 2) := by
    show 1 / (exp L * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt (exp L) +
      Real.sqrt (h * h / (exp L * r)) = _
    rw [hr, hh, ep, es, es, ← exp_add, ← exp_add, one_div, ← exp_neg, one_div, ← exp_neg,
      ← exp_add]
    rw [← exp_add L, ← exp_sub, es]
  have hA : Acal d e (exp L) r = exp (L + L * -c * rho d e) := by
    show exp L * r ^ rho d e = _; rw [hr, ep, ← exp_add]
  have hh2 : h ^ 2 = exp (2 * (ℓ + L * -c * a)) := by rw [hh, ← exp_nat_mul]; push_cast; ring_nf
  have hlam : lam d e κ (exp L) r = exp (-L + L * -c * (1 - alpha d e - κ)) := by
    show (exp L)⁻¹ * r ^ (1 - alpha d e - κ) = _; rw [hr, ep, ← exp_neg, ← exp_add]
  have hb : bb d e κ (exp L) r ^ (3 / 2 : ℝ) ≤
      exp (L * -c * beta e * (3 / 2)) + exp (-L + L * -c * (1 - alpha d e - κ)) := by
    show max (r ^ beta e) (lam d e κ (exp L) r ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ _
    rw [hlam, hr, ep, ep]
    rcases le_total (exp (L * -c * beta e)) (exp ((-L + L * -c * (1 - alpha d e - κ)) * (2 / 3)))
      with hXY | hXY
    · rw [max_eq_right hXY, ep]
      have : (-L + L * -c * (1 - alpha d e - κ)) * (2 / 3) * (3 / 2) =
          -L + L * -c * (1 - alpha d e - κ) := by ring
      rw [this]; exact le_add_of_nonneg_left (exp_pos _).le
    · rw [max_eq_left hXY, ep]; exact le_add_of_nonneg_right (exp_pos _).le
  rw [ep, ep]
  have hA0 : 0 ≤ Acal d e (exp L) r := by rw [hA]; exact (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl (Λ + h ^ 2)) hb) hA0).trans ?_
  rw [hA, hΛ, hh2]
  have g : ∀ i, tboundPowsP d e a κ 0 c i * L ≤ -γ * L := fun i =>
    mul_le_mul_of_nonneg_right (hpow i) hL.le
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5
  simp only [tboundPowsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g0 g1 g2 g3 g4 g5
  set A := L + L * -c * rho d e
  have k : ∀ x : ℝ, A + x ≤ ℓ * -(1 / 2) + L * -γ → exp A * exp x ≤ exp (ℓ * -(1 / 2) + L * -γ) :=
    fun x hx => by rw [← exp_add]; exact exp_le_exp.2 hx
  have hρ : rho d e = (d : ℝ) - ((d : ℝ) / 2 + e) := rfl
  have hα : alpha d e = (d : ℝ) / 2 + e := rfl
  have hxs : xStar e = 1 / 2 - e := rfl
  simp only [hρ, hα, hxs] at g0 g1 g2 g3 g4 g5 ⊢
  have e0 := k (-(L + L * -c * ((d - 1) / 2) + (ℓ + L * -c * a) / 2)) (by simp only [A, hρ]; linarith)
  have e1 := k (-(L / 2)) (by simp only [A, hρ]; linarith)
  have e2 := k ((ℓ + L * -c * a + (ℓ + L * -c * a) - (L + L * -c)) / 2) (by simp only [A, hρ]; linarith)
  have e3 := k (2 * (ℓ + L * -c * a)) (by simp only [A, hρ]; linarith)
  have e4 := k (L * -c * beta e * (3 / 2)) (by simp only [A, hρ]; linarith)
  have e5 := k (-L + L * -c * (1 - ((d : ℝ) / 2 + e) - κ)) (by simp only [A, hρ]; linarith)
  have hx : ∀ x0 x1 x2 x3 x4 x5 : ℝ, exp A * (x0 + x1 + x2 + x3 + (x4 + x5)) =
      exp A * x0 + exp A * x1 + exp A * x2 + exp A * x3 + exp A * x4 + exp A * x5 :=
    fun _ _ _ _ _ _ => by ring
  have hR : 6 * exp (ℓ * -(1 / 2)) * exp (L * -γ) = 6 * exp (ℓ * -(1 / 2) + L * -γ) := by
    rw [exp_add]; ring
  rw [hx, hR]
  linarith

/-- G10a (eq:finepowers tables, l.8568ff, plus `a < 2x_*` and `κ ≤ x_*`): in the third range
(`c₁ < c ≤ c₂`) of a `d ∈ {3,4,5}` row, `tboundPowsP d e a κ 0 c ≤ -γ` for a fixed `γ > 0`, uniformly in
`0 < κ ≤ x_*`. (For `d = 5` the third range is empty.) -/
theorem fine_table (d : ℕ) (hd35 : 3 ≤ d ∧ d ≤ 5) {e₂ xs ε e a c₀ c₁ c₂ : ℝ}
    (row : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ γ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ xStar e → ∀ c q m₀ : ℝ, IsParamsRow d xs c₀ c₁ c q m₀ →
      c₁ < c → c ≤ c₂ → ∀ i, tboundPowsP d e a κ 0 c i ≤ -γ := by
  rcases row with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, -, -, -, rfl, rfl⟩ | ⟨hd6, -⟩
  · omega
  · refine ⟨0.000007, by norm_num, fun κ hκ hκx c q m₀ hp hc1 hc2 => ?_⟩
    have hc0 : (0.703 : ℝ) ≤ c := hc1.le
    simp only [xStar] at hκx
    refine tboundPowsP_le 3 0.402 0.19598 κ 0 c 0.00037 0.000007
      (d3_third_range c ⟨hc0, hc2⟩).2 (by norm_num) (by norm_num) ?_ ?_
    · simp only [xStar]; nlinarith
    · simp only [xStar]; nlinarith
  · refine ⟨0.000005, by norm_num, fun κ hκ hκx c q m₀ hp hc1 hc2 => ?_⟩
    have hc0 : (0.58 : ℝ) ≤ c := hc1.le
    simp only [xStar] at hκx
    refine tboundPowsP_le 4 0.455 0.08998 κ 0 c 0.00046 0.000005
      (d4_third_range c ⟨hc0, hc2⟩).2 (by norm_num) (by norm_num) ?_ ?_
    · simp only [xStar]; nlinarith
    · simp only [xStar]; nlinarith
  · refine ⟨1, one_pos, fun κ _ _ c q m₀ hp hc1 hc2 => ?_⟩
    norm_num at hc1 hc2; linarith
  · omega

end KineticRiesz.Impl.LaneC.PropGradientAux
