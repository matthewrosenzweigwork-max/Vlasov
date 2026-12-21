module

public import KineticRiesz.Exponents.PerturbDefs
public import KineticRiesz.Exponents.Basic
public import KineticRiesz.Exponents.Table34
public import KineticRiesz.Exponents.Dim5
public import KineticRiesz.Exponents.DimGe6
public import KineticRiesz.Exponents.Dim2

/-!
# Proofs of app:A#perturb (d = 2, 3, 4, 5, ≥ 6) and the lem:fieldder openness nodes

Proof module (author: lane D). Statements: `Workers/D/DECLARATIONS.lean.txt` §V2.4, audited by lane G
(REVIEW_D.md §7, DECLARATION_FIDELITY PASS). Route: each perturbed form is bounded by its base App. A
form (proved in `Table34`, `Dim5`, `DimGe6`, `Dim2`) plus an explicit perturbation in
`t_p - θ`, `δ`, `ξ₀ c`; `z_κ ≤ z` for `κ ≥ 0`; thresholds are explicit or a fixed fraction of the base
margin. Not anchors.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

/-! ### Generic comparison lemmas (perturbed form ≤ base App. A form + explicit perturbation) -/

theorem theta_mul_self (d : ℕ) (hd : d ≠ 0) (e : ℝ) : (d : ℝ) * theta d e = alpha d e := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [theta]; field_simp

theorem eta_eq_one_sub_theta (d : ℕ) (hd : d ≠ 0) (e : ℝ) : eta d e = 1 - theta d e := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [eta, rho, theta, sub_div, div_self h]

theorem zExpK_le_zExp (d : ℕ) (e κ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    zExpK d e κ c ≤ zExp d e c := by
  unfold zExpK zExp
  exact min_le_min le_rfl (by nlinarith [mul_nonneg hκ hc])

theorem zExpK_nonneg (d : ℕ) (e κ c : ℝ) (hβ : 0 ≤ beta e) (hc : 0 ≤ c)
    (h : (alpha d e - 1 + κ) * c ≤ 1) : 0 ≤ zExpK d e κ c := by
  unfold zExpK
  exact le_min (mul_nonneg hβ hc) (by linarith)

theorem scorePowP_le (d : ℕ) (hd : 1 ≤ d) (e a tp κ c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : theta d e ≤ tp) (hP : 0 ≤ 2 - 5 * theta d e / 2) (hκ : 0 ≤ κ)
    (hz : 0 ≤ zExpK d e κ c) :
    scorePowP d e a tp κ c ≤ bPowers d e a c 1 + 3 * (tp - theta d e) := by
  have hθ := theta_mul_self d (by omega) e
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hzz := zExpK_le_zExp d e κ c hκ hc
  have hM0 : 0 ≤ max (2 - 5 * tp / 2) 0 := le_max_right _ _
  have hM1 : max (2 - 5 * tp / 2) 0 ≤ 2 - 5 * theta d e / 2 := max_le (by linarith) hP
  have h1 : max (2 - 5 * tp / 2) 0 * zExpK d e κ c ≤ (2 - 5 * theta d e / 2) * zExp d e c :=
    le_trans (mul_le_mul_of_nonneg_left hzz hM0) (mul_le_mul_of_nonneg_right hM1 (hz.trans hzz))
  have h2 : 0 ≤ c * ((((d : ℝ) - 1) + a) * (tp - theta d e)) :=
    mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  have h3 : c * ((d : ℝ) * theta d e) = c * alpha d e := by rw [hθ]
  have hb : bPowers d e a c 1 = 3 * theta d e - 2 + (theta d e - 1 - a * theta d e) * c
      + (2 - 5 * theta d e / 2) * zExp d e c := rfl
  rw [hb, scorePowP]
  linarith

theorem invSpeedPowP_le (d : ℕ) (hd : 1 ≤ d) (e a tp c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : theta d e ≤ tp) (hP : 0 ≤ (2 - 5 * theta d e / 2) * zExp d e c) :
    invSpeedPowP d e a tp c ≤ bPowers d e a c 1 + 3 * (tp - theta d e) := by
  have hθ := theta_mul_self d (by omega) e
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 ≤ c * ((((d : ℝ) - 1) + a) * (tp - theta d e)) :=
    mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  have h3 : c * ((d : ℝ) * theta d e) = c * alpha d e := by rw [hθ]
  have hb : bPowers d e a c 1 = 3 * theta d e - 2 + (theta d e - 1 - a * theta d e) * c
      + (2 - 5 * theta d e / 2) * zExp d e c := rfl
  rw [hb, invSpeedPowP]
  linarith

theorem coarsePowP_le (d : ℕ) (hd : 1 ≤ d) (hd3 : d ≠ 3) (e a tp c : ℝ) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (ht : theta d e ≤ tp) :
    coarsePowP d e a tp c ≤ basePower d e a c + 3 * (tp - theta d e) := by
  have hθ := theta_mul_self d (by omega) e
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 ≤ c * ((((d : ℝ) - 1) + a) * (tp - theta d e)) :=
    mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  have h3 : c * ((d : ℝ) * theta d e) = c * alpha d e := by rw [hθ]
  simp only [basePower, hd3, ↓reduceIte, coarsePowP]
  linarith

theorem mixedPowP_eq (e a tp c : ℝ) :
    mixedPowP e a tp c = basePower 3 e a c + 2 * (tp - theta 3 e) := by
  simp only [basePower, ↓reduceIte, mixedPowP]; ring

theorem allmomPowP_le (d : ℕ) (e a κ ξ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    allmomPowP d e a κ ξ c ≤ bPowers d e a c 0 + 2 * ξ * c := by
  have := zExpK_le_zExp d e κ c hκ hc
  have hb : bPowers d e a c 0 = -1 / 2 + zExp d e c - (xStar e + a / 2) * c := rfl
  rw [hb, allmomPowP]
  linarith

theorem twoBodyLastP_le (e a κ c c₀ : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    twoBodyLastP e a κ c ≤ twoBodyPowersD2 e a c₀ c 4 := by
  have := max_le_max (le_refl ((1 - a) * c)) (zExpK_le_zExp 2 e κ c hκ hc)
  have hb : twoBodyPowersD2 e a c₀ c 4 = -1 / 2 + (0.46 * alpha 2 e - rho 2 e - a) * c
      + max ((1 - a) * c) (zExp 2 e c) := rfl
  rw [hb, twoBodyLastP]
  linarith

theorem removeprojPowsP_le (d : ℕ) (e a tp q c m γ : ℝ)
    (h1 : midPowers d e a q c 1 ≤ -m) (h2 : midPowers d e a q c 2 ≤ -m)
    (ht : 2 * (tp - theta d e) + γ ≤ m) (hγ : γ ≤ m) :
    ∀ i, removeprojPowsP d e a tp c i ≤ -γ := by
  have h1' : 2 * theta d e - 1 - (rho d e + a) * c ≤ -m := h1
  have h2' : 1 / 2 - (rho d e + 2 * a) * c ≤ -m := h2
  intro i; fin_cases i
  · show 2 * tp - 1 - (rho d e + a) * c ≤ -γ; linarith
  · show 1 / 2 - (rho d e + 2 * a) * c ≤ -γ; linarith

theorem midScorePowP_le (d : ℕ) (hd : d ≠ 0) (e a tp q c : ℝ) (ht : theta d e ≤ tp)
    (hQ : -1 ≤ (1 - a) * c - 1 / 2 - (1 - e) * q) :
    midScorePowP d e a tp q c ≤ midPowers d e a q c 3 + 3 * (tp - theta d e) := by
  have hη := eta_eq_one_sub_theta d hd e
  have h := mul_nonneg (sub_nonneg.2 ht)
    (by linarith : (0 : ℝ) ≤ 2 + 2 * ((1 - a) * c - 1 / 2 - (1 - e) * q))
  have hb : midPowers d e a q c 3 = theta d e - (rho d e + a) * c
      + 2 * eta d e * ((1 - a) * c - 1 / 2 - (1 - e) * q) := rfl
  rw [hb, hη, midScorePowP]
  linarith

theorem shiftPowsP_le (d : ℕ) (e a etaStar δ q m0 c m γ : ℝ)
    (h0 : commonPowers d e a etaStar q m0 c 0 ≤ -m) (h2 : commonPowers d e a etaStar q m0 c 2 ≤ -m)
    (h3 : commonPowers d e a etaStar q m0 c 3 ≤ -m) (h4 : commonPowers d e a etaStar q m0 c 4 ≤ -m)
    (hδ1 : δ + γ ≤ m) (hδ2 : ((d : ℝ) - 1) * δ + γ ≤ m) (hδ3 : δ / 3 + γ ≤ 2 * m) :
    ∀ i, shiftPowsP d e δ q m0 i ≤ -γ := by
  have h0' : -q ≤ -m := h0
  have h2' : -1 - q + alpha d e * m0 ≤ -m := h2
  have h3' : alpha d e * q - 1 ≤ -m := h3
  have h4' : -((d : ℝ) - 1) + (((d : ℝ) - 1) * alpha d e - rho d e) * m0 - ((d : ℝ) - 2) * q
      ≤ -m := h4
  intro i; fin_cases i
  · show -1 + δ - q + alpha d e * m0 ≤ -γ; linarith
  · show -((d : ℝ) - 1) * (1 - δ) + (((d : ℝ) - 1) * alpha d e - rho d e) * m0
      - ((d : ℝ) - 2) * q ≤ -γ
    linarith
  · show -1 + δ + alpha d e * q ≤ -γ; linarith
  · show δ / 3 - 2 * q ≤ -γ; linarith

theorem clipPowsP_le (d : ℕ) (e a ξ q c m γ : ℝ) (h : ∀ i, clipPowers d e a q c i ≤ -m)
    (hξ : 0 ≤ ξ * c) (hm : 2 * (ξ * c) + γ ≤ m) : ∀ i, clipPowsP d e a ξ q c i ≤ -γ := by
  have h0 : uExp d e c + wExp d e a q c - 1 / 2 - (2 - e) * q ≤ -m := h 0
  have h1 : uExp d e c - 2 * q ≤ -m := h 1
  have h2 : uExp d e c - vExp d e a c - q ≤ -m := h 2
  intro i; fin_cases i
  · show uExp d e c + wExp d e a q c - 1 / 2 - (2 - e) * q + ξ * c ≤ -γ; linarith
  · show uExp d e c - 2 * q + 2 * ξ * c ≤ -γ; linarith
  · show uExp d e c - vExp d e a c - q + ξ * c ≤ -γ; linarith

theorem tboundPowsP_le (d : ℕ) (e a κ ξ c m γ : ℝ) (h : ∀ i, finePowers d e a c i ≤ -m)
    (hm : 0 ≤ m) (hξ : ξ * c + γ ≤ m / 2)
    (h5 : -(xStar e - a / 2) * c + ξ * c ≤ -γ) (h6 : -(2 * xStar e - κ) * c + ξ * c ≤ -γ) :
    ∀ i, tboundPowsP d e a κ ξ c i ≤ -γ := by
  have h1 : 1 - (rho d e + 2 * a) * c ≤ -m := h 1
  have h2 : 1 / 2 - rho d e * c ≤ -m := h 2
  have h3 : 1 - (2 * rho d e - 1 + 2 * a) * c ≤ -m := h 3
  have h4 : 1 - (rho d e + 3 * beta e / 2) * c ≤ -m := h 4
  intro i; fin_cases i
  · show 1 - (rho d e + 2 * a) * c + ξ * c ≤ -γ; linarith
  · show 1 / 2 - rho d e * c + ξ * c ≤ -γ; linarith
  · show (1 - (2 * rho d e - 1 + 2 * a) * c) / 2 + ξ * c ≤ -γ; linarith
  · show 1 - (rho d e + 3 * beta e / 2) * c + ξ * c ≤ -γ; linarith
  · exact h5
  · exact h6

theorem exists_even_mul_gt (ξ c₀ : ℝ) (hξ : 0 < ξ) (hc : 1 / 3 ≤ c₀) :
    ∃ j : ℕ, Even j ∧ 1 < j * ξ * c₀ := by
  refine ⟨2 * ⌈3 / ξ⌉₊, even_two_mul _, ?_⟩
  have h1 : 3 / ξ ≤ (⌈3 / ξ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : 3 ≤ (⌈3 / ξ⌉₊ : ℝ) * ξ := by rwa [div_le_iff₀ hξ] at h1
  have h3 := mul_le_mul h2 hc (by norm_num) (by linarith)
  push_cast
  nlinarith

/-- app:A#perturb, d = 3 (SF-1). Thresholds first (shape requested by the coordinator; stronger than
the source order t_p → (δ, κ) → ξ₀); `2ξ₀ ≤ κ` restricts the admissible ξ₀ (l.8423-8424, P22). -/
theorem perturb_d3 : ∃ τ₁ > 0, ∃ δ₁ > 0, ∃ κ₁ > 0, ∃ ξ₁ > 0, ∀ tp δ κ ξ₀ : ℝ,
    theta 3 0.402 < tp → tp < theta 3 0.402 + τ₁ → 0 < δ → δ < δ₁ → 0 < κ → κ < κ₁ →
    0 < ξ₀ → ξ₀ < ξ₁ → 2 * ξ₀ ≤ κ →
    (1 / 2 < tp ∧ tp < 1 ∧
      0.915 * (alpha 3 0.402 - 1 + κ) < 1 ∧ 0 < 2 * xStar 0.402 - κ ∧
      2 * ξ₀ < xStar 0.402 + 0.19598 / 2 ∧ 0 < 4 * xStar 0.402 - κ - 2 * ξ₀ + 0.19598 ∧
      0 < rho 3 0.402 - 2 * 0.402 + 0.19598 - ξ₀ ∧ 0 < 2 * xStar 0.402 - ξ₀ ∧
      0 < rho 3 0.402 / 2 - 0.402 ∧ ∃ j : ℕ, Even j ∧ 1 < j * ξ₀ * 0.38) ∧
    ∃ γ > 0,
      (∀ c ∈ Set.Icc (0 : ℝ) 0.703,
        scorePowP 3 0.402 0.19598 tp κ c ≤ -γ ∧ allmomPowP 3 0.402 0.19598 κ ξ₀ c ≤ -γ) ∧
      (∀ c ∈ Set.Icc (0 : ℝ) 0.38,
        invSpeedPowP 3 0.402 0.19598 tp c ≤ -γ ∧ mixedPowP 0.402 0.19598 tp c ≤ -γ) ∧
      (∀ c ∈ Set.Icc (0.38 : ℝ) 0.703,
        (∀ i, removeprojPowsP 3 0.402 0.19598 tp c i ≤ -γ) ∧
        midScorePowP 3 0.402 0.19598 tp (interp 0.38 0.703 0.441 0.178 c) c ≤ -γ ∧
        (∀ i, shiftPowsP 3 0.402 δ (interp 0.38 0.703 0.441 0.178 c)
            (interp 0.38 0.703 0.742 0.598 c) i ≤ -γ) ∧
        (∀ i, clipPowsP 3 0.402 0.19598 ξ₀ (interp 0.38 0.703 0.441 0.178 c) c i ≤ -γ)) ∧
      (∀ c ∈ Set.Icc (0.703 : ℝ) 0.915,
        (∀ i, shiftPowsP 3 0.402 δ (0.19598 * c) 0.598 i ≤ -γ) ∧
        (∀ i, tboundPowsP 3 0.402 0.19598 κ ξ₀ c i ≤ -γ)) := by
  have hθ : theta 3 0.402 = 0.634 := by norm_num [theta, alpha]
  have hα : alpha 3 0.402 = 1.902 := by norm_num [alpha]
  have hx : xStar 0.402 = 0.098 := by norm_num [xStar]
  have hρ : rho 3 0.402 = 1.098 := by norm_num [rho, alpha]
  have hβ : (0 : ℝ) ≤ beta 0.402 := by norm_num [beta]
  refine ⟨1 / 10 ^ 5, by norm_num, 1 / 10 ^ 5, by norm_num, 1 / 10 ^ 5, by norm_num, 1 / 10 ^ 6,
    by norm_num, ?_⟩
  intro tp δ κ ξ₀ ht0 ht1 hδ0 hδ1 hκ0 hκ1 hξ0 hξ1 hξκ
  rw [hθ] at ht0 ht1
  refine ⟨⟨by linarith, by linarith, by rw [hα]; linarith, by rw [hx]; linarith,
    by rw [hx]; linarith, by rw [hx]; linarith, by rw [hρ]; linarith, by rw [hx]; linarith,
    by rw [hρ]; norm_num, exists_even_mul_gt ξ₀ 0.38 hξ0 (by norm_num)⟩,
    1 / 10 ^ 6, by norm_num, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨hc0, hc1⟩
    have hb : bPowers 3 0.402 0.19598 c 0 ≤ -0.00048 ∧ bPowers 3 0.402 0.19598 c 1 ≤ -0.00048 := by
      rcases le_total c 0.38 with h | h
      · have := (d3_first_range c ⟨hc0, h⟩).1
        exact ⟨by linarith [this 0], by linarith [this 1]⟩
      · have := (d3_second_range c ⟨h, hc1⟩).1
        exact ⟨this 0, this 1⟩
    have hκc : κ * c ≤ 1 / 10 ^ 5 * 0.703 := mul_le_mul hκ1.le hc1 hc0 (by norm_num)
    have hξc : ξ₀ * c ≤ 1 / 10 ^ 6 * 0.703 := mul_le_mul hξ1.le hc1 hc0 (by norm_num)
    have hz : 0 ≤ zExpK 3 0.402 κ c :=
      zExpK_nonneg 3 0.402 κ c hβ hc0 (by rw [hα]; nlinarith)
    have hs := scorePowP_le 3 (by norm_num) 0.402 0.19598 tp κ c (by norm_num) hc0
      (by rw [hθ]; linarith) (by rw [hθ]; norm_num) hκ0.le hz
    have hm := allmomPowP_le 3 0.402 0.19598 κ ξ₀ c hκ0.le hc0
    rw [hθ] at hs
    constructor <;> linarith [hb.1, hb.2]
  · rintro c ⟨hc0, hc1⟩
    obtain ⟨hb, hbase⟩ := d3_first_range c ⟨hc0, hc1⟩
    have hz0 := zExpK_nonneg 3 0.402 0 c hβ hc0 (by rw [hα]; nlinarith)
    rw [zExpK_zero] at hz0
    have hs := invSpeedPowP_le 3 (by norm_num) 0.402 0.19598 tp c (by norm_num) hc0
      (by rw [hθ]; linarith) (mul_nonneg (by rw [hθ]; norm_num) hz0)
    have hm := mixedPowP_eq 0.402 0.19598 tp c
    rw [hθ] at hs hm
    constructor <;> linarith [hb 1]
  · rintro c ⟨hc0, hc1⟩
    obtain ⟨-, hcom, hmid, -, hclip⟩ := d3_second_range c ⟨hc0, hc1⟩
    have hξc : ξ₀ * c ≤ 1 / 10 ^ 6 * 0.703 := mul_le_mul hξ1.le hc1 (by linarith) (by norm_num)
    have hq : interp 0.38 0.703 0.441 0.178 c ≤ 0.441 := by
      have : (c - 0.38) / (0.703 - 0.38) * (0.178 - 0.441) ≤ (0 : ℝ) :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by norm_num)) (by norm_num)
      unfold interp; linarith
    have hms := midScorePowP_le 3 (by norm_num) 0.402 0.19598 tp
      (interp 0.38 0.703 0.441 0.178 c) c (by rw [hθ]; linarith) (by linarith)
    rw [hθ] at hms
    refine ⟨removeprojPowsP_le 3 0.402 0.19598 tp _ c 0.00048 _ (hmid 1) (hmid 2)
        (by rw [hθ]; linarith) (by norm_num), by linarith [hmid 3],
      shiftPowsP_le 3 0.402 0.19598 0.39 δ _ _ c 0.00048 _ (hcom 0) (hcom 2) (hcom 3) (hcom 4)
        (by linarith) (by norm_num; linarith) (by linarith),
      clipPowsP_le 3 0.402 0.19598 ξ₀ _ c 0.00048 _ hclip (mul_nonneg hξ0.le (by linarith))
        (by linarith)⟩
  · rintro c ⟨hc0, hc1⟩
    obtain ⟨hcom, hfine⟩ := d3_third_range c ⟨hc0, hc1⟩
    have hκc : κ * c ≤ 1 / 10 ^ 5 * 0.915 := mul_le_mul hκ1.le hc1 (by linarith) (by norm_num)
    have hξc : ξ₀ * c ≤ 1 / 10 ^ 6 * 0.915 := mul_le_mul hξ1.le hc1 (by linarith) (by norm_num)
    have hξc' : ξ₀ * c ≤ 1 / 10 ^ 6 * c := mul_le_mul_of_nonneg_right hξ1.le (by linarith)
    refine ⟨shiftPowsP_le 3 0.402 0.19598 0.39 δ _ _ c 0.00037 _ (hcom 0) (hcom 2) (hcom 3)
        (hcom 4) (by linarith) (by norm_num; linarith) (by linarith),
      tboundPowsP_le 3 0.402 0.19598 κ ξ₀ c 0.00037 _ hfine (by norm_num) (by linarith)
        (by rw [hx]; linarith) (by rw [hx]; linarith)⟩

/-- app:A#perturb, d = 4 (SF-1). -/
theorem perturb_d4 : ∃ τ₁ > 0, ∃ δ₁ > 0, ∃ κ₁ > 0, ∃ ξ₁ > 0, ∀ tp δ κ ξ₀ : ℝ,
    theta 4 0.455 < tp → tp < theta 4 0.455 + τ₁ → 0 < δ → δ < δ₁ → 0 < κ → κ < κ₁ →
    0 < ξ₀ → ξ₀ < ξ₁ → 2 * ξ₀ ≤ κ →
    (1 / 2 < tp ∧ tp < 1 ∧
      0.65 * (alpha 4 0.455 - 1 + κ) < 1 ∧ 0 < 2 * xStar 0.455 - κ ∧
      2 * ξ₀ < xStar 0.455 + 0.08998 / 2 ∧ 0 < 4 * xStar 0.455 - κ - 2 * ξ₀ + 0.08998 ∧
      0 < rho 4 0.455 - 2 * 0.455 + 0.08998 - ξ₀ ∧ 0 < 2 * xStar 0.455 - ξ₀ ∧
      0 < rho 4 0.455 / 2 - 0.455 ∧ ∃ j : ℕ, Even j ∧ 1 < j * ξ₀ * 0.338) ∧
    ∃ γ > 0,
      (∀ c ∈ Set.Icc (0 : ℝ) 0.58,
        scorePowP 4 0.455 0.08998 tp κ c ≤ -γ ∧ allmomPowP 4 0.455 0.08998 κ ξ₀ c ≤ -γ) ∧
      (∀ c ∈ Set.Icc (0 : ℝ) 0.338, coarsePowP 4 0.455 0.08998 tp c ≤ -γ) ∧
      (∀ c ∈ Set.Icc (0.338 : ℝ) 0.58,
        (∀ i, removeprojPowsP 4 0.455 0.08998 tp c i ≤ -γ) ∧
        midScorePowP 4 0.455 0.08998 tp (interp 0.338 0.58 0.24 0.05265 c) c ≤ -γ ∧
        (∀ i, shiftPowsP 4 0.455 δ (interp 0.338 0.58 0.24 0.05265 c)
            (interp 0.338 0.58 0.489 0.3754 c) i ≤ -γ) ∧
        (∀ i, clipPowsP 4 0.455 0.08998 ξ₀ (interp 0.338 0.58 0.24 0.05265 c) c i ≤ -γ)) ∧
      (∀ c ∈ Set.Icc (0.58 : ℝ) 0.65,
        (∀ i, shiftPowsP 4 0.455 δ (0.08998 * c) 0.3754 i ≤ -γ) ∧
        (∀ i, tboundPowsP 4 0.455 0.08998 κ ξ₀ c i ≤ -γ)) := by
  have hθ : theta 4 0.455 = 0.61375 := by norm_num [theta, alpha]
  have hα : alpha 4 0.455 = 2.455 := by norm_num [alpha]
  have hx : xStar 0.455 = 0.045 := by norm_num [xStar]
  have hρ : rho 4 0.455 = 1.545 := by norm_num [rho, alpha]
  have hβ : (0 : ℝ) ≤ beta 0.455 := by norm_num [beta]
  refine ⟨1 / 10 ^ 5, by norm_num, 1 / 10 ^ 5, by norm_num, 1 / 10 ^ 5, by norm_num, 1 / 10 ^ 6,
    by norm_num, ?_⟩
  intro tp δ κ ξ₀ ht0 ht1 hδ0 hδ1 hκ0 hκ1 hξ0 hξ1 hξκ
  rw [hθ] at ht0 ht1
  refine ⟨⟨by linarith, by linarith, by rw [hα]; linarith, by rw [hx]; linarith,
    by rw [hx]; linarith, by rw [hx]; linarith, by rw [hρ]; linarith, by rw [hx]; linarith,
    by rw [hρ]; norm_num, exists_even_mul_gt ξ₀ 0.338 hξ0 (by norm_num)⟩,
    1 / 10 ^ 6, by norm_num, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨hc0, hc1⟩
    have hb : bPowers 4 0.455 0.08998 c 0 ≤ -0.00038 ∧ bPowers 4 0.455 0.08998 c 1 ≤ -0.00038 := by
      rcases le_total c 0.338 with h | h
      · have := (d4_first_range c ⟨hc0, h⟩).1
        exact ⟨this 0, this 1⟩
      · have := (d4_second_range c ⟨h, hc1⟩).1
        exact ⟨by linarith [this 0], by linarith [this 1]⟩
    have hκc : κ * c ≤ 1 / 10 ^ 5 * 0.58 := mul_le_mul hκ1.le hc1 hc0 (by norm_num)
    have hξc : ξ₀ * c ≤ 1 / 10 ^ 6 * 0.58 := mul_le_mul hξ1.le hc1 hc0 (by norm_num)
    have hz : 0 ≤ zExpK 4 0.455 κ c :=
      zExpK_nonneg 4 0.455 κ c hβ hc0 (by rw [hα]; nlinarith)
    have hs := scorePowP_le 4 (by norm_num) 0.455 0.08998 tp κ c (by norm_num) hc0
      (by rw [hθ]; linarith) (by rw [hθ]; norm_num) hκ0.le hz
    have hm := allmomPowP_le 4 0.455 0.08998 κ ξ₀ c hκ0.le hc0
    rw [hθ] at hs
    constructor <;> linarith [hb.1, hb.2]
  · rintro c ⟨hc0, hc1⟩
    obtain ⟨-, hbase⟩ := d4_first_range c ⟨hc0, hc1⟩
    have hs := coarsePowP_le 4 (by norm_num) (by norm_num) 0.455 0.08998 tp c (by norm_num) hc0
      (by rw [hθ]; linarith)
    rw [hθ] at hs
    linarith
  · rintro c ⟨hc0, hc1⟩
    obtain ⟨-, hcom, hmid, -, hclip⟩ := d4_second_range c ⟨hc0, hc1⟩
    have hξc : ξ₀ * c ≤ 1 / 10 ^ 6 * 0.58 := mul_le_mul hξ1.le hc1 (by linarith) (by norm_num)
    have hq : interp 0.338 0.58 0.24 0.05265 c ≤ 0.24 := by
      have : (c - 0.338) / (0.58 - 0.338) * (0.05265 - 0.24) ≤ (0 : ℝ) :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by norm_num)) (by norm_num)
      unfold interp; linarith
    have hms := midScorePowP_le 4 (by norm_num) 0.455 0.08998 tp
      (interp 0.338 0.58 0.24 0.05265 c) c (by rw [hθ]; linarith) (by linarith)
    rw [hθ] at hms
    refine ⟨removeprojPowsP_le 4 0.455 0.08998 tp _ c 0.00042 _ (hmid 1) (hmid 2)
        (by rw [hθ]; linarith) (by norm_num), by linarith [hmid 3],
      shiftPowsP_le 4 0.455 0.08998 0.5 δ _ _ c 0.00042 _ (hcom 0) (hcom 2) (hcom 3) (hcom 4)
        (by linarith) (by norm_num; linarith) (by linarith),
      clipPowsP_le 4 0.455 0.08998 ξ₀ _ c 0.00042 _ hclip (mul_nonneg hξ0.le (by linarith))
        (by linarith)⟩
  · rintro c ⟨hc0, hc1⟩
    obtain ⟨hcom, hfine⟩ := d4_third_range c ⟨hc0, hc1⟩
    have hκc : κ * c ≤ 1 / 10 ^ 5 * 0.65 := mul_le_mul hκ1.le hc1 (by linarith) (by norm_num)
    have hξc : ξ₀ * c ≤ 1 / 10 ^ 6 * 0.65 := mul_le_mul hξ1.le hc1 (by linarith) (by norm_num)
    have hξc' : ξ₀ * c ≤ 1 / 10 ^ 6 * c := mul_le_mul_of_nonneg_right hξ1.le (by linarith)
    refine ⟨shiftPowsP_le 4 0.455 0.08998 0.5 δ _ _ c 0.00046 _ (hcom 0) (hcom 2) (hcom 3)
        (hcom 4) (by linarith) (by norm_num; linarith) (by linarith),
      tboundPowsP_le 4 0.455 0.08998 κ ξ₀ c 0.00046 _ hfine (by norm_num) (by linarith)
        (by rw [hx]; linarith) (by rw [hx]; linarith)⟩

/-- app:A#perturb, d = 5 (SF-1), after the table prefix of `d5_exponents` (x_* small). -/
theorem perturb_d5 : ∃ x₀ > 0, ∀ x : ℝ, 0 < x → x < x₀ →
    ∃ τ₁ > 0, ∃ δ₁ > 0, ∃ κ₁ > 0, ∃ ξ₁ > 0, ∀ tp δ κ ξ₀ : ℝ,
    theta 5 (1 / 2 - x) < tp → tp < theta 5 (1 / 2 - x) + τ₁ → 0 < δ → δ < δ₁ → 0 < κ → κ < κ₁ →
    0 < ξ₀ → ξ₀ < ξ₁ → 2 * ξ₀ ≤ κ →
    (1 / 2 < tp ∧ tp < 1 ∧
      1 / 2 * (alpha 5 (1 / 2 - x) - 1 + κ) < 1 ∧ 0 < 2 * xStar (1 / 2 - x) - κ ∧
      2 * ξ₀ < xStar (1 / 2 - x) + x / 2 ∧ 0 < 4 * xStar (1 / 2 - x) - κ - 2 * ξ₀ + x ∧
      0 < rho 5 (1 / 2 - x) - 2 * (1 / 2 - x) + x - ξ₀ ∧ 0 < 2 * xStar (1 / 2 - x) - ξ₀ ∧
      0 < rho 5 (1 / 2 - x) / 2 - (1 / 2 - x) ∧ ∃ j : ℕ, Even j ∧ 1 < j * ξ₀ * (1 / 3)) ∧
    ∃ γ > 0,
      (∀ c ∈ Set.Icc (0 : ℝ) (1 / 2),
        scorePowP 5 (1 / 2 - x) x tp κ c ≤ -γ ∧ allmomPowP 5 (1 / 2 - x) x κ ξ₀ c ≤ -γ) ∧
      (∀ c ∈ Set.Icc (0 : ℝ) (1 / 3), coarsePowP 5 (1 / 2 - x) x tp c ≤ -γ) ∧
      (∀ c ∈ Set.Icc (1 / 3 : ℝ) (1 / 2),
        (∀ i, removeprojPowsP 5 (1 / 2 - x) x tp c i ≤ -γ) ∧
        midScorePowP 5 (1 / 2 - x) x tp (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) c ≤ -γ ∧
        (∀ i, shiftPowsP 5 (1 / 2 - x) δ (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c)
            (interp (1 / 3) (1 / 2) (1 / 3) (1 / 4) c) i ≤ -γ) ∧
        (∀ i, clipPowsP 5 (1 / 2 - x) x ξ₀ (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) c i
            ≤ -γ)) := by
  obtain ⟨x₀, hx₀, H⟩ := d5_exponents
  refine ⟨min x₀ (1 / 1000), lt_min hx₀ (by norm_num), fun x hx hxlt => ?_⟩
  have hx1 : x < 1 / 1000 := lt_of_lt_of_le hxlt (min_le_right _ _)
  obtain ⟨-, γb, hγb, hA, hB⟩ := H x hx (lt_of_lt_of_le hxlt (min_le_left _ _))
  have hθ : theta 5 (1 / 2 - x) = (3 - x) / 5 := by rw [theta, alpha]; push_cast; ring
  have hα : alpha 5 (1 / 2 - x) = 3 - x := by rw [alpha]; push_cast; ring
  have hxs : xStar (1 / 2 - x) = x := by rw [xStar]; ring
  have hρ : rho 5 (1 / 2 - x) = 2 + x := by rw [rho, alpha]; push_cast; ring
  have hβ : (0 : ℝ) ≤ beta (1 / 2 - x) := by rw [beta]; linarith
  refine ⟨min (γb / 6) (1 / 100), lt_min (by positivity) (by norm_num), γb / 8, by positivity,
    x / 2, by positivity, min (γb / 2) (1 / 100), lt_min (by positivity) (by norm_num), ?_⟩
  intro tp δ κ ξ₀ ht0 ht1 hδ0 hδ1 hκ0 hκ1 hξ0 hξ1 hξκ
  have hτ1 : tp - theta 5 (1 / 2 - x) < γb / 6 := by
    have := min_le_left (γb / 6) (1 / 100); linarith
  have hτ2 : tp - theta 5 (1 / 2 - x) < 1 / 100 := by
    have := min_le_right (γb / 6) (1 / 100); linarith
  have hξa : ξ₀ < γb / 2 := lt_of_lt_of_le hξ1 (min_le_left _ _)
  have hξb : ξ₀ < 1 / 100 := lt_of_lt_of_le hξ1 (min_le_right _ _)
  rw [hθ] at ht0 hτ1 hτ2
  refine ⟨⟨by linarith, by linarith, by rw [hα]; linarith, by rw [hxs]; linarith,
    by rw [hxs]; linarith, by rw [hxs]; linarith, by rw [hρ]; linarith, by rw [hxs]; linarith,
    by rw [hρ]; linarith, exists_even_mul_gt ξ₀ (1 / 3) hξ0 le_rfl⟩,
    γb / 2, by positivity, ?_, ?_, ?_⟩
  · rintro c ⟨hc0, hc1⟩
    have hb : bPowers 5 (1 / 2 - x) x c 0 ≤ -γb ∧ bPowers 5 (1 / 2 - x) x c 1 ≤ -γb := by
      rcases le_total c (1 / 3) with h | h
      · have := (hA c ⟨hc0, h⟩).1
        exact ⟨this 0, this 1⟩
      · have := (hB c ⟨h, hc1⟩).1
        exact ⟨this 0, this 1⟩
    have hξc : ξ₀ * c ≤ ξ₀ * (1 / 2) := mul_le_mul_of_nonneg_left hc1 hξ0.le
    have hkc : (2 - x + κ) * c ≤ 2 * c := mul_le_mul_of_nonneg_right (by linarith) hc0
    have hz : 0 ≤ zExpK 5 (1 / 2 - x) κ c :=
      zExpK_nonneg 5 (1 / 2 - x) κ c hβ hc0 (by rw [hα]; linarith)
    have hs := scorePowP_le 5 (by norm_num) (1 / 2 - x) x tp κ c hx.le hc0
      (by rw [hθ]; linarith) (by rw [hθ]; linarith) hκ0.le hz
    have hm := allmomPowP_le 5 (1 / 2 - x) x κ ξ₀ c hκ0.le hc0
    rw [hθ] at hs
    constructor <;> linarith [hb.1, hb.2]
  · rintro c ⟨hc0, hc1⟩
    have hbase := (hA c ⟨hc0, hc1⟩).2
    have hs := coarsePowP_le 5 (by norm_num) (by norm_num) (1 / 2 - x) x tp c hx.le hc0
      (by rw [hθ]; linarith)
    rw [hθ] at hs
    linarith
  · rintro c ⟨hc0, hc1⟩
    obtain ⟨-, hcom, hmid, -, hclip⟩ := hB c ⟨hc0, hc1⟩
    have hξc : ξ₀ * c ≤ ξ₀ * (1 / 2) := mul_le_mul_of_nonneg_left hc1 hξ0.le
    have hq : interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c ≤ 1 / 2 := by
      have : (c - 1 / 3) / (1 / 2 - 1 / 3) * (0.6 * x - (1 / 4 + x / 3)) ≤ (0 : ℝ) :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by norm_num)) (by linarith)
      unfold interp; linarith
    have hq2 := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 1 - (1 / 2 - x))
    have hac : 0 ≤ (1 - x) * c := mul_nonneg (by linarith) (by linarith)
    have hms := midScorePowP_le 5 (by norm_num) (1 / 2 - x) x tp
      (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) c (by rw [hθ]; linarith)
      (by linarith)
    rw [hθ] at hms
    refine ⟨removeprojPowsP_le 5 (1 / 2 - x) x tp _ c γb _ (hmid 1) (hmid 2)
        (by rw [hθ]; linarith) (by linarith), by linarith [hmid 3],
      shiftPowsP_le 5 (1 / 2 - x) x (1 / 2) δ _ _ c γb _ (hcom 0) (hcom 2) (hcom 3) (hcom 4)
        (by linarith) (by norm_num; linarith) (by linarith),
      clipPowsP_le 5 (1 / 2 - x) x ξ₀ _ c γb _ hclip (mul_nonneg hξ0.le (by linarith))
        (by linarith)⟩

/-- app:A#perturb, d ≥ 6 (SF-1), after the prefix of `dge6_exponents`. Only the first range exists. -/
theorem perturb_dge6 (d : ℕ) (hd : 6 ≤ d) : ∃ x₀ > 0, ∀ x : ℝ, 0 < x → x < x₀ →
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ τ₁ > 0, ∃ κ₁ > 0, ∃ ξ₁ > 0, ∀ tp κ ξ₀ : ℝ,
    theta d (1 / 2 - x) < tp → tp < theta d (1 / 2 - x) + τ₁ → 0 < κ → κ < κ₁ →
    0 < ξ₀ → ξ₀ < ξ₁ → 2 * ξ₀ ≤ κ →
    (1 / 2 < tp ∧ tp < 1 ∧
      (1 / rho d (1 / 2 - x) + ε) * (alpha d (1 / 2 - x) - 1 + κ) < 1 ∧
      0 < 2 * xStar (1 / 2 - x) - κ ∧ 2 * ξ₀ < xStar (1 / 2 - x) + x / 2) ∧
    ∃ γ > 0, ∀ c ∈ Set.Icc (0 : ℝ) (1 / rho d (1 / 2 - x) + ε),
      scorePowP d (1 / 2 - x) x tp κ c ≤ -γ ∧ coarsePowP d (1 / 2 - x) x tp c ≤ -γ ∧
      allmomPowP d (1 / 2 - x) x κ ξ₀ c ≤ -γ := by
  have hD : (6 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨x₀, hx₀, H⟩ := dge6_exponents d hd
  refine ⟨min x₀ (1 / 1000), lt_min hx₀ (by norm_num), fun x hx hxlt => ?_⟩
  have hx1 : x < 1 / 1000 := lt_of_lt_of_le hxlt (min_le_right _ _)
  obtain ⟨ε₀, hε₀, H2⟩ := H x hx (lt_of_lt_of_le hxlt (min_le_left _ _))
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), fun ε hε hεlt => ?_⟩
  have hε1 : ε < 1 / 2 := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨⟨-, -, -, -, hr2⟩, γb, hγb, hB⟩ := H2 ε hε (lt_of_lt_of_le hεlt (min_le_left _ _))
  have hR : rho d (1 / 2 - x) = (d : ℝ) / 2 - 1 / 2 + x := by rw [rho, alpha]; ring
  have hρpos : 0 < rho d (1 / 2 - x) := by rw [hR]; linarith
  have hα1 : alpha d (1 / 2 - x) - 1 = rho d (1 / 2 - x) - 2 * x := by rw [hR, alpha]; ring
  have hxs : xStar (1 / 2 - x) = x := by rw [xStar]; ring
  have hβ : (0 : ℝ) ≤ beta (1 / 2 - x) := by rw [beta]; linarith
  have hinv : 1 / rho d (1 / 2 - x) ≤ 2 / 5 := by rw [div_le_iff₀ hρpos, hR]; linarith
  have hinv0 : 0 < 1 / rho d (1 / 2 - x) := by positivity
  have hCpos : 0 < 1 / rho d (1 / 2 - x) + ε := by linarith
  have hθd := theta_mul_self d (by omega) (1 / 2 - x)
  have ht : theta d (1 / 2 - x) * d = d / 2 + 1 / 2 - x := by rw [mul_comm, hθd, alpha]; ring
  have ht1 : 1 / 2 ≤ theta d (1 / 2 - x) := by nlinarith
  have ht2 : theta d (1 / 2 - x) ≤ 7 / 12 := by nlinarith
  have hs : 0 < 1 - (1 / rho d (1 / 2 - x) + ε) * (alpha d (1 / 2 - x) - 1) := by linarith
  refine ⟨min (γb / 6) (1 / 100), lt_min (by positivity) (by norm_num),
    min (x / 2) ((1 - (1 / rho d (1 / 2 - x) + ε) * (alpha d (1 / 2 - x) - 1)) /
      (2 * (1 / rho d (1 / 2 - x) + ε))), lt_min (by positivity) (by positivity),
    γb / 4, by positivity, ?_⟩
  intro tp κ ξ₀ ht0 htl hκ0 hκ1 hξ0 hξ1 hξκ
  have hτ1 : tp - theta d (1 / 2 - x) < γb / 6 := by
    have := min_le_left (γb / 6) (1 / 100); linarith
  have hτ2 : tp - theta d (1 / 2 - x) < 1 / 100 := by
    have := min_le_right (γb / 6) (1 / 100); linarith
  have hκa : κ < x / 2 := lt_of_lt_of_le hκ1 (min_le_left _ _)
  have hκb := lt_of_lt_of_le hκ1 (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hκb
  have hCκ : (1 / rho d (1 / 2 - x) + ε) * (alpha d (1 / 2 - x) - 1 + κ) < 1 := by nlinarith
  have hα0 : 0 ≤ alpha d (1 / 2 - x) - 1 + κ := by rw [hα1, hR]; linarith
  refine ⟨⟨by linarith, by linarith, hCκ, by rw [hxs]; linarith, by rw [hxs]; linarith⟩,
    γb / 2, by positivity, ?_⟩
  rintro c ⟨hc0, hc1⟩
  obtain ⟨hb, hbase⟩ := hB c ⟨hc0, hc1⟩
  have hξc : ξ₀ * c ≤ ξ₀ * 1 := mul_le_mul_of_nonneg_left (by linarith) hξ0.le
  have hkc := mul_le_mul_of_nonneg_left hc1 hα0
  have hz : 0 ≤ zExpK d (1 / 2 - x) κ c :=
    zExpK_nonneg d (1 / 2 - x) κ c hβ hc0 (by nlinarith)
  have hsc := scorePowP_le d (by omega) (1 / 2 - x) x tp κ c hx.le hc0 ht0.le (by linarith)
    hκ0.le hz
  have hco := coarsePowP_le d (by omega) (by omega) (1 / 2 - x) x tp c hx.le hc0 ht0.le
  have hm := allmomPowP_le d (1 / 2 - x) x κ ξ₀ c hκ0.le hc0
  refine ⟨by linarith [hb 1], by linarith, by linarith [hb 0]⟩

/-- app:A#perturb, d = 2 (SF-1), after the prefix of `d2_exponents`. Only the first range exists. -/
theorem perturb_d2 : ∃ e₀ < 5 - Real.sqrt 22, ∀ e : ℝ, e₀ < e → e < 5 - Real.sqrt 22 →
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ τ₁ > 0, ∃ κ₁ > 0, ∃ ξ₁ > 0, ∀ tp κ ξ₀ : ℝ,
    theta 2 e < tp → tp < theta 2 e + τ₁ → 0 < κ → κ < κ₁ →
    0 < ξ₀ → ξ₀ < ξ₁ → 2 * ξ₀ ≤ κ →
    (1 / 2 < tp ∧ tp < 1 ∧
      (1 / rho 2 e + ε) * (alpha 2 e - 1 + κ) < 1 ∧ 0 < 2 * xStar e - κ ∧
      0 < (2 * xStar e - ε) - 0.46 * alpha 2 e + alpha 2 e - 1 + κ ∧
      2 * ξ₀ < xStar e + (2 * xStar e - ε) / 2) ∧
    ∃ γ > 0, ∀ c ∈ Set.Icc (0 : ℝ) (1 / rho 2 e + ε),
      scorePowP 2 e (2 * xStar e - ε) tp κ c ≤ -γ ∧ coarsePowP 2 e (2 * xStar e - ε) tp c ≤ -γ ∧
      twoBodyLastP e (2 * xStar e - ε) κ c ≤ -γ ∧ allmomPowP 2 e (2 * xStar e - ε) κ ξ₀ c ≤ -γ := by
  obtain ⟨e₀, he₀, H⟩ := d2_exponents
  obtain ⟨hs1, hs2⟩ := five_sub_sqrt22_bounds
  refine ⟨max e₀ (3 / 10), max_lt he₀ (by linarith), fun e he he' => ?_⟩
  have he3 : 3 / 10 < e := lt_of_le_of_lt (le_max_right _ _) he
  have he1 : e < 0.3096 := by linarith
  obtain ⟨ε₀, hε₀, H2⟩ := H e (lt_of_le_of_lt (le_max_left _ _) he) he'
  refine ⟨min ε₀ (1 / 1000), lt_min hε₀ (by norm_num), fun ε hε hεlt => ?_⟩
  have hε1 : ε < 1 / 1000 := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨⟨ha0, -, -, -, hr2⟩, γb, hγb, hB⟩ := H2 ε hε (lt_of_lt_of_le hεlt (min_le_left _ _))
  have hα : alpha 2 e = 1 + e := by rw [alpha]; push_cast; ring
  have hρ : rho 2 e = 1 - e := by rw [rho, alpha]; push_cast; ring
  have hθ : theta 2 e = (1 + e) / 2 := by rw [theta, alpha]; push_cast; ring
  have hxs : xStar e = 1 / 2 - e := rfl
  have hβ : (0 : ℝ) ≤ beta e := by rw [beta]; linarith
  have hρpos : 0 < rho 2 e := by rw [hρ]; linarith
  have hinv : 1 / rho 2 e ≤ 3 / 2 := by rw [div_le_iff₀ hρpos, hρ]; linarith
  have hinv0 : 0 < 1 / rho 2 e := by positivity
  have hCpos : 0 < 1 / rho 2 e + ε := by linarith
  have hs : 0 < 1 - (1 / rho 2 e + ε) * (alpha 2 e - 1) := by linarith
  refine ⟨min (γb / 6) (1 / 100), lt_min (by positivity) (by norm_num),
    min (1 / 1000) ((1 - (1 / rho 2 e + ε) * (alpha 2 e - 1)) / (2 * (1 / rho 2 e + ε))),
    lt_min (by norm_num) (by positivity), γb / 8, by positivity, ?_⟩
  intro tp κ ξ₀ ht0 htl hκ0 hκ1 hξ0 hξ1 hξκ
  have hτ1 : tp - theta 2 e < γb / 6 := by
    have := min_le_left (γb / 6) (1 / 100); linarith
  have hτ2 : tp - theta 2 e < 1 / 100 := by
    have := min_le_right (γb / 6) (1 / 100); linarith
  have hκa : κ < 1 / 1000 := lt_of_lt_of_le hκ1 (min_le_left _ _)
  have hκb := lt_of_lt_of_le hκ1 (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hκb
  have hCκ : (1 / rho 2 e + ε) * (alpha 2 e - 1 + κ) < 1 := by nlinarith
  have hα0 : 0 ≤ alpha 2 e - 1 + κ := by rw [hα]; linarith
  rw [hθ] at ht0 hτ1 hτ2
  refine ⟨⟨by linarith, by linarith, hCκ, by rw [hxs]; linarith, by rw [hxs, hα]; linarith,
    by rw [hxs]; linarith⟩, γb / 2, by positivity, ?_⟩
  rintro c ⟨hc0, hc1⟩
  obtain ⟨hb, hbase, htb⟩ := hB c ⟨hc0, hc1⟩
  have hξc : ξ₀ * c ≤ ξ₀ * 2 := mul_le_mul_of_nonneg_left (by linarith) hξ0.le
  have hkc := mul_le_mul_of_nonneg_left hc1 hα0
  have hz : 0 ≤ zExpK 2 e κ c := zExpK_nonneg 2 e κ c hβ hc0 (by nlinarith)
  have hsc := scorePowP_le 2 (by norm_num) e (2 * xStar e - ε) tp κ c ha0.le hc0
    (by rw [hθ]; linarith) (by rw [hθ]; linarith) hκ0.le hz
  have hco := coarsePowP_le 2 (by norm_num) (by norm_num) e (2 * xStar e - ε) tp c ha0.le hc0
    (by rw [hθ]; linarith)
  have htw := twoBodyLastP_le e (2 * xStar e - ε) κ c (1 / rho 2 e + ε) hκ0.le hc0
  have hm := allmomPowP_le 2 e (2 * xStar e - ε) κ ξ₀ c hκ0.le hc0
  rw [hθ] at hsc hco
  refine ⟨by linarith [hb 1], by linarith, by linarith [htb 4], by linarith [hb 0]⟩

/-- Separate openness node for lem:fieldder's near-endpoint exponents (P9, P10; l.2285, l.2341-2342,
l.2360-2363; from eq:young): `1/p₀ = (α+1)/d + ε₀`, `1/p = α/d + ε₁`, `1/p₂ = 1 - η_*`. d = 3. -/
theorem fieldder_open_d3 : ∃ ε₀₁ > 0, ∃ ε₁₁ > 0, ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → ε₀ < ε₀₁ → 0 < ε₁ → ε₁ < ε₁₁ →
    alpha 3 0.402 / 3 + ε₁ < (alpha 3 0.402 + 1) / 3 + ε₀ ∧ (alpha 3 0.402 + 1) / 3 + ε₀ < 1 ∧
    (2 * alpha 3 0.402 + 1) / 3 + ε₀ + ε₁ - 2 < -0.39 ∧
    (2 * alpha 3 0.402 + 1) / 3 + ε₀ < 2 - 0.39 ∧ 1 - 0.39 < (alpha 3 0.402 + 1) / 3 + ε₀ := by
  have hα : alpha 3 0.402 = 1.902 := by norm_num [alpha]
  refine ⟨1 / 1000, by norm_num, 1 / 1000, by norm_num, fun ε₀ ε₁ h0 h1 h2 h3 => ?_⟩
  rw [hα]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- Separate openness node for lem:fieldder (P9, P10), d = 4. -/
theorem fieldder_open_d4 : ∃ ε₀₁ > 0, ∃ ε₁₁ > 0, ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → ε₀ < ε₀₁ → 0 < ε₁ → ε₁ < ε₁₁ →
    alpha 4 0.455 / 4 + ε₁ < (alpha 4 0.455 + 1) / 4 + ε₀ ∧ (alpha 4 0.455 + 1) / 4 + ε₀ < 1 ∧
    (2 * alpha 4 0.455 + 1) / 4 + ε₀ + ε₁ - 2 < -(1 / 2) ∧
    (2 * alpha 4 0.455 + 1) / 4 + ε₀ < 2 - 1 / 2 ∧ 1 - 1 / 2 < (alpha 4 0.455 + 1) / 4 + ε₀ := by
  have hα : alpha 4 0.455 = 2.455 := by norm_num [alpha]
  refine ⟨1 / 1000, by norm_num, 1 / 1000, by norm_num, fun ε₀ ε₁ h0 h1 h2 h3 => ?_⟩
  rw [hα]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- Separate openness node for lem:fieldder (P9, P10), d = 5, `x_*` as in `d5_exponents`. -/
theorem fieldder_open_d5 : ∃ x₀ > 0, ∀ x : ℝ, 0 < x → x < x₀ →
    ∃ ε₀₁ > 0, ∃ ε₁₁ > 0, ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → ε₀ < ε₀₁ → 0 < ε₁ → ε₁ < ε₁₁ →
    alpha 5 (1 / 2 - x) / 5 + ε₁ < (alpha 5 (1 / 2 - x) + 1) / 5 + ε₀ ∧
    (alpha 5 (1 / 2 - x) + 1) / 5 + ε₀ < 1 ∧
    (2 * alpha 5 (1 / 2 - x) + 1) / 5 + ε₀ + ε₁ - 2 < -(1 / 2) ∧
    (2 * alpha 5 (1 / 2 - x) + 1) / 5 + ε₀ < 2 - 1 / 2 ∧
    1 - 1 / 2 < (alpha 5 (1 / 2 - x) + 1) / 5 + ε₀ := by
  refine ⟨1 / 1000, by norm_num, fun x hx hx0 => ⟨1 / 1000, by norm_num, 1 / 1000, by norm_num,
    fun ε₀ ε₁ h0 h1 h2 h3 => ?_⟩⟩
  have hα : alpha 5 (1 / 2 - x) = 3 - x := by rw [alpha]; push_cast; ring
  rw [hα]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end KineticRiesz.Exponents
