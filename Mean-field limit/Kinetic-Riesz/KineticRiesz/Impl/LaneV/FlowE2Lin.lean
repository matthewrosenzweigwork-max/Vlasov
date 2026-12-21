module

public import KineticRiesz.Impl.LaneG.FailFlowE2Inst

/-!
# [FLOW-CD] node V7: the E2 comparison with a time-linear pericentre bound (lane V)

Copy of the staged `FailFlowE2Inst.var2_bound_logcrude` (lane F, R299) with ONE change, R's notice N-1
(Workers/R/REVIEW_F_5D2_E2INST.md): in the `|b|²/|y|³` part of the internal source difference the constant
lower bound `|y| ≥ ρmin` is replaced by the time-linear bound `|y| ≥ ρ ≥ c₁ t`, so
`64 C |y|⁻³ E² t⁴ ≤ 64 C |y|⁻² t² (E² T/c₁)` and the term `E²T²/ρmin` of `A₂` becomes `E²T/c₁` (source l.6584-6586:
"using `|y| ≥ c t/√N`"). `c₁ = √(λ/(N(1+K)))` comes from the barrier (V7b, `barrier_lin`). Generated from the staged
bytes by Workers/V/tools/gen_v7.py (asserted edits). UNCONDITIONAL. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set KineticRiesz KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

section Src

variable {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 4)⁻¹)
include hC0 hC

/-- One internal term, time-linear form: `≤ 64 C ρ⁻² t² (c²N⁴a + cN²E + E²T/c₁)` when `c₁ t ≤ ρ`. -/
theorem src2_term_lin_le {y e a b : Pos d} {ρ ρmin aa c Nn E t T : ℝ} (hρmin : 0 < ρmin)
    (hρmρ : ρmin ≤ ρ) (hy : ρ ≤ ‖y‖) {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁ρ : c₁ * t ≤ ρ) (haa : 0 ≤ aa) (hc : 0 ≤ c) (hE : 0 ≤ E) (ht : t ∈ Icc 0 T)
    (he : ‖e‖ ≤ 2 * (aa * t ^ 2)) (he2 : ‖e‖ ≤ ‖y‖ / 2) (ha : ‖a‖ ≤ c * Nn ^ 2 * ‖y‖)
    (hb : ‖b‖ ≤ 2 * (E * t ^ 2)) :
    ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![a + b, a + b] -
        iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y ![a, a]‖ ≤
      64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T / c₁) := by
  have hρ : 0 < ρ := hρmin.trans_le hρmρ
  have hy' : 0 < ‖y‖ := hρ.trans_le hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy'
  have ht0 : 0 ≤ t := ht.1
  have hT : 0 ≤ T := ht0.trans ht.2
  have hty : t ^ 2 / ‖y‖ ≤ T / c₁ := by
    rw [div_le_div_iff₀ hy' hc₁]
    have h1 : t * (c₁ * t) ≤ t * ‖y‖ := mul_le_mul_of_nonneg_left (hc₁ρ.trans hy) ht0
    have h2 : t * ‖y‖ ≤ T * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
    nlinarith
  refine (src2_term_le hC0 hC hy0 he2).trans ?_
  have hb0 := norm_nonneg b
  have ha0 := norm_nonneg a
  have hiy : (‖y‖ ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hy 2)
  have e1 : 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * (‖a‖ * ‖a‖) ≤ 32 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa) := by
    calc _ ≤ 16 * C * (‖y‖ ^ 4)⁻¹ * (2 * (aa * t ^ 2)) * ((c * Nn ^ 2 * ‖y‖) * (c * Nn ^ 2 * ‖y‖)) := by
          gcongr
      _ = _ := by field_simp; ring
  have e2 : 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖a‖) ≤ 32 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c * Nn ^ 2 * E) := by
    calc _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * (2 * (E * t ^ 2)) * (c * Nn ^ 2 * ‖y‖)) := by gcongr
      _ = _ := by field_simp; ring
  have e3 : 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖b‖) ≤ 64 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (E ^ 2 * T / c₁) := by
    calc _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * (2 * (E * t ^ 2)) * (2 * (E * t ^ 2))) := by gcongr
      _ = 64 * C * (‖y‖ ^ 2)⁻¹ * (E ^ 2 * t ^ 2) * (t ^ 2 / ‖y‖) := by field_simp; ring
      _ ≤ 64 * C * (‖y‖ ^ 2)⁻¹ * (E ^ 2 * t ^ 2) * (T / c₁) := by gcongr
      _ = _ := by ring
  have hsum : 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * (‖a‖ * ‖a‖) + 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * (‖a‖ + ‖b‖)) ≤
      64 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T / c₁) := by
    have hsplit : 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * (‖a‖ + ‖b‖)) =
        8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖a‖) + 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖b‖) := by ring
    have hq1 : 0 ≤ C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa) := by positivity
    have hq2 : 0 ≤ C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c * Nn ^ 2 * E) := by positivity
    nlinarith
  refine hsum.trans ?_
  gcongr

/-- **[V7] (`hSvel` of `var2_bound`, time-linear).** Exact minus isolated second-order source at one time. -/
theorem src2_sub_lin_le {m n : ℕ} {lam aa c Nn ρ ρmin E t T r Ξ : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (haa : 0 ≤ aa) (hE : 0 ≤ E) (hr : 0 < r) (hρmin : 0 < ρmin) (hρmρ : ρmin ≤ ρ) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hc₁ρ : c₁ * t ≤ ρ) (ht : t ∈ Icc 0 T)
    {X G Ux Ug : Config d (m * n)} (j : Fin (m * n))
    (hρg : ∀ j', j' ≠ j → grpOf j' = grpOf j → ρ ≤ ‖(G j).1 - (G j').1‖)
    (hxg : ∀ j, ‖(X j).1 - (G j).1‖ ≤ aa * t ^ 2)
    (hsmall : 4 * (aa * t ^ 2) ≤ ρ)
    (hcrude : ∀ j', j' ≠ j → grpOf j' = grpOf j →
      ‖(Ug j).1 - (Ug j').1‖ ≤ c * Nn ^ 2 * ‖(G j).1 - (G j').1‖)
    (hU : ∀ j, ‖(Ux j).1 - (Ug j).1‖ ≤ E * t ^ 2)
    (hsep : ∀ j', grpOf j' ≠ grpOf j → r ≤ ‖(X j).1 - (X j').1‖)
    (hΞ : ∀ k, ‖(Ux k).1‖ ≤ Ξ) :
    ‖(src2 lam X Ux j).2 - (src2Int lam G Ug j).2‖ ≤
      8 / 3 * C * (c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T / c₁) *
          (t ^ 2 * Mint 0 lam m (m * n) ρ) + 4 * C * lam * (r ^ 3)⁻¹ * Ξ ^ 2 := by
  set Q := c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T / c₁
  have hρ : 0 < ρ := hρmin.trans_le hρmρ
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hcN : 0 ≤ lam / (m * n : ℕ) := by positivity
  set D2 := iteratedFDeriv ℝ 2 (rieszForce (d := d) 0)
  have hΞ0 : 0 ≤ Ξ := (norm_nonneg _).trans (hΞ j)
  rw [src2_snd_eq]
  have hint : ‖(src2Int lam X Ux j).2 - (src2Int lam G Ug j).2‖ ≤
      8 / 3 * C * Q * (t ^ 2 * Mint 0 lam m (m * n) ρ) := by
    simp only [src2Int, ← smul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        ‖D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1] -
          D2 ((G j).1 - (G j').1) ![(Ug j).1 - (Ug j').1, (Ug j).1 - (Ug j').1]‖ ≤
        64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * Q := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      set y : Pos d := (G j).1 - (G j').1
      set e : Pos d := ((X j).1 - (X j').1) - y
      set a : Pos d := (Ug j).1 - (Ug j').1
      set b : Pos d := ((Ux j).1 - (Ux j').1) - a
      have hy := hρg j' hj'.1 hj'.2
      have he : ‖e‖ ≤ 2 * (aa * t ^ 2) := norm_relErr_le hxg j j'
      have he2 : ‖e‖ ≤ ‖y‖ / 2 := by linarith
      have hb : ‖b‖ ≤ 2 * (E * t ^ 2) := norm_relErr_le hU j j'
      have hYe : (X j).1 - (X j').1 = y + e := by simp [e]
      have hUb : (Ux j).1 - (Ux j').1 = a + b := by simp [b]
      rw [hYe, hUb]
      exact src2_term_lin_le hC0 hC hρmin hρmρ hy hc₁ hc₁ρ haa hc hE ht he he2 (hcrude j' hj'.1 hj'.2) hb
    rw [norm_smul, Real.norm_of_nonneg hcN, Mint_zero_eq' lam m (m * n) hρ]
    calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
          (D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1] -
            D2 ((G j).1 - (G j').1) ![(Ug j).1 - (Ug j').1, (Ug j).1 - (Ug j').1])‖
        ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
            64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * Q := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ lam / (m * n : ℕ) * (m * (64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hQ : 0 ≤ Q := by positivity
          gcongr
          exact_mod_cast card_grp_le j
      _ = 8 / 3 * C * Q * (t ^ 2 * (lam / ((m * n : ℕ) : ℝ) * m * 24 * (ρ ^ 2)⁻¹)) := by ring
  have hext : ‖(lam / (m * n : ℕ)) • ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
      D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖ ≤
      4 * C * lam * (r ^ 3)⁻¹ * Ξ ^ 2 := by
    have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
        ‖D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖ ≤
          4 * C * (r ^ 3)⁻¹ * Ξ ^ 2 := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have hx := hsep j' hj'
      have hx0 : (X j).1 - (X j').1 ≠ 0 := norm_pos_iff.1 (hr.trans_le hx)
      have hu : ‖(Ux j).1 - (Ux j').1‖ ≤ 2 * Ξ := (norm_sub_le _ _).trans (by linarith [hΞ j, hΞ j'])
      calc _ ≤ ‖D2 ((X j).1 - (X j').1)‖ * ∏ i, ‖(![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1] :
              Fin 2 → Pos d) i‖ := (D2 _).le_opNorm _
        _ = ‖D2 ((X j).1 - (X j').1)‖ * (‖(Ux j).1 - (Ux j').1‖ * ‖(Ux j).1 - (Ux j').1‖) := by
            simp [Fin.prod_univ_two]
        _ ≤ C * (‖(X j).1 - (X j').1‖ ^ 3)⁻¹ * ((2 * Ξ) * (2 * Ξ)) := by
            gcongr
            exact (hC _ hx0).2.1
        _ ≤ C * (r ^ 3)⁻¹ * ((2 * Ξ) * (2 * Ξ)) := by gcongr
        _ = 4 * C * (r ^ 3)⁻¹ * Ξ ^ 2 := by ring
    have hmn : (0 : ℝ) < (m * n : ℕ) := by
      have := j.pos; exact_mod_cast this
    rw [norm_smul, Real.norm_of_nonneg hcN]
    calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
          D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖
        ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
            4 * C * (r ^ 3)⁻¹ * Ξ ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ lam / (m * n : ℕ) * ((m * n : ℕ) * (4 * C * (r ^ 3)⁻¹ * Ξ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ = 4 * C * lam * (r ^ 3)⁻¹ * Ξ ^ 2 := by field_simp
  calc _ = ‖((src2Int lam X Ux j).2 - (src2Int lam G Ug j).2) + (lam / (m * n : ℕ)) •
        ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
          D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖ := by
        congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hint hext)

end Src

/-- **[V7] E2 with the time-linear pericentre bound** (FLOWCD_D_SPLIT `V7P`; PRD-81 (ii); R's REVIEW_F_5D2_E2INST
N-1). `var2_bound_logcrude` with the extra premise `c₁ t ≤ ρ` and `E²T²/ρmin` replaced by `E²T/c₁`. -/
theorem var2_bound_lin :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {m n : ℕ} {lam T a c Nn r Z₂ K ρmin E Ξ c₁ : ℝ}, 0 < lam → 0 ≤ a → 0 ≤ c → 0 < r →
      0 ≤ Z₂ → 0 ≤ K → 0 ≤ E → 0 < c₁ → ∀ {τ₀ : Fin n → ℝ}, (∀ i, 0 < τ₀ i) → 0 < ρmin →
      ∀ {x g ξ ζ χ ω : ℝ → Config d (m * n)}, χ 0 = ω 0 →
      (∀ t ∈ Icc 0 T, NoCollision (x t)) → (∀ t ∈ Icc 0 T, IntNoColl (g t)) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt χ
        (fderiv ℝ (odeField 0 lam) (x t) (χ t) + src2 lam (x t) (ξ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ω
        (fderiv ℝ (intField 0 lam) (g t) (ω t) + src2Int lam (g t) (ζ t)) (Icc 0 T) t) →
      ∀ {ρ : Fin n → ℝ → ℝ}, (∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t) →
      (∀ i, ∀ t ∈ Icc 0 T, c₁ * t ≤ ρ i t) →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2) →
      (∀ i, ∀ t ∈ Icc 0 T, 4 * (a * t ^ 2) ≤ ρ i t) →
      (∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam m (m * n) (ρ i t) ≤
        1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2) →
      6 * lam * (r ^ 2)⁻¹ * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4 →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ζ t j).1 - (ζ t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ω t j).1 - (ω t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j j', grpOf j' ≠ grpOf j → r ≤ ‖(x t j).1 - (x t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ k, ‖(ω t k).1‖ ≤ Z₂) →
      (∀ t ∈ Icc 0 T, ∀ j, ‖(ξ t j).1 - (ζ t j).1‖ ≤ E * t ^ 2) →
      (∀ t ∈ Icc 0 T, ∀ k, ‖(ξ t k).1‖ ≤ Ξ) →
      ∀ t ∈ Icc 0 T, ∀ j,
        ‖(χ t j).1 - (ω t j).1‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) +
            C₀ * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T / c₁) * (1 + K) +
              lam * (r ^ 3)⁻¹ * Ξ ^ 2) + 6 * lam * (r ^ 2)⁻¹ * Z₂) * Real.exp (K / 2) * t ^ 2 ∧
        ‖(χ t j).2 - (ω t j).2‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) +
            C₀ * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T / c₁) * (1 + K) +
              lam * (r ^ 3)⁻¹ * Ξ ^ 2) + 6 * lam * (r ^ 2)⁻¹ * Z₂) * Real.exp (K / 2) * t := by
  obtain ⟨C, hC0, hC⟩ := exists_kZero_bounds (d := d)
  refine ⟨4 * C, by positivity, ?_⟩
  intro m n lam T a c Nn r Z₂ K ρmin E Ξ c₁ hlam ha hc hr hZ₂ hK hE hc₁ τ₀ hτ₀ hρmin x g ξ ζ χ ω hχ0 hxNC hgNC
    hχ hω ρ hρ hc₁ρ hρg hxg hsmall hMt hLT hcrudeζ hcrudeω hsep hωb hU hΞ
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht
    exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  have hρ0 : ∀ i, ∀ t ∈ Icc 0 T, 0 < ρ i t := fun i t ht => hρmin.trans_le (hρ i t ht)
  have hQ0 : 0 ≤ c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T / c₁ := by positivity
  have hA₁ : 0 ≤ 4 * C * c * Nn ^ 2 * a * (1 + K) := by positivity
  have hA₂ : 0 ≤ 4 * C * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T / c₁) * (1 + K) +
      lam * (r ^ 3)⁻¹ * Ξ ^ 2) := by positivity
  refine var2_bound (A₁ := 4 * C * c * Nn ^ 2 * a * (1 + K))
    (A₂ := 4 * C * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T / c₁) * (1 + K) +
      lam * (r ^ 3)⁻¹ * Ξ ^ 2)) (L := 6 * lam * (r ^ 2)⁻¹) hlam hA₁ hA₂
    (by positivity) hZ₂ hK hτ₀ hρmin hχ0 hxNC hgNC hχ hω (fun _ _ _ => rfl) ?_ hρ ?_ hMt hLT ?_ ?_ hωb
  · -- `hSvel`: exact minus isolated second-order source
    intro t ht j
    have hM := sq_mul_le_of_hMt (hτ₀ (grpOf j)) hK (hMt (grpOf j) t ht)
    refine (src2_sub_lin_le hC0 hC hlam.le hc ha hE hr hρmin (hρ (grpOf j) t ht) hc₁ (hc₁ρ (grpOf j) t ht) ht j
      (fun j' hj' hg => hρg t ht j j' hj' hg) (hxg t ht) (hsmall (grpOf j) t ht)
      (fun j' hj' hg => hcrudeζ t ht j j' hj' hg) (hU t ht) (fun j' hj' => hsep t ht j j' hj')
      (hΞ t ht)).trans ?_
    have h0 : 0 ≤ 8 / 3 * C * (c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T / c₁) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hM h0
    have h2 : 0 ≤ C * (c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T / c₁) * (1 + K) := by positivity
    nlinarith
  · -- internal separation of the exact motion: `ρ/2 ≤ |x_jj'|`
    intro t ht j j' hj' hg
    have h1 := hρg t ht j j' hj' hg
    have h2 := norm_relErr_le (hxg t ht) j j'
    have h3 := hsmall (grpOf j) t ht
    have h4 : ‖(g t j).1 - (g t j').1‖ ≤ ‖(x t j).1 - (x t j').1‖ +
        ‖((x t j).1 - (x t j').1) - ((g t j).1 - (g t j').1)‖ := by
      have := norm_sub_le ((x t j).1 - (x t j').1) (((x t j).1 - (x t j').1) - ((g t j).1 - (g t j').1))
      simpa using this
    linarith
  · -- `hint` with `U := ω`
    intro t ht j
    have hM := sq_mul_le_of_hMt (hτ₀ (grpOf j)) hK (hMt (grpOf j) t ht)
    refine (hint_le_of_logcrude hC0 hC hlam.le hc ha (hρ0 (grpOf j) t ht) j
      (fun j' hj' hg => hρg t ht j j' hj' hg) (hxg t ht) (hsmall (grpOf j) t ht)
      (fun j' hj' hg => hcrudeω t ht j j' hj' hg)).trans ?_
    have h0 : 0 ≤ C * c * Nn ^ 2 * a := by positivity
    have h1 := mul_le_mul_of_nonneg_left hM h0
    have h2 : 0 ≤ C * c * Nn ^ 2 * a * (1 + K) := by positivity
    nlinarith
  · -- `hext` with `U := χ`
    intro t ht j
    exact hext_le_of_sep hlam.le hr j (fun j' hj' => hsep t ht j j' hj')

end KineticRiesz.Impl.LaneV
