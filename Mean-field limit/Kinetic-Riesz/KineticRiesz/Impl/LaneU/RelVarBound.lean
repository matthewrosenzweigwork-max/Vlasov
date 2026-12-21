module

public import KineticRiesz.Impl.LaneU.RelVarCore
public import KineticRiesz.Impl.LaneU.RelVarSrc

/-!
# L5 (ChartRelVarP), file 3: the relative source bound and the exponent bookkeeping (lane U)

`relSrc_le`: pointwise bound of the relative source `relSrc` (RelVarCore) from the internal cancellation `intRel_le`
and the tidal bound `extVar_rel_le` (RelVarSrc), with the pair barrier `t² Mint(ρ) ≤ (1+K)/4`.
`relvar_num`: with `P = N`, `h P^1000 = 1`, `B⁻² = P⁶`, `B⁻³ = P⁹`, that bound is `≤ relA0 · P^100 h ‖ζ‖` (pure arithmetic).
Author U.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneU.RelVar

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- **Pointwise bound of the relative source** from: the relative motion error `|e| ≤ a_rel t²` (`≤ |g_rel|/2`),
eq:logcrude `|V_rel| ≤ c_z N² |g_rel|`, the pair barrier `t² Mint(ρ) ≤ (1+K)/4` with `ρ ≤ |g_rel|`, and the tidal
inputs of `extVar_rel_le`. -/
theorem relSrc_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 4)⁻¹)
    {n : ℕ} {lam cz Nn arel Y S r ρ K t : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r) (hρ : 0 < ρ)
    (hcz : 0 ≤ cz) (harel : 0 ≤ arel) {X G U V : Config d (2 * n)} (i : Fin n)
    (hρG : ρ ≤ ‖(G (finProdFinEquiv (0, i))).1 - (G (finProdFinEquiv (1, i))).1‖)
    (he2 : ‖((X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1) -
        ((G (finProdFinEquiv (0, i))).1 - (G (finProdFinEquiv (1, i))).1)‖ ≤
      ‖(G (finProdFinEquiv (0, i))).1 - (G (finProdFinEquiv (1, i))).1‖ / 2)
    (harelb : ‖((X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1) -
        ((G (finProdFinEquiv (0, i))).1 - (G (finProdFinEquiv (1, i))).1)‖ ≤ arel * t ^ 2)
    (hV : ‖(V (finProdFinEquiv (0, i))).1 - (V (finProdFinEquiv (1, i))).1‖ ≤
      cz * Nn ^ 2 * ‖(G (finProdFinEquiv (0, i))).1 - (G (finProdFinEquiv (1, i))).1‖)
    (hM : t ^ 2 * Mint 0 lam 2 (2 * n) ρ ≤ (1 + K) / 4)
    (hsep : ∀ c : Fin 2, ∀ j', grpOf j' ≠ i → r ≤ ‖(X (finProdFinEquiv (c, i))).1 - (X j').1‖)
    (hY : ‖(X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1‖ ≤ Y) (hYr : Y ≤ r / 2)
    (hS : ∀ k, ‖(U k).1‖ ≤ S) :
    ‖relSrc lam X G U V i‖ ≤ C * cz * Nn ^ 2 * arel * (1 + K) / 12 +
      lam * (16 * C * (r ^ 3)⁻¹ * Y * S +
        3 * (r ^ 2)⁻¹ * ‖(U (finProdFinEquiv (0, i))).1 - (U (finProdFinEquiv (1, i))).1‖) := by
  set gr := (G (finProdFinEquiv (0, i))).1 - (G (finProdFinEquiv (1, i))).1 with hgr
  set er := ((X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1) - gr with her
  set c := lam / ((2 * n : ℕ) : ℝ) with hcdef
  have hc : 0 ≤ c := by positivity
  have hgr0 : gr ≠ 0 := norm_pos_iff.1 (hρ.trans_le hρG)
  have hx : (X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1 = gr + er := by
    rw [her]; abel
  have h1 := intRel_le hC0 hC hc hgr0 he2 hV
  rw [← hx] at h1
  have h2 := extVar_rel_le hC0 hC hlam hr X U i hsep hY hYr hS
  unfold relSrc
  refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) h2)
  have hMi : Mint 0 lam 2 (2 * n) ρ = c * 48 * (ρ ^ 2)⁻¹ := by
    rw [Mint_zero_eq' lam 2 (2 * n) hρ, hcdef]; push_cast; ring
  rw [hMi] at hM
  have hinv : (‖gr‖ ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hρG 2)
  have hP : 0 ≤ 16 * C * cz * Nn ^ 2 := by positivity
  have hct : c * (ρ ^ 2)⁻¹ * t ^ 2 ≤ (1 + K) / 192 := by nlinarith
  calc 16 * C * cz * Nn ^ 2 * (c * (‖gr‖ ^ 2)⁻¹) * ‖er‖
      ≤ 16 * C * cz * Nn ^ 2 * (c * (ρ ^ 2)⁻¹) * (arel * t ^ 2) := by gcongr
    _ = 16 * C * cz * Nn ^ 2 * arel * (c * (ρ ^ 2)⁻¹ * t ^ 2) := by ring
    _ ≤ 16 * C * cz * Nn ^ 2 * arel * ((1 + K) / 192) := by gcongr
    _ = C * cz * Nn ^ 2 * arel * (1 + K) / 12 := by ring

/-- `P^k h ≤ 1` for `k ≤ 1000`. -/
theorem pow_mul_h_le_one {P h : ℝ} (hP : 1 ≤ P) (hh : h * P ^ 1000 = 1) (hh0 : 0 < h) {k : ℕ}
    (hk : k ≤ 1000) : P ^ k * h ≤ 1 := by
  have h1 : P ^ k ≤ P ^ 1000 := pow_le_pow_right₀ hP hk
  nlinarith

/-- The constant of the final bound. -/
def relA0 (lam Ck Cc Cw L Cst C₁ Kb E : ℝ) : ℝ :=
  Ck * Cc * L * lam * (2 * Cw + 2 * Cst) * E * (1 + Kb) / 2 +
    16 * lam * Ck * (2 * Cw + 2 * Cst) * (2 + Cc * Cw * L + C₁) + 3 * lam * (2 * Cc * Cw * L + 2 * C₁)

theorem relA0_nonneg {lam Ck Cc Cw L Cst C₁ Kb E : ℝ} (hlam : 0 ≤ lam) (hCk : 0 ≤ Ck) (hCc : 0 ≤ Cc)
    (hCw : 0 ≤ Cw) (hL : 0 ≤ L) (hCst : 0 ≤ Cst) (hC₁ : 0 ≤ C₁) (hKb : 0 ≤ Kb) (hE : 0 ≤ E) :
    0 ≤ relA0 lam Ck Cc Cw L Cst C₁ Kb E := by
  unfold relA0; positivity

/-- **Exponent bookkeeping.** -/
theorem relvar_num {P h lam Ck Cc Cw L Cst C₁ Kb E z Y S V1 : ℝ} (hP : 1 ≤ P) (hh : h * P ^ 1000 = 1)
    (hh0 : 0 < h) (hlam : 0 ≤ lam) (hCk : 0 ≤ Ck) (hCc : 0 ≤ Cc) (hCw : 0 ≤ Cw) (hL : 0 ≤ L) (hCst : 0 ≤ Cst)
    (hC₁ : 0 ≤ C₁) (hKb : 0 ≤ Kb) (hE : 0 ≤ E) (hz : 0 ≤ z)
    (hY : Y ≤ 2 * Cw * h + 2 * (Cst * P ^ 20) * h ^ 2) (hY0 : 0 ≤ Y)
    (hS : S ≤ (1 + h + Cc * P ^ 2 * (Cw * h) * L) * z + C₁ * P ^ 50 * h ^ 2 * z) (hS0 : 0 ≤ S)
    (hV1 : V1 ≤ 2 * (Cc * P ^ 2 * (Cw * h) * L * z) + 2 * C₁ * P ^ 50 * h ^ 2 * z) :
    Ck * (Cc * L * z) * P ^ 2 * (2 * (3 * lam * P ^ 6 * Y) * E) * (1 + Kb) / 12 +
        lam * (16 * Ck * P ^ 9 * Y * S + 3 * P ^ 6 * V1) ≤
      relA0 lam Ck Cc Cw L Cst C₁ Kb E * P ^ 100 * h * z := by
  have hP0 : 0 < P := by linarith
  have h20 := pow_mul_h_le_one hP hh hh0 (k := 20) (by norm_num)
  have h2 := pow_mul_h_le_one hP hh hh0 (k := 2) (by norm_num)
  have h48 := pow_mul_h_le_one hP hh hh0 (k := 48) (by norm_num)
  have h0' := pow_mul_h_le_one hP hh hh0 (k := 0) (by norm_num)
  simp only [pow_zero, one_mul] at h0'
  have hYc : Y ≤ (2 * Cw + 2 * Cst) * h := by
    have : 2 * (Cst * P ^ 20) * h ^ 2 = 2 * Cst * h * (P ^ 20 * h) := by ring
    have h' : 2 * Cst * h * (P ^ 20 * h) ≤ 2 * Cst * h * 1 := by
      apply mul_le_mul_of_nonneg_left h20; positivity
    nlinarith
  have hSc : S ≤ (2 + Cc * Cw * L + C₁) * z := by
    have e1 : Cc * P ^ 2 * (Cw * h) * L = Cc * Cw * L * (P ^ 2 * h) := by ring
    have e2 : C₁ * P ^ 50 * h ^ 2 * z = C₁ * z * (P ^ 2 * h) * (P ^ 48 * h) := by ring
    have i1 : Cc * Cw * L * (P ^ 2 * h) ≤ Cc * Cw * L := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Cc * Cw * L); linarith
    have i2 : C₁ * z * (P ^ 2 * h) * (P ^ 48 * h) ≤ C₁ * z := by
      have hph : 0 ≤ P ^ 2 * h := by positivity
      have a1 : C₁ * z * (P ^ 2 * h) * (P ^ 48 * h) ≤ C₁ * z * (P ^ 2 * h) * 1 :=
        mul_le_mul_of_nonneg_left h48 (by positivity)
      have a2 : C₁ * z * (P ^ 2 * h) ≤ C₁ * z * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    rw [e1] at hS; rw [e2] at hS
    have : (1 + h + Cc * Cw * L * (P ^ 2 * h)) * z ≤ (2 + Cc * Cw * L) * z := by
      apply mul_le_mul_of_nonneg_right _ hz; linarith
    nlinarith
  have hV1c : V1 ≤ (2 * Cc * Cw * L + 2 * C₁) * P ^ 2 * h * z := by
    refine hV1.trans ?_
    have e2 : 2 * C₁ * P ^ 50 * h ^ 2 * z = 2 * C₁ * z * (P ^ 2 * h) * (P ^ 48 * h) := by ring
    have a1 : 2 * C₁ * z * (P ^ 2 * h) * (P ^ 48 * h) ≤ 2 * C₁ * z * (P ^ 2 * h) * 1 :=
      mul_le_mul_of_nonneg_left h48 (by positivity)
    have : 2 * C₁ * z * (P ^ 2 * h) * 1 = 2 * C₁ * P ^ 2 * h * z := by ring
    nlinarith
  have hp8 : P ^ 8 ≤ P ^ 100 := pow_le_pow_right₀ hP (by norm_num)
  have hp9 : P ^ 9 ≤ P ^ 100 := pow_le_pow_right₀ hP (by norm_num)
  have T1 : Ck * (Cc * L * z) * P ^ 2 * (2 * (3 * lam * P ^ 6 * Y) * E) * (1 + Kb) / 12 ≤
      (Ck * Cc * L * lam * (2 * Cw + 2 * Cst) * E * (1 + Kb) / 2) * P ^ 100 * h * z := by
    have e : Ck * (Cc * L * z) * P ^ 2 * (2 * (3 * lam * P ^ 6 * Y) * E) * (1 + Kb) / 12 =
        (Ck * Cc * L * lam * E * (1 + Kb) / 2 * z) * P ^ 8 * Y := by ring
    rw [e]
    have hc0 : 0 ≤ Ck * Cc * L * lam * E * (1 + Kb) / 2 * z := by positivity
    calc (Ck * Cc * L * lam * E * (1 + Kb) / 2 * z) * P ^ 8 * Y
        ≤ (Ck * Cc * L * lam * E * (1 + Kb) / 2 * z) * P ^ 100 * ((2 * Cw + 2 * Cst) * h) := by gcongr
      _ = _ := by ring
  have T2 : lam * (16 * Ck * P ^ 9 * Y * S) ≤
      (16 * lam * Ck * (2 * Cw + 2 * Cst) * (2 + Cc * Cw * L + C₁)) * P ^ 100 * h * z := by
    calc lam * (16 * Ck * P ^ 9 * Y * S) ≤
        lam * (16 * Ck * P ^ 100 * ((2 * Cw + 2 * Cst) * h) * ((2 + Cc * Cw * L + C₁) * z)) := by gcongr
      _ = _ := by ring
  have T3 : lam * (3 * P ^ 6 * V1) ≤ (3 * lam * (2 * Cc * Cw * L + 2 * C₁)) * P ^ 100 * h * z := by
    have hp8' : P ^ 6 * P ^ 2 ≤ P ^ 100 := by rw [← pow_add]; exact pow_le_pow_right₀ hP (by norm_num)
    have hk : 0 ≤ 3 * lam * (2 * Cc * Cw * L + 2 * C₁) * h * z := by positivity
    calc lam * (3 * P ^ 6 * V1) ≤ lam * (3 * P ^ 6 * ((2 * Cc * Cw * L + 2 * C₁) * P ^ 2 * h * z)) := by
          gcongr
      _ = 3 * lam * (2 * Cc * Cw * L + 2 * C₁) * h * z * (P ^ 6 * P ^ 2) := by ring
      _ ≤ 3 * lam * (2 * Cc * Cw * L + 2 * C₁) * h * z * P ^ 100 := mul_le_mul_of_nonneg_left hp8' hk
      _ = _ := by ring
  unfold relA0
  have : lam * (16 * Ck * P ^ 9 * Y * S + 3 * P ^ 6 * V1) =
      lam * (16 * Ck * P ^ 9 * Y * S) + lam * (3 * P ^ 6 * V1) := by ring
  rw [this]
  nlinarith [T1, T2, T3]

end KineticRiesz.Impl.LaneU.RelVar
