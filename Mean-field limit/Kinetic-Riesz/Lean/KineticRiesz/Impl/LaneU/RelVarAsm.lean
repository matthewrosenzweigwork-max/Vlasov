module

public import KineticRiesz.Impl.LaneU.RelVarBound

/-!
# L5 (ChartRelVarP), file 4: the abstract assembly (lane U)

`relvar_assemble`: for one pair `i` of a two-member-group configuration, the differentiated comparison `relvar_twosided`
with the source bound `relSrc_le`, the relative motion error from `pair_rel_twosided`, and the bookkeeping `relvar_num`.
Inputs are stated for general motions `x`, `g` and variations `v`, `ζ`: the barrier data of the isolated pair, the motion
bound `a t²` (`a = Cst N²⁰`), the window `|g_rel| ≤ 2 Cw h`, eq:logcrude for `ζ_rel`, the size of `ζ` and the L4 bound
on `v - ζ`. Output: `‖∂e_rel‖ ≤ 2 relA0 E N^100 h t² z` and the velocity analogue with `|t|`.
Author U.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneU.RelVar

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- The pair barrier implies `t² M ≤ (1 + K)/4`. -/
theorem barrier_le {t τ K M : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ)
    (h : t ^ 2 * M ≤ 1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) : t ^ 2 * M ≤ (1 + K) / 4 := by
  have hd : 0 < (τ ^ 2 + t ^ 2) ^ 2 := by positivity
  have h1 : K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 ≤ K / 4 := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hK (sq_nonneg (τ ^ 2 - t ^ 2))]
  linarith

/-- **Abstract assembly of L5** for the pair `i`. -/
theorem relvar_assemble {n : ℕ} {lam h B X a Cw Cst C₁ Ccr Ck Kb ρmin τ z : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hB : 0 < B) (hX1 : 1 ≤ X) (hhX : h * X ^ 1000 = 1) (hBB : (B ^ 2)⁻¹ = X ^ 6) (hBBB : (B ^ 3)⁻¹ = X ^ 9)
    (hCk0 : 0 ≤ Ck)
    (hCk : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ Ck * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ Ck * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ Ck * (‖y‖ ^ 4)⁻¹)
    (hCcr : 0 ≤ Ccr) (hCw0 : 0 ≤ Cw) (hCst : 0 < Cst) (hC₁ : 0 ≤ C₁) (hKb : 0 ≤ Kb) (hz : 0 ≤ z)
    (hτ : 0 < τ) (hρmin : 0 < ρmin) (ha20 : a = Cst * X ^ 20) (hYB : 2 * (Cw + Cst) * h ≤ B / 2)
    {x g v ζ : ℝ → Config d (2 * n)} {ρ : ℝ → ℝ} (i : Fin n)
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t)) (hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t))
    (hx : ∀ t ∈ Icc (-h) h, HasDerivWithinAt x (odeField 0 lam (x t)) (Icc (-h) h) t)
    (hg : ∀ t ∈ Icc (-h) h, HasDerivWithinAt g (intField 0 lam (g t)) (Icc (-h) h) t)
    (h0 : x 0 = g 0)
    (hv : ∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t)
    (hζ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc (-h) h) t)
    (hv0 : v 0 = ζ 0)
    (hρ : ∀ t ∈ Icc (-h) h, ρmin ≤ ρ t)
    (hρg : ∀ t ∈ Icc (-h) h, ρ t ≤ ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖)
    (hxg : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2)
    (hsm : ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρ t)
    (hMt : ∀ t ∈ Icc (-h) h, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ t) ≤
      1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hsep : ∀ t ∈ Icc (-h) h, ∀ c : Fin 2, ∀ j', grpOf j' ≠ i →
      B ≤ ‖(x t (finProdFinEquiv (c, i))).1 - (x t j').1‖)
    (hgrn : ∀ t ∈ Icc (-h) h, ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖ ≤ 2 * (Cw * h))
    (hcr : ∀ t ∈ Icc (-h) h, ‖(ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1‖ ≤ (Ccr * z) * X ^ 2 * ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖)
    (hζb : ∀ t ∈ Icc (-h) h, ∀ k, ‖(ζ t k).1‖ ≤ (1 + h + Ccr * X ^ 2 * (Cw * h) * 1) * z)
    (hL4 : ∀ t ∈ Icc (-h) h, ∀ j, ‖(v t j).1 - (ζ t j).1‖ ≤ C₁ * X ^ 50 * h ^ 2 * z) :
    ∀ t ∈ Icc (-h) h,
      ‖((v t (finProdFinEquiv (0, i))).1 - (v t (finProdFinEquiv (1, i))).1) - ((ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1)‖ ≤
        2 * relA0 lam Ck Ccr Cw 1 Cst C₁ Kb (Real.exp (Kb / 2)) * Real.exp (Kb / 2) * X ^ 100 * h * t ^ 2 * z ∧
      ‖((v t (finProdFinEquiv (0, i))).2 - (v t (finProdFinEquiv (1, i))).2) - ((ζ t (finProdFinEquiv (0, i))).2 - (ζ t (finProdFinEquiv (1, i))).2)‖ ≤
        2 * relA0 lam Ck Ccr Cw 1 Cst C₁ Kb (Real.exp (Kb / 2)) * Real.exp (Kb / 2) * X ^ 100 * h * |t| * z := by
  set E := Real.exp (Kb / 2) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have ha : 0 ≤ a := by rw [ha20]; positivity
  have hxgr : ∀ t ∈ Icc (-h) h,
      ‖((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1) - ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1)‖ ≤ 2 * (a * t ^ 2) := by
    intro t ht
    have hid : ((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1) - ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1) =
        ((x t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (0, i))).1) - ((x t (finProdFinEquiv (1, i))).1 - (g t (finProdFinEquiv (1, i))).1) := by abel
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    linarith [hxg t ht (finProdFinEquiv (0, i)), hxg t ht (finProdFinEquiv (1, i))]
  have hρx : ∀ t ∈ Icc (-h) h, ρ t / 2 ≤ ‖(x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1‖ := by
    intro t ht
    have h1 := norm_sub_norm_le ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1) ((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1)
    have h2 := norm_sub_rev ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1) ((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1)
    linarith [hxgr t ht, hρg t ht, hsm t ht]
  set Y := 2 * Cw * h + 2 * (Cst * X ^ 20) * h ^ 2 with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY : ∀ t ∈ Icc (-h) h, ‖(x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1‖ ≤ Y := by
    intro t ht
    have ht2 : t ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
    have h1 := norm_le_insert' ((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1) ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1)
    have h2 : a * t ^ 2 ≤ a * h ^ 2 := by gcongr
    have h3 : a * h ^ 2 = Cst * X ^ 20 * h ^ 2 := by rw [ha20]
    linarith [hxgr t ht, hgrn t ht]
  have hYr : Y ≤ B / 2 := by
    have hX20h : X ^ 20 * h ≤ 1 := pow_mul_h_le_one hX1 hhX hh (by norm_num)
    have h1 : 2 * (Cst * X ^ 20) * h ^ 2 ≤ 2 * Cst * h := by
      have : 2 * (Cst * X ^ 20) * h ^ 2 = 2 * Cst * h * (X ^ 20 * h) := by ring
      rw [this]
      have h2 : 0 ≤ 2 * Cst * h := by positivity
      nlinarith
    linarith
  have harel := pair_rel_twosided hlam hh.le hB hKb hτ hρmin i hx hg h0 hρ hρg hxg hsm hsep hY hMt
  set S := (1 + h + Ccr * X ^ 2 * (Cw * h) * 1) * z + C₁ * X ^ 50 * h ^ 2 * z with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hS : ∀ t ∈ Icc (-h) h, ∀ j, ‖(v t j).1‖ ≤ S := by
    intro t ht j
    have h1 := norm_le_insert' (v t j).1 (ζ t j).1
    linarith [hζb t ht j, hL4 t ht j]
  have hV1 : ∀ t ∈ Icc (-h) h, ‖(v t (finProdFinEquiv (0, i))).1 - (v t (finProdFinEquiv (1, i))).1‖ ≤
      2 * (Ccr * X ^ 2 * (Cw * h) * 1 * z) + 2 * C₁ * X ^ 50 * h ^ 2 * z := by
    intro t ht
    have hid : (v t (finProdFinEquiv (0, i))).1 - (v t (finProdFinEquiv (1, i))).1 = ((ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1) +
        ((v t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (0, i))).1) - ((v t (finProdFinEquiv (1, i))).1 - (ζ t (finProdFinEquiv (1, i))).1) := by abel
    rw [hid]
    have h1 := hcr t ht
    have h2 := hgrn t ht
    have h1' : ‖(ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1‖ ≤ 2 * (Ccr * X ^ 2 * (Cw * h) * 1 * z) := by
      refine h1.trans ?_
      have : 0 ≤ Ccr * z * X ^ 2 := by positivity
      calc Ccr * z * X ^ 2 * ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖ ≤ Ccr * z * X ^ 2 * (2 * (Cw * h)) := by gcongr
        _ = _ := by ring
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_add_le ((ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1) ((v t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (0, i))).1)
    linarith [hL4 t ht (finProdFinEquiv (0, i)), hL4 t ht (finProdFinEquiv (1, i))]
  set A := relA0 lam Ck Ccr Cw 1 Cst C₁ Kb E * X ^ 100 * h * z with hAdef
  have hA00 := relA0_nonneg hlam.le hCk0 hCcr hCw0 zero_le_one hCst.le hC₁ hKb hE0
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg hA00 (pow_nonneg (by linarith) 100)) hh.le) hz
  have hsrc : ∀ t ∈ Icc (-h) h, ‖relSrc lam (x t) (g t) (v t) (ζ t) i‖ ≤ A := by
    intro t ht
    have hρpos : 0 < ρ t := hρmin.trans_le (hρ t ht)
    have he2 : ‖((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1) - ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1)‖ ≤ ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖ / 2 := by
      linarith [hxgr t ht, hρg t ht, hsm t ht]
    have hVt : ‖(ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1‖ ≤ Ccr * 1 * z * X ^ 2 * ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖ := by
      rw [mul_one]; exact hcr t ht
    have hM := barrier_le hKb hτ (hMt t ht)
    have hb := relSrc_le hCk0 hCk (n := n) (cz := Ccr * 1 * z) (Nn := X)
      (arel := 2 * (3 * lam * (B ^ 2)⁻¹ * Y) * E) (t := t) hlam.le hB hρpos (by positivity) (by positivity)
      (X := x t) (G := g t) (U := v t) (V := ζ t) i (hρg t ht) he2 (harel t ht) hVt hM
      (hsep t ht) (hY t ht) hYr (hS t ht)
    rw [hBB, hBBB] at hb
    refine hb.trans ?_
    exact relvar_num hX1 hhX hh hlam.le hCk0 hCcr hCw0 zero_le_one hCst.le hC₁ hKb hE0 hz
      le_rfl hY0 le_rfl hS0 (hV1 t ht)
  intro t ht
  obtain ⟨h1, h2⟩ := relvar_twosided hlam hA0 hKb hτ hρmin i hxNC hgNC hv hζ hv0 hρ hρx hMt hsrc t ht
  constructor
  · refine h1.trans (le_of_eq ?_)
    rw [hAdef]; ring
  · refine h2.trans (le_of_eq ?_)
    rw [hAdef]; ring

end KineticRiesz.Impl.LaneU.RelVar
