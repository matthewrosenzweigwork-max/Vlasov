module

public import KineticRiesz.Impl.LaneD.FivTideVar1
public import KineticRiesz.Impl.LaneD.FivTideVar2

/-!
# th:failure (iv), node Fiv5 5e-TIDE, step G4: the endpoint estimate for one instance (source l.6598-6645)

For a first variation `v` along a collision-free motion `x` on `[-h, h]`, with the hypotheses of `accel_pt` at every
time, the pair-`p₀p₁` barrier `M = 12c/|y|²`, the integrated barrier `∫_{-h}^h t² M ≤ IM` and the leading-term
integrals of the time-reflected half difference (`fiv5e_integrals_sigma`, error `ε₁`, target `w/2`, `w/6`):
`‖U'(σh) + (λh²/N) D²K₀(D)[w, ξ]‖ ≤ C_u IM + ηh + 2c h² · 14 ε₁ |ξ| / δ³` and
`‖U(σh) + (σλh³/(3N)) D²K₀(D)[w, ξ]‖ ≤ h (C_u IM + ηh) + 2c h³ · 14 ε₁ |ξ| / δ³`, `C_u = 2(G + η)e^{K/2}`.
UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open Set Filter MeasureTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- **5e-TIDE G4a**: the time ODE along the instance (both endpoint integrals). -/
theorem tide_endpoint_ode {N : ℕ} {lam h σ Ct δ R a1 a2 a3 e s Kb τ Cy IM G η : ℝ}
    (hlam : 0 ≤ lam) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h) (hKb : 0 ≤ Kb) (hτ : 0 < τ) (hCt : 0 ≤ Ct)
    (hs : 0 < s) (hδ : 0 < δ)
    {x v : ℝ → Config d N} (ξ D : Pos d) (y : ℝ → Pos d) {p₀ p₁ l₀ l₁ : Fin N} (h01 : p₀ ≠ p₁)
    (hl : l₀ ≠ l₁) (h00 : l₀ ≠ p₀) (h01' : l₀ ≠ p₁) (h10 : l₁ ≠ p₀) (h11 : l₁ ≠ p₁)
    (htp : ∀ (c : ℝ) (D D₁ D₂ Y y ξ : Pos d), δ ≤ ‖D‖ → ‖D‖ ≤ R → ‖D₁ - D‖ ≤ δ / 4 →
      ‖D₂ - D‖ ≤ δ / 4 → ‖Y‖ ≤ δ / 4 →
      ‖(-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ) + (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ)) -
          (-(2 * c)) • tideVec D y ξ‖ ≤
        |c| * Ct * ((‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖)
    (hD : δ ≤ ‖D‖) (hDR : ‖D‖ ≤ R)
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t))
    (hv : ∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t)
    (hV0 : ∀ j, (v 0 j).1 = if j = l₀ ∨ j = l₁ then ξ else 0) (hV0' : ∀ j, (v 0 j).2 = 0)
    (ha1 : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 + (x t p₁).1) - (x t l₀).1 - D‖ ≤ a1)
    (ha1' : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 + (x t p₁).1) - (x t l₁).1 - D‖ ≤ a1)
    (ha1δ : a1 ≤ δ / 4)
    (ha2 : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 - (x t p₁).1)‖ ≤ a2) (ha2δ : a2 ≤ δ / 4)
    (ha3 : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 - (x t p₁).1) - y t‖ ≤ a3)
    (hsep : ∀ t ∈ Icc (-h) h, ∀ j, j ≠ p₀ → j ≠ p₁ →
      s ≤ ‖(x t p₀).1 - (x t j).1‖ ∧ s ≤ ‖(x t p₁).1 - (x t j).1‖)
    (hE : ∀ t ∈ Icc (-h) h, ∀ j, ‖(v t j).1 - (v 0 j).1‖ ≤ e)
    (hy0 : ∀ t ∈ Icc (-h) h, 0 < ‖y t‖) (hyc : Continuous y) (hyb : ∀ t ∈ Icc (-h) h, ‖y t‖ ≤ Cy)
    (hMt : ∀ t ∈ Icc (-h) h, t ^ 2 * (12 * (lam / N) / ‖y t‖ ^ 2) ≤
      1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hM : ∀ t ∈ Icc (-h) h, ∀ u : Pos d,
      2 * ‖(lam / N) • fderiv ℝ (rieszForce 0) ((x t p₀).1 - (x t p₁).1) u‖ ≤
        (12 * (lam / N) / ‖y t‖ ^ 2) * ‖u‖)
    (hIM : ∫ t in (-h)..h, t ^ 2 * (12 * (lam / N) / ‖y t‖ ^ 2) ≤ IM)
    (hGdef : G = 2 * (lam / N) * (14 * Cy * ‖ξ‖ / δ ^ 3))
    (hηdef : η = (lam / N) * Ct * (2 * a1 * a2 + a2 ^ 2 + a3) * ‖ξ‖ + 6 * (lam / N) * N * e / s ^ 2) :
    ‖σ • pairVelCLM p₀ p₁ (v (σ * h)) - ∫ t in (0 : ℝ)..h, (-(2 * (lam / N))) • tideVec D (y (σ * t)) ξ‖ ≤
        2 * (G + η) * Real.exp (Kb / 2) * IM + η * h ∧
      ‖pairPosCLM p₀ p₁ (v (σ * h)) - ∫ t in (0 : ℝ)..h, (h - t) • (-(2 * (lam / N))) • tideVec D (y (σ * t)) ξ‖ ≤
        h * (2 * (G + η) * Real.exp (Kb / 2) * IM + η * h) := by
  set c := lam / N with hc
  have hc0 : 0 ≤ c := by positivity
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have hss := sigma_sq hσ
  have hσabs : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hDne : D ≠ 0 := by
    intro h'; rw [h', norm_zero] at hD; linarith
  have hD3 : δ ^ 3 ≤ ‖D‖ ^ 3 := pow_le_pow_left₀ hδ.le hD 3
  -- nonnegativity
  have he0 : 0 ≤ e := (norm_nonneg _).trans (hE 0 h0 p₀)
  have ha1n : 0 ≤ a1 := (norm_nonneg _).trans (ha1 0 h0)
  have ha2n : 0 ≤ a2 := (norm_nonneg _).trans (ha2 0 h0)
  have ha3n : 0 ≤ a3 := (norm_nonneg _).trans (ha3 0 h0)
  have hCy : 0 ≤ Cy := (norm_nonneg _).trans (hyb 0 h0)
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  set L := tideL D ξ with hL
  have hLa : ∀ u, tideVec D u ξ = L u := fun u => (tideL_apply D ξ u).symm
  have hLn : ∀ u, ‖L u‖ ≤ 14 * ‖u‖ * ‖ξ‖ / δ ^ 3 := by
    intro u
    rw [← hLa]
    refine (norm_tideVec_le hDne u ξ).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD3
  set g : ℝ → Pos d := fun t => (-(2 * c)) • tideVec D (y t) ξ with hg
  set M : ℝ → ℝ := fun t => 12 * c / ‖y t‖ ^ 2 with hMdef
  -- hypotheses of tide_time
  have hv0p : pairPosCLM p₀ p₁ (v 0) = 0 := by
    rw [pairPosCLM_apply, hV0, hV0]; simp [Ne.symm h00, Ne.symm h10, Ne.symm h01', Ne.symm h11]
  have hv0v : pairVelCLM p₀ p₁ (v 0) = 0 := by
    rw [pairVelCLM_apply, hV0', hV0', sub_zero, smul_zero]
  have hM0 : ∀ t ∈ Icc (-h) h, 0 ≤ M t := fun t _ => by simp only [hMdef]; positivity
  have hMc : ContinuousOn M (Icc (-h) h) := by
    refine continuousOn_const.div ((hyc.norm.pow 2).continuousOn) (fun t ht => ?_)
    exact pow_ne_zero 2 (hy0 t ht).ne'
  have hgc : ContinuousOn g (Icc (-h) h) := by
    have : g = fun t => (-(2 * c)) • L (y t) := by funext t; simp only [hg, hLa]
    rw [this]
    exact ((L.continuous.comp hyc).const_smul (-(2 * c) : ℝ)).continuousOn
  have hgb : ∀ t ∈ Icc (-h) h, ‖g t‖ ≤ G := by
    intro t ht
    simp only [hg]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hLa, hGdef]
    have h1 := hLn (y t)
    have h2 : 14 * ‖y t‖ * ‖ξ‖ / δ ^ 3 ≤ 14 * Cy * ‖ξ‖ / δ ^ 3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hyb t ht) (by norm_num)) (norm_nonneg ξ)) (by positivity)
    calc 2 * c * ‖L (y t)‖ ≤ 2 * c * (14 * Cy * ‖ξ‖ / δ ^ 3) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 2 * (lam / N) * (14 * Cy * ‖ξ‖ / δ ^ 3) := by rw [hc]
  have ha : ∀ t ∈ Icc (-h) h, ‖pairVelCLM p₀ p₁ (fderiv ℝ (odeField 0 lam) (x t) (v t)) - g t‖ ≤
      M t * ‖pairPosCLM p₀ p₁ (v t)‖ + η := by
    intro t ht
    rw [pairVelCLM_apply, pairPosCLM_apply, hηdef]
    exact accel_pt hlam (hxNC t ht) ξ D (y t) h01 hl h00 h01' h10 h11 hCt hs htp hD hDR (ha1 t ht)
      (ha1' t ht) ha1δ (ha2 t ht) ha2δ (ha3 t ht) (hsep t ht) hV0 (hE t ht) (hM t ht)
  obtain ⟨B1, B2⟩ := tide_time hσ hh.le hKb hτ hη0 hG0 hxNC hv hv0p hv0v hM0 hMc hMt hgc hgb ha
  have hCu : 0 ≤ 2 * (G + η) * Real.exp (Kb / 2) := by positivity
  have hIM' : 2 * (G + η) * Real.exp (Kb / 2) * (∫ t in (-h)..h, t ^ 2 * M t) ≤
      2 * (G + η) * Real.exp (Kb / 2) * IM := mul_le_mul_of_nonneg_left hIM hCu
  exact ⟨B1.trans (add_le_add hIM' le_rfl), B2.trans (mul_le_mul_of_nonneg_left (add_le_add hIM' le_rfl) hh.le)⟩

/-- **5e-TIDE G4b**: the leading-term integrals give the endpoint outputs. -/
theorem tide_endpoint_int {N : ℕ} {lam h σ δ ε1 E : ℝ} (hlam : 0 ≤ lam) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hδ : 0 < δ) (ξ D w : Pos d) (y : ℝ → Pos d) (hD : δ ≤ ‖D‖) (hyc : Continuous y) (V' U : Pos d)
    (B1 : ‖σ • V' - ∫ t in (0 : ℝ)..h, (-(2 * (lam / N))) • tideVec D (y (σ * t)) ξ‖ ≤ E)
    (B2 : ‖U - ∫ t in (0 : ℝ)..h, (h - t) • (-(2 * (lam / N))) • tideVec D (y (σ * t)) ξ‖ ≤ h * E)
    (hI1 : ‖(h ^ 2)⁻¹ • (∫ t in (0 : ℝ)..h, σ • y (σ * t)) - (1 / 2 : ℝ) • w‖ ≤ ε1)
    (hI2 : ‖(h ^ 3)⁻¹ • (∫ t in (0 : ℝ)..h, (h - t) • σ • y (σ * t)) - (1 / 6 : ℝ) • w‖ ≤ ε1) :
    ‖V' + (lam * h ^ 2 / N) • tideVec D w ξ‖ ≤ E + 2 * (lam / N) * h ^ 2 * (14 * ε1 * ‖ξ‖ / δ ^ 3) ∧
      ‖U + (σ * lam * h ^ 3 / (3 * N)) • tideVec D w ξ‖ ≤
        h * E + 2 * (lam / N) * h ^ 3 * (14 * ε1 * ‖ξ‖ / δ ^ 3) := by
  set c := lam / N with hc
  have hc0 : 0 ≤ c := by positivity
  have hss := sigma_sq hσ
  have hσabs : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hDne : D ≠ 0 := by
    intro h'; rw [h', norm_zero] at hD; linarith
  have hD3 : δ ^ 3 ≤ ‖D‖ ^ 3 := pow_le_pow_left₀ hδ.le hD 3
  set L := tideL D ξ with hL
  have hLa : ∀ u, tideVec D u ξ = L u := fun u => (tideL_apply D ξ u).symm
  have hLn : ∀ u, ‖L u‖ ≤ 14 * ‖u‖ * ‖ξ‖ / δ ^ 3 := by
    intro u
    rw [← hLa]
    refine (norm_tideVec_le hDne u ξ).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD3
  set g : ℝ → Pos d := fun t => (-(2 * c)) • tideVec D (y t) ξ with hg
  -- the integrals
  have hyσ : Continuous fun t => y (σ * t) := hyc.comp (continuous_const.mul continuous_id)
  have hii : IntervalIntegrable (fun t => y (σ * t)) volume 0 h := hyσ.intervalIntegrable _ _
  have hii2 : IntervalIntegrable (fun t => (h - t) • y (σ * t)) volume 0 h :=
    ((continuous_const.sub continuous_id).smul hyσ).intervalIntegrable _ _
  have hJ : ∫ t in (0 : ℝ)..h, g (σ * t) = (-(2 * c)) • σ • L (∫ t in (0 : ℝ)..h, σ • y (σ * t)) := by
    simp only [hg, hLa]
    rw [intervalIntegral.integral_smul, L.intervalIntegral_comp_comm hii, intervalIntegral.integral_smul,
      map_smul, smul_smul σ σ, hss, one_smul]
  have hJ2 : ∫ t in (0 : ℝ)..h, (h - t) • g (σ * t) =
      (-(2 * c)) • σ • L (∫ t in (0 : ℝ)..h, (h - t) • σ • y (σ * t)) := by
    simp only [hg, hLa]
    have e1 : (fun t => (h - t) • (-(2 * c)) • L (y (σ * t))) = fun t => (-(2 * c)) • L ((h - t) • y (σ * t)) := by
      funext t; rw [map_smul, smul_comm]
    have e2 : (fun t => (h - t) • σ • y (σ * t)) = fun t => σ • ((h - t) • y (σ * t)) := by
      funext t; rw [smul_comm]
    rw [e1, e2, intervalIntegral.integral_smul, L.intervalIntegral_comp_comm hii2,
      intervalIntegral.integral_smul, map_smul, smul_smul σ σ, hss, one_smul]
  set I1 := ∫ t in (0 : ℝ)..h, σ • y (σ * t) with hI1def
  set I2 := ∫ t in (0 : ℝ)..h, (h - t) • σ • y (σ * t) with hI2def
  set r1 := (h ^ 2)⁻¹ • I1 - (1 / 2 : ℝ) • w with hr1
  set r2 := (h ^ 3)⁻¹ • I2 - (1 / 6 : ℝ) • w with hr2
  have hh2 : h ^ 2 ≠ 0 := by positivity
  have hh3 : h ^ 3 ≠ 0 := by positivity
  have eI1 : I1 = h ^ 2 • (r1 + (1 / 2 : ℝ) • w) := by
    rw [hr1, sub_add_cancel, smul_smul, mul_inv_cancel₀ hh2, one_smul]
  have eI2 : I2 = h ^ 3 • (r2 + (1 / 6 : ℝ) • w) := by
    rw [hr2, sub_add_cancel, smul_smul, mul_inv_cancel₀ hh3, one_smul]
  have hr1n : ‖L r1‖ ≤ 14 * ε1 * ‖ξ‖ / δ ^ 3 :=
    (hLn r1).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI1 (by norm_num)) (norm_nonneg ξ)) (by positivity))
  have hr2n : ‖L r2‖ ≤ 14 * ε1 * ‖ξ‖ / δ ^ 3 :=
    (hLn r2).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI2 (by norm_num)) (norm_nonneg ξ)) (by positivity))
  rw [hLa w]
  constructor
  · have hid : V' + (lam * h ^ 2 / N) • L w =
        σ • (σ • V' - ∫ t in (0 : ℝ)..h, g (σ * t)) + (-(2 * c) * h ^ 2) • L r1 := by
      rw [hJ, eI1, map_smul, map_add, map_smul, hc]
      rcases hσ with hσ1 | hσ1 <;> subst hσ1 <;> module
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul σ, hσabs, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith [sq_nonneg h] : -(2 * c) * h ^ 2 ≤ 0)]
    have k1 : -(-(2 * c) * h ^ 2) * ‖L r1‖ ≤ 2 * (lam / N) * h ^ 2 * (14 * ε1 * ‖ξ‖ / δ ^ 3) := by
      rw [show -(-(2 * c) * h ^ 2) = 2 * (lam / N) * h ^ 2 by rw [hc]; ring]
      exact mul_le_mul_of_nonneg_left hr1n (by positivity)
    exact add_le_add B1 k1
  · have hid : U + (σ * lam * h ^ 3 / (3 * N)) • L w =
        (U - ∫ t in (0 : ℝ)..h, (h - t) • g (σ * t)) + (-(2 * c) * σ * h ^ 3) • L r2 := by
      rw [hJ2, eI2, map_smul, map_add, map_smul, hc]
      rcases hσ with hσ1 | hσ1 <;> subst hσ1 <;> module
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |-(2 * c) * σ * h ^ 3| = 2 * (lam / N) * h ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c),
        abs_of_pos (by positivity : (0 : ℝ) < h ^ 3), ← Real.norm_eq_abs, hσabs, hc]; ring
    rw [habs]
    have k1 : 2 * (lam / N) * h ^ 3 * ‖L r2‖ ≤ 2 * (lam / N) * h ^ 3 * (14 * ε1 * ‖ξ‖ / δ ^ 3) :=
      mul_le_mul_of_nonneg_left hr2n (by positivity)
    exact add_le_add B2 k1


/-- **5e-TIDE G4** (one instance, both outputs). -/
theorem tide_endpoint {N : ℕ} {lam h σ Ct δ R a1 a2 a3 e s Kb τ Cy ε1 IM G η : ℝ}
    (hlam : 0 ≤ lam) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h) (hKb : 0 ≤ Kb) (hτ : 0 < τ) (hCt : 0 ≤ Ct)
    (hs : 0 < s) (hδ : 0 < δ)
    {x v : ℝ → Config d N} (ξ D w : Pos d) (y : ℝ → Pos d) {p₀ p₁ l₀ l₁ : Fin N} (h01 : p₀ ≠ p₁)
    (hl : l₀ ≠ l₁) (h00 : l₀ ≠ p₀) (h01' : l₀ ≠ p₁) (h10 : l₁ ≠ p₀) (h11 : l₁ ≠ p₁)
    (htp : ∀ (c : ℝ) (D D₁ D₂ Y y ξ : Pos d), δ ≤ ‖D‖ → ‖D‖ ≤ R → ‖D₁ - D‖ ≤ δ / 4 →
      ‖D₂ - D‖ ≤ δ / 4 → ‖Y‖ ≤ δ / 4 →
      ‖(-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ) + (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ)) -
          (-(2 * c)) • tideVec D y ξ‖ ≤
        |c| * Ct * ((‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖)
    (hD : δ ≤ ‖D‖) (hDR : ‖D‖ ≤ R)
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t))
    (hv : ∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t)
    (hV0 : ∀ j, (v 0 j).1 = if j = l₀ ∨ j = l₁ then ξ else 0) (hV0' : ∀ j, (v 0 j).2 = 0)
    (ha1 : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 + (x t p₁).1) - (x t l₀).1 - D‖ ≤ a1)
    (ha1' : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 + (x t p₁).1) - (x t l₁).1 - D‖ ≤ a1)
    (ha1δ : a1 ≤ δ / 4)
    (ha2 : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 - (x t p₁).1)‖ ≤ a2) (ha2δ : a2 ≤ δ / 4)
    (ha3 : ∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t p₀).1 - (x t p₁).1) - y t‖ ≤ a3)
    (hsep : ∀ t ∈ Icc (-h) h, ∀ j, j ≠ p₀ → j ≠ p₁ →
      s ≤ ‖(x t p₀).1 - (x t j).1‖ ∧ s ≤ ‖(x t p₁).1 - (x t j).1‖)
    (hE : ∀ t ∈ Icc (-h) h, ∀ j, ‖(v t j).1 - (v 0 j).1‖ ≤ e)
    (hy0 : ∀ t ∈ Icc (-h) h, 0 < ‖y t‖) (hyc : Continuous y) (hyb : ∀ t ∈ Icc (-h) h, ‖y t‖ ≤ Cy)
    (hMt : ∀ t ∈ Icc (-h) h, t ^ 2 * (12 * (lam / N) / ‖y t‖ ^ 2) ≤
      1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hM : ∀ t ∈ Icc (-h) h, ∀ u : Pos d,
      2 * ‖(lam / N) • fderiv ℝ (rieszForce 0) ((x t p₀).1 - (x t p₁).1) u‖ ≤
        (12 * (lam / N) / ‖y t‖ ^ 2) * ‖u‖)
    (hIM : ∫ t in (-h)..h, t ^ 2 * (12 * (lam / N) / ‖y t‖ ^ 2) ≤ IM)
    (hI1 : ‖(h ^ 2)⁻¹ • (∫ t in (0 : ℝ)..h, σ • y (σ * t)) - (1 / 2 : ℝ) • w‖ ≤ ε1)
    (hI2 : ‖(h ^ 3)⁻¹ • (∫ t in (0 : ℝ)..h, (h - t) • σ • y (σ * t)) - (1 / 6 : ℝ) • w‖ ≤ ε1)
    (hGdef : G = 2 * (lam / N) * (14 * Cy * ‖ξ‖ / δ ^ 3))
    (hηdef : η = (lam / N) * Ct * (2 * a1 * a2 + a2 ^ 2 + a3) * ‖ξ‖ + 6 * (lam / N) * N * e / s ^ 2) :
    ‖pairVelCLM p₀ p₁ (v (σ * h)) + (lam * h ^ 2 / N) • tideVec D w ξ‖ ≤
        (2 * (G + η) * Real.exp (Kb / 2) * IM + η * h) + 2 * (lam / N) * h ^ 2 * (14 * ε1 * ‖ξ‖ / δ ^ 3) ∧
      ‖pairPosCLM p₀ p₁ (v (σ * h)) + (σ * lam * h ^ 3 / (3 * N)) • tideVec D w ξ‖ ≤
        h * (2 * (G + η) * Real.exp (Kb / 2) * IM + η * h) + 2 * (lam / N) * h ^ 3 * (14 * ε1 * ‖ξ‖ / δ ^ 3) := by
  obtain ⟨B1, B2⟩ := tide_endpoint_ode hlam hσ hh hKb hτ hCt hs hδ ξ D y h01 hl h00 h01' h10 h11 htp hD hDR hxNC hv
    hV0 hV0' ha1 ha1' ha1δ ha2 ha2δ ha3 hsep hE hy0 hyc hyb hMt hM hIM hGdef hηdef
  exact tide_endpoint_int hlam hσ hh hδ ξ D w y hD hyc _ _ B1 B2 hI1 hI2

end KineticRiesz.Impl.LaneD.Fiv5
