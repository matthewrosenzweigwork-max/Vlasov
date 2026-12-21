module

public import KineticRiesz.Impl.LaneG.FailFlowE1
public import KineticRiesz.Impl.LaneD.FivTideHalf

/-!
# th:failure (iv), node Fiv5e-TIDE: the half-difference acceleration of the `C_l`-variation (source l.6598-6614)

For the first variation `V` along a collision-free configuration `x` of `N` particles (coupling `c = λ/N`, `K₀`),
the half difference of the velocity components of `DF(x)V` over a pair `p₀, p₁` splits exactly into
the internal term `2c DK₀(x_{p₀} - x_{p₁}) u` (`u` = half difference of the position variations), the tide of the
pair `l₀, l₁` in a direction `ξ` (`-(c/2) Σ_a (DK₀(x_{p₀} - x_{l_a}) - DK₀(x_{p₁} - x_{l_a})) ξ`), and the remainder
`(c/2) Σ_{j ≠ p₀, p₁} (DK₀(x_{p₀} - x_j)(V_{p₀} - W_j) - DK₀(x_{p₁} - x_j)(V_{p₁} - W_j))`, `W_j = V_j - ξ 1_{j ∈ {l₀,l₁}}`.
Also: `tideVec x · ξ` as a continuous linear map (integrals commute with it), the bound `‖DK₀(x)ξ‖ ≤ 3‖ξ‖/‖x‖²`.
UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open Set Filter MeasureTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

section Lin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `w ↦ tideVec x w ξ` as a continuous linear map. -/
def tideL (x ξ : E) : E →L[ℝ] E :=
  (innerSL ℝ x).smulRight ((-2 / (‖x‖ ^ 2) ^ 2) • ξ + (8 * inner ℝ x ξ / (‖x‖ ^ 2) ^ 3) • x) +
    (innerSL ℝ ξ).smulRight ((-2 / (‖x‖ ^ 2) ^ 2) • x) +
    (-(2 * inner ℝ x ξ) / (‖x‖ ^ 2) ^ 2) • ContinuousLinearMap.id ℝ E

theorem tideL_apply (x ξ w : E) : tideL x ξ w = tideVec x w ξ := by
  simp only [tideL, tideVec]
  simp only [ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul', Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_add, smul_smul]
  rw [real_inner_comm ξ w]
  match_scalars <;> ring

theorem tideVec_integral (x ξ : E) [CompleteSpace E] {y : ℝ → E} {a b : ℝ}
    (hy : IntervalIntegrable y volume a b) :
    tideVec x (∫ t in a..b, y t) ξ = ∫ t in a..b, tideVec x (y t) ξ := by
  rw [← tideL_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm (tideL x ξ) hy]
  simp only [tideL_apply]

theorem norm_dkZero_le {x : E} (hx : x ≠ 0) (ξ : E) : ‖dkZero x ξ‖ ≤ 3 * ‖ξ‖ / ‖x‖ ^ 2 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  unfold dkZero
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity),
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < (‖x‖ ^ 2) ^ 2), abs_mul, abs_two]
  have hi := abs_real_inner_le_norm x ξ
  have e1 : (‖x‖ ^ 2)⁻¹ * ‖ξ‖ = ‖ξ‖ / ‖x‖ ^ 2 := by field_simp
  have e2 : 2 * |inner ℝ x ξ| / (‖x‖ ^ 2) ^ 2 * ‖x‖ ≤ 2 * ‖ξ‖ / ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * |inner ℝ x ξ| * ‖x‖ * ‖x‖ ^ 2 ≤ 2 * (‖x‖ * ‖ξ‖) * ‖x‖ * ‖x‖ ^ 2 := by gcongr
    nlinarith [this]
  rw [e1]
  have : 3 * ‖ξ‖ / ‖x‖ ^ 2 = ‖ξ‖ / ‖x‖ ^ 2 + 2 * ‖ξ‖ / ‖x‖ ^ 2 := by ring
  linarith

end Lin

variable {d : ℕ}

theorem fderiv_rieszForce_zero_apply {x : Pos d} (hx : x ≠ 0) (ξ : Pos d) :
    fderiv ℝ (rieszForce (d := d) 0) x ξ = dkZero x ξ := by
  have : rieszForce (d := d) 0 = kZero := funext rieszForce_zero_eq
  rw [this, fderiv_kZero_apply hx]

theorem dkZero_neg (x ξ : Pos d) : dkZero (-x) ξ = dkZero x ξ := by
  simp only [dkZero, norm_neg, inner_neg_left, smul_neg]
  rw [mul_neg, neg_div, neg_smul, neg_neg]

/-- **Half-difference acceleration** of a first variation (exact decomposition). -/
theorem halfDiff_fderiv_odeField {N : ℕ} (lam : ℝ) {x : Config d N} (hx : NoCollision x) (V : Config d N)
    (ξ : Pos d) {p₀ p₁ l₀ l₁ : Fin N} (h01 : p₀ ≠ p₁) (hl : l₀ ≠ l₁) (h00 : l₀ ≠ p₀) (h01' : l₀ ≠ p₁)
    (h10 : l₁ ≠ p₀) (h11 : l₁ ≠ p₁) :
    (1 / 2 : ℝ) • ((fderiv ℝ (odeField 0 lam) x V p₀).2 - (fderiv ℝ (odeField 0 lam) x V p₁).2) =
      (2 * (lam / N)) • dkZero ((x p₀).1 - (x p₁).1) ((1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1)) +
      (-(lam / N / 2)) • ((dkZero ((x p₀).1 - (x l₀).1) ξ - dkZero ((x p₁).1 - (x l₀).1) ξ) +
        (dkZero ((x p₀).1 - (x l₁).1) ξ - dkZero ((x p₁).1 - (x l₁).1) ξ)) +
      (lam / N / 2) • ∑ j ∈ Finset.univ.filter (fun j => j ≠ p₀ ∧ j ≠ p₁),
        (dkZero ((x p₀).1 - (x j).1) ((V p₀).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0)) -
          dkZero ((x p₁).1 - (x j).1) ((V p₁).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0))) := by
  set c := lam / N with hc
  set T := Finset.univ.filter (fun j : Fin N => j ≠ p₀ ∧ j ≠ p₁) with hT
  have hne : ∀ i j : Fin N, i ≠ j → (x i).1 - (x j).1 ≠ 0 := fun i j h => sub_ne_zero.2 (hx i j h)
  have hK : ∀ i j : Fin N, i ≠ j → ∀ v : Pos d,
      fderiv ℝ (rieszForce (d := d) 0) ((x i).1 - (x j).1) v = dkZero ((x i).1 - (x j).1) v :=
    fun i j h v => fderiv_rieszForce_zero_apply (hne i j h) v
  have hf0 : Finset.univ.filter (· ≠ p₀) = insert p₁ T := by
    ext j; simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases h1 : j = p₁
      · exact Or.inl h1
      · exact Or.inr ⟨h, h1⟩
    · rintro (rfl | ⟨h, -⟩)
      · exact h01.symm
      · exact h
  have hf1 : Finset.univ.filter (· ≠ p₁) = insert p₀ T := by
    ext j; simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases h1 : j = p₀
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
    · rintro (rfl | ⟨-, h⟩)
      · exact h01
      · exact h
  have hp1T : p₁ ∉ T := by simp [hT]
  have hp0T : p₀ ∉ T := by simp [hT]
  rw [fderiv_odeField_apply 0 lam hx V p₀, fderiv_odeField_apply 0 lam hx V p₁]
  simp only
  rw [hf0, hf1, Finset.sum_insert hp1T, Finset.sum_insert hp0T]
  have hsum : ∀ i : Fin N, i = p₀ ∨ i = p₁ →
      ∑ j ∈ T, fderiv ℝ (rieszForce (d := d) 0) ((x i).1 - (x j).1) ((V i).1 - (V j).1) =
        ∑ j ∈ T, dkZero ((x i).1 - (x j).1) ((V i).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0)) -
          (dkZero ((x i).1 - (x l₀).1) ξ + dkZero ((x i).1 - (x l₁).1) ξ) := by
    intro i hi
    have hiT : ∀ j ∈ T, i ≠ j := fun j hj => by
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hi with rfl | rfl
      · exact Ne.symm hj.1
      · exact Ne.symm hj.2
    have hl0 : l₀ ∈ T := by simp [hT, h00, h01']
    have hl1 : l₁ ∈ T := by simp [hT, h10, h11]
    have e1 : ∀ j ∈ T, fderiv ℝ (rieszForce (d := d) 0) ((x i).1 - (x j).1) ((V i).1 - (V j).1) =
        dkZero ((x i).1 - (x j).1) ((V i).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0)) -
          (if j = l₀ ∨ j = l₁ then dkZero ((x i).1 - (x j).1) ξ else 0) := by
      intro j hj
      rw [hK i j (hiT j hj)]
      have hlin : ∀ a b : Pos d, dkZero ((x i).1 - (x j).1) (a - b) =
          dkZero ((x i).1 - (x j).1) a - dkZero ((x i).1 - (x j).1) b := fun a b => by
        rw [← hK i j (hiT j hj), ← hK i j (hiT j hj), ← hK i j (hiT j hj), map_sub]
      have h0 : dkZero ((x i).1 - (x j).1) 0 = 0 := by
        rw [← hK i j (hiT j hj), map_zero]
      split_ifs
      · rw [show (V i).1 - (V j).1 = ((V i).1 - ((V j).1 - ξ)) - ξ by abel, hlin]
      · rw [sub_zero, sub_zero]
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfl : T.filter (fun j => j = l₀ ∨ j = l₁) = {l₀, l₁} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hl0, Or.inl rfl⟩
        · exact ⟨hl1, Or.inr rfl⟩
    rw [hfl, Finset.sum_pair hl]
  rw [hsum p₀ (Or.inl rfl), hsum p₁ (Or.inr rfl), hK p₀ p₁ h01, hK p₁ p₀ (Ne.symm h01)]
  have hev : dkZero ((x p₁).1 - (x p₀).1) ((V p₁).1 - (V p₀).1) =
      -((2 : ℝ) • dkZero ((x p₀).1 - (x p₁).1) ((1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1))) := by
    rw [show (x p₁).1 - (x p₀).1 = -((x p₀).1 - (x p₁).1) by abel, dkZero_neg,
      ← hK p₀ p₁ h01, ← hK p₀ p₁ h01, ← map_smul, ← map_neg]
    congr 1
    rw [smul_smul]; norm_num
  rw [hev, show dkZero ((x p₀).1 - (x p₁).1) ((V p₀).1 - (V p₁).1) =
      (2 : ℝ) • dkZero ((x p₀).1 - (x p₁).1) ((1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1)) by
    rw [← hK p₀ p₁ h01, ← hK p₀ p₁ h01, ← map_smul, smul_smul]; norm_num]
  rw [Finset.sum_sub_distrib, ← hc]
  generalize (∑ j ∈ T, dkZero ((x p₀).1 - (x j).1) ((V p₀).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0))) = S₀
  generalize (∑ j ∈ T, dkZero ((x p₁).1 - (x j).1) ((V p₁).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0))) = S₁
  module

end KineticRiesz.Impl.LaneD.Fiv5
