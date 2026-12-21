module

public import KineticRiesz.Pro.ClassSameVar

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneB.LemStats

variable {n : ℕ} {E : Type*} [MeasurableSpace E]

variable (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

theorem diag_le_const (hn : 1 ≤ (n:ℝ)) {D : ℝ} (hD : 0 ≤ D) {f : Fin n → Fin n → ℝ}
    (hf : ∀ i j, i ≠ j → f i j ≤ D) : diagonal f ≤ D := by
  have hn' : 0 < (n:ℝ) := by linarith
  rw [diagonal_eq,inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (g := fun _ => D) (fun p hp => hf _ _ (mem_offPairs.mp hp))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (offPairs_card n) hD

theorem diag_err (hn : 1 ≤ (n:ℝ)) {D : ℝ} (hD : 0 ≤ D) {F : Fin n → Fin n → E → E → ℝ}
    (hm : ∀ i j, i ≠ j → Measurable (Function.uncurry (F i j)))
    (hF : ∀ i j, i ≠ j → ∀ z y, 0 ≤ F i j z y)
    (hb : ∀ i j, i ≠ j →
        ∫⁻ z, ENNReal.ofReal (F i j z.1 z.2) ∂(μ i).prod (μ j) ≤ ENNReal.ofReal D) :
    let G := fun x : Fin n → E => diagonal (fun i j => F i j (x i) (x j))
    Measurable G ∧ (∀ x, 0 ≤ G x) ∧
    ∫⁻ x, ENNReal.ofReal (G x) ∂Measure.pi μ ≤ ENNReal.ofReal D := by
  intro G
  have hg : G = fun x => ((n:ℝ)^2)⁻¹ * ∑ p ∈ offPairs n, pairEval F p x :=
    funext fun _ => diagonal_eq _
  have hm' (p) (hp : p ∈ offPairs n) : Measurable (pairEval F p) :=
    pairEval_meas (hm _ _ (mem_offPairs.mp hp))
  have hF' (x : Fin n → E) (p) (hp : p ∈ offPairs n) : 0 ≤ pairEval F p x :=
    hF _ _ (mem_offPairs.mp hp) _ _
  rw [hg]
  refine ⟨measurable_const.mul (Finset.measurable_fun_sum _ hm'),
    fun x => mul_nonneg (by positivity) (Finset.sum_nonneg (hF' x)), ?_⟩
  have h (x) := ENNReal.ofReal_sum_of_nonneg (hF' x)
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ ((n:ℝ)^2)⁻¹ from by positivity),h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ (fun p hp => (hm' p hp).ennreal_ofReal)]
  have hc := ENNReal.ofReal_le_ofReal (diag_le_const hn hD (f := fun _ _ => D)
    (fun _ _ _ => le_rfl))
  rw [diagonal_eq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => hD)] at hc
  refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun p hp => ?_)) hc
  have hne := mem_offPairs.mp hp
  exact ((Triple.mp_pair μ hne).lintegral_comp (hm _ _ hne).ennreal_ofReal).le.trans
    (hb _ _ hne)

theorem diag_var (hn : 1 ≤ (n:ℝ)) {ξ : ℝ} (hξ : ξ ≤ 1/2)
    {B : Fin n → Fin n → E → E → ℝ}
    (hB : ∀ i j, i ≠ j → Measurable (Function.uncurry (B i j)))
    (hC : ∀ i j, i ≠ j → ∀ x y, |B i j x y| ≤ (n:ℝ)^(1/4:ℝ))
    (hZ : ∀ p ∈ offPairs n, ∫ x, pairEval B p x ∂Measure.pi μ = 0) :
    let G := fun x : Fin n → E => (diagonal (fun i j => B i j (x i) (x j)))^2
    Measurable G ∧ (∀ x, 0 ≤ G x) ∧
    ∫⁻ x, ENNReal.ofReal (G x) ∂Measure.pi μ ≤ ENNReal.ofReal (4*(n:ℝ)^(-ξ)) := by
  intro G
  have hg : G = fun x => (((n:ℝ)^2)⁻¹)^2 * (∑ p ∈ offPairs n, pairEval B p x)^2 :=
    funext fun x => by unfold G; rw [diagonal_eq,mul_pow]; rfl
  obtain ⟨hi,hb⟩ := pairs_square μ hB hC hZ
  have hn' : 0 < (n:ℝ) := by linarith
  have h0 (x) : 0 ≤ G x := sq_nonneg _
  refine ⟨?_,h0,?_⟩
  · rw [hg]
    exact measurable_const.mul ((Finset.measurable_fun_sum _ (fun p hp =>
      pairEval_meas (hB _ _ (mem_offPairs.mp hp)))).pow_const _)
  have hgi : Integrable G (Measure.pi μ) := by rw [hg]; exact hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall h0),hg,integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  calc
    _ = 4 * (n:ℝ)^(-1/2:ℝ) := by
      rw [← Real.rpow_mul_natCast hn'.le, show (1/4:ℝ)*↑(2:ℕ) = 1/2 by norm_num,
        show (-1/2:ℝ) = -(1/2) by ring, Real.rpow_neg hn'.le,
        show (n:ℝ)^ (1/2:ℝ) = Real.sqrt n from (Real.sqrt_eq_rpow _).symm]
      have hs := Real.sq_sqrt hn'.le
      field_simp
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
      (by norm_num)

end KineticRiesz.Pro.Class
