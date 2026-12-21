module

public import KineticRiesz.Pro.ClassSameClip
public import KineticRiesz.Pro.ClassSameBudget

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneB.LemStats

variable {n : ℕ} {E : Type*} [MeasurableSpace E]

theorem same_bound (d : ℕ) (E : Type*) [MeasurableSpace E] {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ b C J : ℝ, 0 < b → 0 < C → 0 ≤ J →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (K : Fin n → E → E → Pos d)
      (L : ℕ → Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ) (S : Finset ℕ),
    (∀ j, Measurable (Function.uncurry (K j))) →
    (∀ i j, i ≠ j → ∀ k, Measurable (Function.uncurry (L k i j))) →
    (∀ i j, i ≠ j → ∀ᵐ x ∂μ i, ∫⁻ y, ‖K j x y‖ₑ ^ (8/5:ℝ) ∂μ j ≤ ENNReal.ofReal J) →
    (∀ i j, i ≠ j → ∀ k, ∫⁻ z, ENNReal.ofReal (‖K j z.1 z.2‖ * ‖L k i j z.1 z.2‖)
      ∂(μ i).prod (μ j) ≤ ENNReal.ofReal (C * (b / 2^k)^p)) →
    (∀ i j, i ≠ j → ∀ k x y, ‖L k i j x y‖ ≤ C * (1+Real.log n)^C * (b/2^k)^(-a)) →
    ∃ G : (Fin n → E) → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      (∫⁻ z, ENNReal.ofReal (G z) ∂Measure.pi μ) ≤ ENNReal.ofReal (D*(n:ℝ)^(-ξ)) ∧
      ∀ z, |diagonal (fun i j =>
        (∑ k ∈ S, L k i j (z i) (z j)) (K j (z i) (z j)))| ≤ D + G z := by
  obtain ⟨ξ,hξ,hξ',h⟩ := same_budget (X := E × E) ha hp
  refine ⟨ξ,hξ,?_⟩
  intro b C J hb hC hJ
  obtain ⟨B,D,hB,hD,h⟩ := h b C J hb hC hJ
  refine ⟨max (B+1) (D+4),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n h hn
  intro μ hμ K L S hK hL hforce hs hsup
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let F := fun i j x y => ‖K j x y‖ * ∑ k ∈ S, ‖L k i j x y‖
  have hf (i j) (hij : i ≠ j) : ∫⁻ z, ENNReal.ofReal (‖K j z.1 z.2‖^(8/5:ℝ))
      ∂(μ i).prod (μ j) ≤ ENNReal.ofReal J := by
    have hr (u : Pos d) : ENNReal.ofReal (‖u‖^(8/5:ℝ)) = ‖u‖ₑ^(8/5:ℝ) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]
    simp_rw [hr]
    have hm : Measurable (fun z : E × E => ‖K j z.1 z.2‖ₑ ^ (8/5:ℝ)) := (hK j).enorm.pow_const _
    rw [lintegral_prod _ hm.aemeasurable]
    exact (lintegral_mono_ae (hforce i j hij)).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  have h' (i j) (hij : i ≠ j) := h ((μ i).prod (μ j)) (fun z => ‖K j z.1 z.2‖)
    (fun k z => ‖L k i j z.1 z.2‖) S (hK j).norm (fun k => (hL i j hij k).norm)
    (fun _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (hf i j hij) (hs i j hij)
    (fun k z => hsup i j hij k z.1 z.2)
  obtain ⟨G,hm,h0,hG,hx⟩ := diag_clip μ hn' hξ' hB hD F
    (fun i j hij => (hK j).norm.mul (Finset.measurable_fun_sum S
      (fun k _ => (hL i j hij k).norm))) (fun _ _ _ _ _ => by unfold F; positivity)
    (fun i j hij => (h' i j hij).1) (fun i j hij => (h' i j hij).2)
  refine ⟨G,hm,h0,hG.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))),?_⟩
  intro z
  refine le_trans ?_ ((hx z).trans (add_le_add_left (le_max_left _ _) _))
  rw [diagonal_eq,diagonal_eq,abs_mul,abs_of_nonneg (show 0 ≤ ((n:ℝ)^2)⁻¹ by positivity)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun ij _ => ?_
  unfold F
  rw [← Real.norm_eq_abs,mul_comm]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _))

#print axioms same_bound

end KineticRiesz.Pro.Class
