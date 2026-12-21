module
public import KineticRiesz.Pro.ClassBiasSum
public import KineticRiesz.Pro.ClassAct
/-! The term with one bias and one gradient in eq:expand. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneB.LemStats
open Triple
variable {d n : ℕ} {E : Type*} [MeasurableSpace E]

theorem bias_row (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (b : Fin n → E → Pos d) (L : Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hbm : ∀ i, Measurable (b i)) (hb : ∀ i x, ‖b i x‖ ≤ A)
    (hm : ∀ i j, i ≠ j → Measurable (Function.uncurry (L i j)))
    (hc : ∀ i j, i ≠ j → ∀ᵐ x ∂μ i, Integrable (L i j x) (μ j) ∧ ∫ y, L i j x y ∂μ j = 0)
    (hl : ∀ i j, i ≠ j → eLpNorm (Function.uncurry (L i j)) 2 ((μ i).prod (μ j)) ≤ ENNReal.ofReal C) (i : Fin n) :
    let g := fun z : Fin n → E => ∑ j ∈ Finset.univ.erase i, L i j (z i) (z j) (b i (z i))
    Measurable g ∧ ∫⁻ z, ‖g z‖ₑ ∂Measure.pi μ ≤ ENNReal.ofReal (2 * Real.sqrt n * (A*C)) := by
  let F := fun j (z : Fin n → E) => L i j (z i) (z j)
  let f := fun j (z : Fin n → E) => F j z (b i (z i))
  have hfm (j) (hj : j ∈ Finset.univ.erase i) : Measurable (f j) := by
    have hij := (Finset.mem_erase.mp hj).1.symm
    have hL : Measurable (F j) := (hm i j hij).comp (mp_pair μ hij).measurable
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp
      (hL.prodMk ((hbm i).comp (measurable_pi_apply i)))
  refine ⟨Finset.measurable_fun_sum _ hfm, bias_sum_bound μ _ f (mul_nonneg hA hC) hfm ?_ ?_ ?_⟩
  · intro j hj z z' hj' hzg
    unfold f F
    rw [hj',hzg i (by simp)]
  · intro j hj
    have hij := (Finset.mem_erase.mp hj).1.symm
    filter_upwards [(measurePreserving_eval μ i).quasiMeasurePreserving.ae (hc i j hij)] with z hz
    simp only [f,F,Function.update_self,Function.update_of_ne hij]
    refine ⟨(ContinuousLinearMap.apply ℝ ℝ (b i (z i))).integrable_comp hz.1,?_⟩
    rw [← ContinuousLinearMap.integral_apply hz.1, hz.2]
    rfl
  · intro j hj
    have hij := (Finset.mem_erase.mp hj).1.symm
    have hL : eLpNorm (F j) 2 (Measure.pi μ) ≤ ENNReal.ofReal C :=
      (eLpNorm_comp_measurePreserving (p := 2) (hm i j hij).aestronglyMeasurable
        (mp_pair μ hij)).trans_le (hl i j hij)
    refine (eLpNorm_mono (g := A • F j) (hfm j hj).aestronglyMeasurable (fun z => ?_)).trans ?_
    · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hA,mul_comm]
      exact ((F j z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb i _) (norm_nonneg _))
    · refine (eLpNorm_const_smul A (F j) 2 (Measure.pi μ)).trans_le ?_
      rw [Real.enorm_eq_ofReal hA,ENNReal.ofReal_mul hA]
      exact mul_le_mul_right hL _

theorem bias_grad (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (b : Fin n → E → Pos d) (L : Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hbm : ∀ i, Measurable (b i)) (hb : ∀ i x, ‖b i x‖ ≤ A)
    (hm : ∀ i j, i ≠ j → Measurable (Function.uncurry (L i j)))
    (hc : ∀ i j, i ≠ j → ∀ᵐ x ∂μ i, Integrable (L i j x) (μ j) ∧ ∫ y, L i j x y ∂μ j = 0)
    (hl : ∀ i j, i ≠ j → eLpNorm (Function.uncurry (L i j)) 2 ((μ i).prod (μ j)) ≤ ENNReal.ofReal C) (hn : 0 < n) :
    let g := fun z : Fin n → E => ordered (fun i j => L i j (z i) (z j) (b i (z i)))
    Measurable g ∧ ∫⁻ z, ‖g z‖ₑ ∂Measure.pi μ ≤ ENNReal.ofReal (2 * Real.sqrt n * (A*C)) := by
  let g := fun i (z : Fin n → E) => ∑ j ∈ Finset.univ.erase i, L i j (z i) (z j) (b i (z i))
  have hr := bias_row μ b L hA hC hbm hb hm hc hl
  have hm' (i) : Measurable (g i) := (hr i).1
  let R := ENNReal.ofReal (2 * Real.sqrt n * (A*C))
  refine ⟨measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ => hm' i), ?_⟩
  calc
    _ ≤ ∫⁻ z, ‖(n:ℝ)⁻¹‖ₑ * ∑ i, ‖g i z‖ₑ ∂Measure.pi μ := by
      refine lintegral_mono fun z => ?_
      change ‖(n:ℝ)⁻¹ * (∑ i, g i z)‖ₑ ≤ _
      rw [enorm_mul]
      exact mul_le_mul_right (enorm_sum_le _ _) _
    _ ≤ ‖(n:ℝ)⁻¹‖ₑ * ∑ _ : Fin n, R := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => (hm' i).enorm),
        lintegral_finsetSum _ fun i _ => (hm' i).enorm]
      exact mul_le_mul_right (Finset.sum_le_sum fun i _ => (hr i).2) _
    _ = R := by
      rw [enorm_inv (by positivity : (n:ℝ) ≠ 0), Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Real.enorm_eq_ofReal (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      exact ENNReal.inv_mul_cancel_left (by positivity) (by finiteness)

#print axioms bias_grad
