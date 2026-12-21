module

public import KineticRiesz.Pro.ClassJoint
public import KineticRiesz.Pro.ClassGronwall

/-! Average comparison of the representative trajectories in the weights of
the actual labelled array. A deterministic uniform error in the acceleration
only affects the admissible threshold. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF

variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c T : ℝ}
variable {μ h : Phase d → ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

lemma bounded_average {I : Type*} [Fintype I] (hc : Fintype.card I = N) (b : I → ℝ≥0∞)
    {v : ℝ≥0∞} (hb : ∀ i, b i ≤ v) :
    (N : ℝ≥0∞)⁻¹ * ∑ i, b i ≤ v := by
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => hb i) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

theorem integrated_average {I X : Type*} [Fintype I] [MeasurableSpace X] (hc : Fintype.card I = N)
    (ν : Measure X) [SFinite ν] (hT : 0 ≤ T) (G : I → X → ℝ → ℝ≥0∞)
    (hm : ∀ i, Measurable (Function.uncurry (G i))) {B : ℝ≥0∞}
    (ht : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∫⁻ x, G i x t ∂ν ≤ B) :
    ∫⁻ x, (N : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ t in Ioc (0 : ℝ) T, G i x t ∂volume ∂ν ≤
      ENNReal.ofReal T * B := by
  have hi (i : I) : Measurable (fun x => ∫⁻ t in Ioc (0 : ℝ) T, G i x t) :=
    (hm i).lintegral_prod_right
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hi i),
    lintegral_finsetSum _ fun i _ => hi i]
  refine bounded_average hc _ fun i => ?_
  rw [lintegral_lintegral_swap (hm i).aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ : ℝ => B)
    (fun t ht' => ht t ⟨ht'.1.le, ht'.2⟩ i)).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

theorem average_deviation {I X : Type*} [Fintype I] [MeasurableSpace X]
    (hc : Fintype.card I = N) (ν : Measure X) [SFinite ν] (S : Set X)
    (hT : 0 ≤ T) (G : I → X → ℝ → ℝ≥0∞)
    (hm : ∀ i, Measurable (Function.uncurry (G i))) {B : ℝ≥0∞}
    (ht : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∫⁻ x in S, G i x t ∂ν ≤ B)
    {ε τ D L : ℝ≥0∞} (hτ : τ ≠ 0) (hτ' : τ ≠ ⊤) (hgap : (D + τ) * L < ε)
    (E : I → X → ℝ≥0∞)
    (hpath : ∀ x ∈ S, ∀ i, E i x ≤ (D + ∫⁻ t in Ioc (0 : ℝ) T, G i x t) * L) :
    ν {x | x ∈ S ∧ ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i, E i x} ≤ ENNReal.ofReal T * B / τ := by
  let Xavg := fun x => (N : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ t in Ioc (0 : ℝ) T, G i x t
  have hmeas : Measurable Xavg := measurable_const.mul
    (Finset.measurable_fun_sum _ fun i _ => (hm i).lintegral_prod_right)
  have hu : {x | x ∈ S ∧ ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i, E i x} ⊆ {x | τ ≤ Xavg x} ∩ S := by
    rintro x ⟨hx, hx'⟩
    refine ⟨?_, hx⟩
    by_contra hbad
    have ha : (N : ℝ≥0∞)⁻¹ * ∑ _i : I, D ≤ D := bounded_average hc _ (fun _ => le_rfl)
    apply hgap.not_ge
    refine hx'.trans ((mul_le_mul_right (Finset.sum_le_sum fun i _ => hpath x hx i) _).trans ?_)
    rw [← Finset.sum_mul, ← mul_assoc, Finset.sum_add_distrib, mul_add]
    exact mul_le_mul_left (add_le_add ha (le_of_not_ge hbad)) _
  refine (measure_mono hu).trans ?_
  rw [← Measure.restrict_apply (measurableSet_le measurable_const hmeas)]
  exact (meas_ge_le_lintegral_div hmeas.aemeasurable hτ hτ').trans
    (ENNReal.div_le_div_right (integrated_average hc _ hT G hm ht) _)

end KineticRiesz.Pro.Class
