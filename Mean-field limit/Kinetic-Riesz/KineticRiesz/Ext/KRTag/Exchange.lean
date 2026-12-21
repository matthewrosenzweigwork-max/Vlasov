module
public import KineticRiesz.Ext.KRTag.Impulse
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import KineticRiesz.Impl.LaneE.CriterionSymm
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
variable {d N : ℕ}

/-- For each label, its error truncated at one has the same expectation
as the mean of the truncated errors. -/
lemma clipped_exchange {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hP : IsSymmetric P) (D : Fin N → Config d N → ℝ≥0∞) (hm : ∀ i, Measurable (D i))
    (hs : ∀ i Z (σ : Equiv.Perm (Fin N)), D i (Z ∘ σ) = D (σ i) Z)
    (i : Fin N) (η : ℝ≥0∞) :
    (∫⁻ Z, min 1 (D i Z) ∂P) ≤ η + P {Z | η ≤ (N:ℝ≥0∞)⁻¹ * ∑ j, D j Z} := by
  let X (j : Fin N) (Z : Config d N) := min 1 (D j Z)
  have hx (j : Fin N) : Measurable (X j) := measurable_const.min (hm j)
  have hid (j : Fin N) : (∫⁻ Z, X j Z ∂P) = ∫⁻ Z, X i Z ∂P := by
    let σ := Equiv.swap i j
    have hσ : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
    have e : (fun Z => X j Z) = (fun Z : Config d N => X i (Z ∘ σ)) := by
      funext Z
      simp only [X, hs, σ, Equiv.swap_apply_left]
    rw [e,← lintegral_map (hx i) hσ,hP σ]
  have hn : (N:ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_ne_zero
    (by have := i.isLt; omega)))
  have ht : (N:ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  let B := {Z | η ≤ (N:ℝ≥0∞)⁻¹ * ∑ j, D j Z}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    ((Finset.measurable_sum _ fun j _ => hm j).const_mul _)
  calc
    _ = ∫⁻ Z, (N:ℝ≥0∞)⁻¹ * ∑ j, X j Z ∂P := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hx j),
        lintegral_finsetSum _ fun j _ => hx j]
      simp_rw [hid]
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        ENNReal.inv_mul_cancel hn ht,one_mul]
    _ ≤ ∫⁻ Z, η + B.indicator (fun _ => (1:ℝ≥0∞)) Z ∂P := by
      refine lintegral_mono fun Z => ?_
      by_cases hz : Z ∈ B
      · rw [indicator_of_mem hz]
        apply le_trans _ le_add_self
        have hsum : ∑ j, X j Z ≤ (N:ℝ≥0∞) := by
          simpa using Finset.sum_le_sum (s := Finset.univ)
            (f := fun j => X j Z) (g := fun _ => (1:ℝ≥0∞)) (fun j _ => min_le_left _ _)
        exact (mul_le_mul_right hsum _).trans_eq (ENNReal.inv_mul_cancel hn ht)
      · rw [indicator_of_notMem hz,add_zero]
        exact (mul_le_mul_right (Finset.sum_le_sum (fun j _ => min_le_right 1 (D j Z))) _).trans
          (le_of_not_ge hz)
    _ = _ := by
      rw [lintegral_add_left measurable_const,lintegral_indicator hB,lintegral_const,
        setLIntegral_const,measure_univ,mul_one,one_mul]

theorem exchange_label {P : (n : ℕ) → Measure (Config d n)}
    [∀ n, IsProbabilityMeasure (P n)] (hP : ∀ n, IsSymmetric (P n))
    (D : (n : ℕ) → Fin n → Config d n → ℝ≥0∞) (hm : ∀ n i, Measurable (D n i))
    (hs : ∀ n i Z (σ : Equiv.Perm (Fin n)), D n i (Z ∘ σ) = D n (σ i) Z)
    (hmean : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      P n {Z | η ≤ (n:ℝ≥0∞)⁻¹ * ∑ j, D n j Z}) atTop (𝓝 0))
    {k : ℕ} (i : Fin k) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => P (k+n) {Z | ε ≤ D (k+n) (Fin.castAdd n i) Z}) atTop (𝓝 0) := by
  let X (n : ℕ) (Z : Config d (k+n)) := min 1 (D (k+n) (Fin.castAdd n i) Z)
  have hX : Tendsto (fun n => ∫⁻ Z, X n Z ∂P (k+n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have hlim := (hmean (δ/2) (ENNReal.half_pos hδ.ne')).comp (tendsto_atTop_mono
      (f := fun n : ℕ => n) (g := fun n => k+n) (fun n => Nat.le_add_left _ _) tendsto_id)
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim (δ/2) (ENNReal.half_pos hδ.ne')] with n hn
    exact (clipped_exchange (hP (k+n)) (D (k+n)) (hm (k+n)) (hs (k+n)) (Fin.castAdd n i)
      (δ/2)).trans ((add_le_add le_rfl hn).trans_eq (ENNReal.add_halves δ))
  have he : 0 < min 1 ε := lt_min one_pos hε
  have ht : min 1 ε ≠ ∞ := ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top)
  have hlim := ENNReal.Tendsto.mul_const hX (Or.inr (ENNReal.inv_ne_top.mpr he.ne'))
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun n => ?_)
  rw [← div_eq_mul_inv]
  refine le_trans (measure_mono (t := {Z | min 1 ε ≤ X n Z}) (fun Z hz => by
    change min 1 ε ≤ min 1 (D (k+n) (Fin.castAdd n i) Z)
    exact min_le_min le_rfl hz))
    (meas_ge_le_lintegral_div ?_ he.ne' ht)
  exact (measurable_const.min (hm _ _)).aemeasurable

#print axioms exchange_label
end KineticRiesz.Pro.Tagged
