module
public import KineticRiesz.Pro.MainCThreeRow

/-! Applying the mixed row estimate before restoring the first mean. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {p : ℝ} {G : Phase d → Phase d → Phase d → ℝ}


def mcost (N : ℕ) (p : ℝ) (C X Y : ℝ≥0∞) : ℝ≥0∞ :=
  C * (8 * ENNReal.ofReal ((N:ℝ) ^ (1/(2:ℝ))) * X + 8 * ENNReal.ofReal ((N:ℝ) ^ (1/p)) * Y)

theorem middle_sum (hp : 1 ≤ p) (hp2 : p ≤ 2) (J : Finset (Fin N))
    {W : Phase d → Phase d → ℝ} {A B : Phase d × Phase d → ℝ} {C : ℝ≥0∞}
    (ha : Measurable A) (hb : Measurable B)
    (hW : ∀ x, Measurable (W x)) (hW0 : ∀ x z, 0 ≤ W x z)
    (hWb : ∀ x, eLpNorm (W x) (ENNReal.ofReal p) μ ≤ C)
    (hh : Measurable (fun q : Phase d × Phase d × Phase d => G q.1 q.2.1 q.2.2))
    (hj : ∀ᵐ x ∂μ, ∀ z, ∃ F : Phase d → ℝ, Measurable F ∧ Integrable F μ ∧
      (∀ᵐ y ∂μ, ‖F y‖ ≤ W x z * (‖A (x,y)‖ + ‖B (x,y)‖)) ∧
      ∀ᵐ y ∂μ, G x y z = F y - ∫ u, F u ∂μ) :
    eLpNorm (fun q : Phase d × Phase d × Config d N => ∑ j ∈ J, G q.1 (q.2.2 j) q.2.1)
      (ENNReal.ofReal p) (μ.prod (μ.prod (Measure.pi fun _ : Fin N => μ))) ≤
      mcost N p C (eLpNorm A (ENNReal.ofReal 2) (μ.prod μ))
        (eLpNorm B (ENNReal.ofReal p) (μ.prod μ)) := by
  let P := Measure.pi fun _ : Fin N => μ
  let S := fun q : Phase d × Phase d × Config d N => ∑ j ∈ J, G q.1 (q.2.2 j) q.2.1
  have hs : Measurable S := Finset.measurable_fun_sum J fun j _ =>
    hh.comp (show Measurable fun q : Phase d × Phase d × Config d N => (q.1,q.2.2 j,q.2.1) by fun_prop)
  let X := fun x => eLpNorm (fun y => A (x,y)) (ENNReal.ofReal 2) μ
  let Y := fun x => eLpNorm (fun y => B (x,y)) (ENNReal.ofReal p) μ
  let D := fun x => mcost N p 1 (X x) (Y x)
  have hX : Measurable X := mfold_meas (by norm_num : (1:ℝ) ≤ 2) ha
  have hY : Measurable Y := mfold_meas hp hb
  have hD : Measurable D := by unfold D mcost; fun_prop
  rw [mfold hp hs]
  have hip : 0 < ENNReal.ofReal p := zero_lt_one.trans_le (mge hp)
  refine le_trans (b := eLpNorm (fun x => C * D x) (ENNReal.ofReal p) μ) ?_ ?_
  · apply eLpNorm_mono_enorm_ae (mfold_meas hp hs).aestronglyMeasurable
    filter_upwards [hj] with x hx
    have hs' : Measurable (fun q => S (x,q)) := hs.comp (measurable_const.prodMk measurable_id)
    simp only [menorm]
    rw [mfold hp hs']
    refine le_trans (b := eLpNorm (fun z => D x * ENNReal.ofReal (W x z)) (ENNReal.ofReal p) μ) ?_ ?_
    · apply eLpNorm_mono_enorm (mfold_meas hp hs').aestronglyMeasurable
      intro z
      simp only [menorm]
      obtain ⟨F,hF,hi,hb',he⟩ := hx z
      have h1 := middle_two hp hp2 (hW0 x z) hF hi (ha.comp (measurable_const.prodMk measurable_id)) hb' J
      rw [mul_comm]
      unfold D mcost
      rw [one_mul]
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h1
      have h2 : ∀ᵐ Z ∂P, ∀ j ∈ J, G x (Z j) z = F (Z j) - ∫ u, F u ∂μ :=
        (eventually_all_finset J).mpr fun j _ =>
          (measurePreserving_eval (fun _ : Fin N => μ) j).quasiMeasurePreserving.ae he
      exact h2.mono fun Z hZ => Finset.sum_congr rfl hZ
    · rw [eLpNorm_const_mul_ennreal_of_pos hip, mul_comm C]
      refine mul_le_mul_right (le_trans ?_ (hWb x)) _
      apply eLpNorm_mono_enorm ((hW x).ennreal_ofReal.aestronglyMeasurable)
      intro z
      rw [menorm,Real.enorm_eq_ofReal (hW0 x z)]
  · rw [eLpNorm_const_mul_ennreal_of_pos hip]
    unfold D mcost
    simp only [one_mul]
    apply mul_le_mul_right
    refine (eLpNorm_add_le (f := fun x => 8 * ENNReal.ofReal ((N:ℝ) ^ (1/(2:ℝ))) * X x)
      (g := fun x => 8 * ENNReal.ofReal ((N:ℝ) ^ (1/p)) * Y x) (mge hp)).trans ?_
    rw [eLpNorm_const_mul_ennreal_of_pos hip,eLpNorm_const_mul_ennreal_of_pos hip,
      mfold (by norm_num : (1:ℝ) ≤ 2) ha,mfold hp hb]
    exact add_le_add (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal hp2)) _) le_rfl

#print axioms middle_sum
