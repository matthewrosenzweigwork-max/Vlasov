module
public import KineticRiesz.Ext.ICSerre.Laguerre
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.ICSerre
variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
local notation "X" => EuclideanSpace ℝ (Fin n)


theorem ball_pos : 0 < volume.real (ball (0:X) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- A contact set of prescribed volume supplies two sufficiently separated
slopes, in the specific dual norm of the ellipsoid at this center. -/
theorem slope_diameter (hn : 0 < n) (T : X →ₗ[ℝ] X) {m : ℝ} (hm : 0 < m)
    {S : Set X} (hc : IsCompact S) (h : m * volume.real (ball (0:X) 1) ≤ volume.real S) :
    ∃ p ∈ S, ∃ q ∈ S, (|LinearMap.det T| * m) ^ (1 / (n : ℝ)) ≤ ‖T (p - q)‖ := by
  have hne : S.Nonempty := by
    by_contra hem
    have hpos := (mul_pos hm ball_pos).trans_le h
    simp [not_nonempty_iff_eq_empty.mp hem] at hpos
  obtain ⟨q,hq⟩ := hne
  have hh : ContinuousOn (fun p : X => ‖T (p-q)‖) S :=
    (T.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).norm.continuousOn
  obtain ⟨p,hp,hpq⟩ := hc.exists_isMaxOn ⟨q,hq⟩ hh
  refine ⟨p,hp,q,hq,?_⟩
  have hsub : T '' S ⊆ closedBall (T q) ‖T (p-q)‖ := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_eq_norm,← map_sub]
    exact hpq hz
  have hv := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [Measure.real,Measure.real, Measure.addHaar_image_linearMap,
    Measure.addHaar_closedBall volume _ (norm_nonneg _),finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _)] at hv
  have hh : |LinearMap.det T| * m ≤ ‖T (p-q)‖ ^ n := by
    apply le_of_mul_le_mul_right _ (ball_pos (n := n))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans hv
  have hh' := Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) hm.le) hh
    (by positivity : 0 ≤ 1 / (n:ℝ))
  rw [← Real.rpow_natCast_mul (norm_nonneg _),mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),
    Real.rpow_one] at hh'
  exact hh'

theorem laguerre_pair (hn : 0 < n)
    (x : ι → X) (T : ι → X →ₗ[ℝ] X) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (hsum : ∑ i, m i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ι → ℝ, ∀ i, ∃ p q : X, (|LinearMap.det (T i)| * m i) ^ (1 / (n : ℝ)) ≤
      ‖T i (p - q)‖ ∧ ‖p‖ ≤ 1 ∧ height x a p ≤ a i + inner ℝ p (x i) + ε ∧
      ‖q‖ ≤ 1 ∧ height x a q ≤ a i + inner ℝ q (x i) + ε := by
  let B := volume.real (ball (0:X) 1)
  have hB : 0 < B := ball_pos
  have hM : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  let w := fun i => (m i * B) / (∑ j, m j)
  have hw : ∑ i, w i = volume.real (closedBall (0:X) 1) := by
    have hvol : volume (closedBall (0:X) 1) = volume (ball (0:X) 1) := by
      rw [Measure.addHaar_closedBall volume _ zero_le_one]
      simp
    rw [Measure.real, hvol]
    unfold w
    rw [← Finset.sum_div,← Finset.sum_mul, mul_div_cancel_left₀ B hM.ne']
    rfl
  obtain ⟨a,ha⟩ := laguerre x w (fun i => (div_pos (mul_pos (hm i) hB) hM).le) hw hε
  refine ⟨a,fun i => ?_⟩
  obtain ⟨S,hc,hs,hnear⟩ := ha i
  have hj : m i * B ≤ w i := (le_div_iff₀ hM).mpr
    (mul_le_of_le_one_right (mul_pos (hm i) hB).le hsum)
  obtain ⟨p,hp,q,hq,hpq⟩ := slope_diameter hn (T i) (hm i) hc (hj.trans hs)
  exact ⟨p,q,hpq,(hnear p hp).1,(hnear p hp).2,hnear q hq⟩

#print axioms laguerre_pair
end KineticRiesz.Pro.ICSerre
