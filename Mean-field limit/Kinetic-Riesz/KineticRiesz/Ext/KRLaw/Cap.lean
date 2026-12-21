module
public import KineticRiesz.Ext.KRLaw.Event
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


variable {s a b c η V R u lam C : ℝ} {δ : FailData d}
@[expose] def margin (d : ℕ) (s η lam R a c C : ℝ) (N : ℕ) : ℝ :=
  C * err d s η lam R a c N

theorem Powers.insert (H : Powers d s a b c η) (hδ : IsFailData d s δ)
    (hu : 0 < u) (hV : 0 < V) (hR : 0 < R) (hlam : 0 < lam) (hC : 0 ≤ C)
    {p : ℝ≥0∞} (hp : p < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      CanInsert (params δ j) (stepH a (2*n)) (sepB c (2*n)) V
        (screen δ j a b u (margin d s η lam R a c C) R (2*n)) n p := by
  apply H.evt hδ hu hV hR (Eventually.of_forall fun N =>
    mul_nonneg hC (H.nonneg hlam hR N).2.2) _ _ hp
  · simpa only [margin,mul_zero] using (H.hErr lam R).const_mul C
  · have h := (H.hhErr lam R).const_mul C
    rw [mul_zero] at h
    exact h.congr fun N => by ring

theorem mass_ge {E : ℕ → ℝ} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    {j : ℕ}
    (hp : CanInsert (params δ j) (stepH a (2*n)) (sepB c (2*n)) V
        (screen δ j a b u E R (2*n)) n ((2 : ℝ≥0∞)⁻¹)) :
    ENNReal.ofReal (Real.exp (-((2*n:ℕ):ℝ))) ≤
      Measure.pi (fun _ : Fin n => params δ j) (event δ j a b c u E V R n) := by
  have := params_prob hd hδ j
  refine le_trans ?_ (admit_ge (good_meas hd hδ _ _ _ _ _ _ _) hp)
  have h : ENNReal.ofReal (Real.exp (-2)) ≤ (2:ℝ≥0∞)⁻¹ := by
    have hp : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    rw [Real.exp_neg,ENNReal.ofReal_inv_of_pos (by positivity)]
    apply ENNReal.inv_le_inv.mpr
    simpa using ENNReal.ofReal_le_ofReal hp
  rw [show -((2*n:ℕ):ℝ) = n * (-2) by push_cast; ring, Real.exp_nat_mul,
    ENNReal.ofReal_pow (Real.exp_pos _).le]
  exact pow_le_pow_left' h n

end KineticRiesz.Pro.Round
