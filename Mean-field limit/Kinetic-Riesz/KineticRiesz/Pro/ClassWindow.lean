module

public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

/-- TC-3, the exponent selected before the dyadic truncation. -/
theorem exists_correction_exponent {p e : ℝ} (hp : 2 ≤ p) (he : 0 ≤ e) (he' : e < 1/4) :
    let a := p/2 + e
    let Δ := p-a
    ∃ B : ℝ, 0 < B ∧ 1 < B * Δ ∧ B * (a-1/2) < 1 ∧ B * e < 1/2 := by
  intro a Δ
  have hgap : max (a-1/2) (2*e) < Δ := by
    unfold Δ a; rw [max_lt_iff]; constructor <;> linarith
  obtain ⟨x,hx,hx'⟩ := exists_between hgap
  obtain ⟨hx1,hx2⟩ := max_lt_iff.mp hx
  have hx0 : 0 < x := by linarith
  refine ⟨x⁻¹, inv_pos.mpr hx0, ?_, ?_, ?_⟩
  · rw [lt_inv_mul_iff₀ hx0]; linarith
  · rw [inv_mul_lt_iff₀ hx0]; linarith
  · rw [inv_mul_lt_iff₀ hx0]; linarith

theorem window_derivative {F : ℝ → ℝ} (hF : Continuous F) (τ t : ℝ) :
    HasDerivAt (fun s => ∫ u in s..s+τ, F u) (F (t+τ) - F t) t := by
  let G := fun s => ∫ u in (0 : ℝ)..s, F u
  have hG (x : ℝ) : HasDerivAt G (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have h1 : HasDerivAt (fun s => G (s+τ)) (F (t+τ)) t := by
    simpa only [Function.comp_def, mul_one] using (hG (t+τ)).comp t ((hasDerivAt_id' t).add_const τ)
  have he : (fun s => ∫ u in s..s+τ, F u) = (fun s => G (s+τ) - G s) := by
    funext s
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 s) (hF.intervalIntegrable s (s+τ)))
  rw [he]
  exact h1.sub (hG t)

/-- Differentiating a triangular average along a translated orbit. -/
theorem triangular_derivative {F : ℝ → ℝ} (hF : Continuous F) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    HasDerivAt (fun s => ∫ v in (0 : ℝ)..τ, (1-v/τ)*F (s+v))
      (τ⁻¹ * (∫ v in (0 : ℝ)..τ, F (t+v)) - F t) t := by
  let G := fun u => u * F u
  have hg : Continuous G := continuous_id.mul hF
  have he (s : ℝ) : (∫ v in (0 : ℝ)..τ, (1-v/τ)*F (s+v)) =
      (1 + s/τ) * (∫ u in s..s+τ, F u) - τ⁻¹ * (∫ u in s..s+τ, G u) := by
    have ht := intervalIntegral.integral_comp_add_left
      (fun u => (1 + s/τ) * F u - τ⁻¹ * G u) (a := 0) (b := τ) s
    rw [add_zero, intervalIntegral.integral_sub ((hF.intervalIntegrable _ _).const_mul _)
      ((hg.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at ht
    rw [← ht]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    unfold G
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left F t, add_zero]
  have h1 := (((hasDerivAt_id' t).div_const τ).const_add 1).mul (window_derivative hF τ t)
  have h2 := (window_derivative hg τ t).const_mul (τ⁻¹)
  convert h1.sub h2 using 1
  unfold G
  field_simp
  ring

end KineticRiesz.Pro.Class
