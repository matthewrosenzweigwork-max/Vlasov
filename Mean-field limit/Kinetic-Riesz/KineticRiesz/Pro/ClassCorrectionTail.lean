module

public import KineticRiesz.Pro.ClassRetainedData

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {b p a B C K : ℝ}

/-- Select a fixed upper cutoff for the correction after the constants
in lem:est are known. The lower cutoff and the admissible range of
scales are unchanged. -/
theorem correction_tail (E : Type*) [MeasurableSpace E]
    (hb : 0 < b) (hp : 0 < p) (ha : 0 ≤ a) (hB : 0 < B) (hBa : B*a < 1)
    (hC : 0 < C) (hK : 0 < K) :
    ∃ r A : ℝ, 0 < r ∧ 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (U : ℕ → Fin n → Fin n → E → E → ℝ), DyadData μ U b p a C →
      ∀ (S : Finset ℕ), (∀ k ∈ S, (n:ℝ)^(-B) ≤ b/2^k ∧ b/2^k ≤ r) →
      Measurable (statSum S U) ∧
      ∀ u : ℝ, 1 ≤ u/2 → u ≤ Real.log n ^ 2 →
        (∫⁻ x, scoreCost u (statSum S U) x ∂Measure.pi μ) ≤ ENNReal.ofReal A ∧
        Measure.pi μ {x | u/2 < |statSum S U x|} ≤ ENNReal.ofReal (A * Real.exp (-K*(u/2))) := by
  obtain ⟨D,L,ε,hD,_,hε,hd⟩ := retained_data E hb hp ha hB hBa hC
  obtain ⟨c,hc,ht⟩ := pair_tails E
  let β := c / (K+2)
  have hβ : 0 < β := by unfold β; positivity
  let r := (β/D)^(2/p)
  have hr : 0 < r := by unfold r; positivity
  have he : D * r^(p/2) = β := by
    unfold r
    rw [← Real.rpow_mul (by positivity : 0 ≤ β/D),
      show 2/p*(p/2) = 1 by field_simp, Real.rpow_one, mul_div_cancel₀ _ hD.ne']
  obtain ⟨A,hA,h⟩ := ht β hβ L ε hε
  refine ⟨r,A,hr,hA,?_⟩
  filter_upwards [hd,h] with n h1 h2
  intro μ _ U hU S hS
  have hh := h1 μ U hU S r hr.le hS
  rw [he] at hh
  have ht' := h2 μ _ hh
  rw [show c / β = K+2 by unfold β; field_simp] at ht'
  exact ⟨ht'.meas, fun u hu hu' => ht'.correction (by linarith) (by linarith) hu hu'⟩

end KineticRiesz.Pro.Class
