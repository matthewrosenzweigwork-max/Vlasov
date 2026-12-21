module

public import KineticRiesz.Pro.ClassComparisonError
public import KineticRiesz.Pro.ClassCorrectionTail
public import KineticRiesz.Pro.ClassExitDensity

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {E : Type*} [MeasurableSpace E] {n : ℕ}

def ComparisonLaw (ν : Measure E) (G : Set E) (X Q : E → ℝ)
    (r K c C e : ℝ) : Prop :=
  Measurable Q ∧ (∫⁻ x, scoreCost r Q x ∂ν) ≤ ENNReal.ofReal C ∧
  ν {x | r/2 < |Q x|} ≤ ENNReal.ofReal (C * Real.exp (-K*(r/2))) ∧
  ∃ P F : E → ℝ, Measurable P ∧ Measurable F ∧ (∀ x, 0 ≤ P x ∧ 0 ≤ F x) ∧
    (∀ x ∈ G, X x ≤ C + P x + F x) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (c * P x)) ∂ν) ≤ ENNReal.ofReal C ∧
    (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≤ ENNReal.ofReal (C*e)

theorem ComparisonLaw.mono {ν : Measure E} {G : Set E} {X Q : E → ℝ} {r K c C D e : ℝ}
    (h : ComparisonLaw ν G X Q r K c C e) (hCD : C ≤ D) (he : 0 ≤ e) :
    ComparisonLaw ν G X Q r K c D e := by
  obtain ⟨hm,h1,h2,P,F,hP,hF,h0,hx,h3,h4⟩ := h
  exact ⟨hm, h1.trans (ENNReal.ofReal_le_ofReal hCD),
    h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le)),
    P,F,hP,hF,h0,fun x hs => (hx x hs).trans (by gcongr),
    h3.trans (ENNReal.ofReal_le_ofReal hCD),
    h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD he))⟩

theorem dyadic_comparison_law (E : Type*) [MeasurableSpace E] {b p a B C K : ℝ}
    (hb : 0 < b) (hp : 0 < p) (ha : 1/2 ≤ a) (hB : 0 < B) (hBa : B*(a-1/2) < 1)
    (hC : 0 < C) (hK : 0 < K) :
    ∃ R : ℝ, 0 < R ∧
    ∀ D L ε ξ : ℝ, 0 < D → 0 < ε → ξ ≤ (1/(2*a))*(p/2) →
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (U V : ℕ → Fin n → Fin n → E → E → ℝ),
      DyadData μ U b (1/2+p) (a-1/2) C → DyadData μ V b p a C →
      ∀ (S : Finset ℕ), (∀ k ∈ S, (n:ℝ)^(-B) ≤ b/2^k ∧ b/2^k ≤ R) →
      ∀ (G : Set (Fin n → E)) (X : (Fin n → E) → ℝ),
      ComparisonError μ G X S V D L ε ξ →
      ∀ r : ℝ, 1 ≤ r/2 → r ≤ Real.log n ^ 2 →
        ComparisonLaw (Measure.pi μ) G X (statSum S U) r K c A ((n:ℝ)^(-ξ)) := by
  obtain ⟨R,Cq,hR,hCq,hq⟩ := correction_tail E hb (show 0 < 1/2 + p by positivity)
    (sub_nonneg.mpr ha) hB hBa hC hK
  refine ⟨R,hR,?_⟩
  intro D L ε ξ hD hε hξ
  have ha0 : 0 < a := by linarith
  have hζa : (1/(2*a))*a < 1 := by field_simp; linarith
  obtain ⟨c,Ce,hc,hCe,he⟩ := comparison_error_control E L hb hp ha0.le (by positivity)
    hζa hC hD hε hξ
  refine ⟨c,max Cq Ce,hc,by positivity,?_⟩
  filter_upwards [he,hq] with n h1 h2
  intro μ _ U V hU hV S hS G X hX r hr hr'
  have hq' := h2 μ U hU S hS
  obtain ⟨hcost,htail⟩ := hq'.2 r hr hr'
  obtain ⟨P,F,hP,hF,h0,hx,h3,h4⟩ := h1 μ V hV S G X hX
  have hC₁ := le_max_left Cq Ce
  have hC₂ := le_max_right Cq Ce
  exact ⟨hq'.1, hcost.trans (ENNReal.ofReal_le_ofReal hC₁),
    htail.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁ (Real.exp_pos _).le)),
    P,F,hP,hF,h0,fun x hs => (hx x hs).trans (by gcongr),
    h3.trans (ENNReal.ofReal_le_ofReal hC₂),
    h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₂ (by positivity)))⟩

end KineticRiesz.Pro.Class
