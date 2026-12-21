module

public import KineticRiesz.Pro.ClassDyadControl

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {E : Type*} [MeasurableSpace E] {n : ℕ} {b p a C ξ ζ D L ε : ℝ}

/-- The remainder in eq:expand after the V sum, the far and projected
pairs, and the errors estimated in TC-4–7 are separated. The bound need
only be true on the intended region. -/
def ComparisonError (μ : Fin n → Measure E) (G : Set (Fin n → E)) (X : (Fin n → E) → ℝ)
    (S : Finset ℕ) (U : ℕ → Fin n → Fin n → E → E → ℝ) (D L ε ξ : ℝ) : Prop :=
  ∃ (W : Fin n → Fin n → E → E → ℝ) (F : (Fin n → E) → ℝ),
    PairData μ W D (L * (1 + Real.log n)^L) ((n : ℝ)^(1-ε)) ∧
    Measurable F ∧ (∀ x, 0 ≤ F x) ∧
    (∫⁻ x, ENNReal.ofReal (F x) ∂Measure.pi μ) ≤ ENNReal.ofReal (D * (n : ℝ)^(-ξ)) ∧
    ∀ x ∈ G, X x ≤ D + |ustatNonident W (fun i x => x i) x| + |statSum S U x| + F x

/-- TC-8, eq:res and eq:err from the pairwise remainder. -/
theorem comparison_error_control (E : Type*) [MeasurableSpace E] (L : ℝ)
    (hb : 0 < b) (hp : 0 < p) (ha : 0 ≤ a) (hζ : 0 < ζ) (hζa : ζ*a < 1)
    (hC : 0 < C) (hD : 0 < D) (hε : 0 < ε) (hξ : ξ ≤ ζ*(p/2)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (U : ℕ → Fin n → Fin n → E → E → ℝ), DyadData μ U b p a C →
      ∀ (S : Finset ℕ) (G : Set (Fin n → E)) (X : (Fin n → E) → ℝ),
      ComparisonError μ G X S U D L ε ξ →
      ∃ P F : (Fin n → E) → ℝ, Measurable P ∧ Measurable F ∧
        (∀ x, 0 ≤ P x ∧ 0 ≤ F x) ∧ (∀ x ∈ G, X x ≤ A + P x + F x) ∧
        (∫⁻ x, ENNReal.ofReal (Real.exp (c * P x)) ∂Measure.pi μ) ≤ ENNReal.ofReal A ∧
        (∫⁻ x, ENNReal.ofReal (F x) ∂Measure.pi μ) ≤ ENNReal.ofReal (A * (n:ℝ)^(-ξ)) := by
  obtain ⟨c,A,hc,hA,hpair⟩ := pair_control E (L := L) ξ hD hε
  obtain ⟨d,B,hd,hB,hdy⟩ := dyad_control E hb hp ha hζ hζa hC hξ
  refine ⟨min (min c d / 2) c / 2,A+B+(D+1),by positivity, by positivity,?_⟩
  filter_upwards [hpair,hdy,eventually_ge_atTop 1] with n h1 h2 hn
  intro μ _ U hU S G X h
  obtain ⟨W,F,hW,hF,hF0,hF1,hX⟩ := h
  have hr : 0 ≤ (n:ℝ)^(-ξ) := by positivity
  have h3 := (h1 μ W hW).add (h2 μ U hU S) hA.le hB.le hr
  obtain ⟨P,E',hP,hE',hpt,h4,h5⟩ := h3.add (Controlled.small (c := c) hF hF0 hF1 hD.le hr)
    (by positivity) (by positivity) hr
  refine ⟨P,E',hP,hE',fun x => ⟨(hpt x).1, (hpt x).2.1⟩,?_,h4,h5⟩
  intro x hx
  linarith [(hpt x).2.2,hX x hx]

end KineticRiesz.Pro.Class
