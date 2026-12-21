module

public import KineticRiesz.Pro.ClassDyadicBudget
public import KineticRiesz.Pro.ClassPairTail

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {b p a B C : ℝ} {n : ℕ} {E : Type*} [MeasurableSpace E]

def DyadData (μ : Fin n → Measure E) (U : ℕ → Fin n → Fin n → E → E → ℝ)
    (b p a C : ℝ) : Prop :=
  ∀ k : ℕ, PairData μ (U k) (C * (b/2^k)^p)
      (C * (1 + Real.log n)^C * (b/2^k)^p)
      (C * (1 + Real.log n)^C * (b/2^k)^(-a))

def statSum (S : Finset ℕ) (U : ℕ → Fin n → Fin n → E → E → ℝ) (x : Fin n → E) : ℝ :=
  ustatNonident (fun i j z y => ∑ k ∈ S, U k i j z y) (fun i x => x i) x

theorem DyadData.sum {μ : Fin n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
    {U : ℕ → Fin n → Fin n → E → E → ℝ} (h : DyadData μ U b p a C)
    (hb : 0 < b) (hC : 0 < C) (S : Finset ℕ) :
    PairData μ (fun i j z y => ∑ k ∈ S, U k i j z y)
      (∑ k ∈ S, C * (b/2^k)^p) (∑ k ∈ S, C * (1 + Real.log n)^C * (b/2^k)^p)
      (∑ k ∈ S, C * (1 + Real.log n)^C * (b/2^k)^(-a)) := by
  have := Real.log_natCast_nonneg n
  exact PairData.sum S U (fun k _ => ⟨by positivity, by positivity, by positivity⟩) (fun k _ => h k)

theorem retained_data (E : Type*) [MeasurableSpace E]
    (hb : 0 < b) (hp : 0 < p) (ha : 0 ≤ a) (hB : 0 < B) (hBa : B*a < 1) (hC : 0 < C) :
    ∃ D L ε : ℝ, 0 < D ∧ 0 < L ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (U : ℕ → Fin n → Fin n → E → E → ℝ), DyadData μ U b p a C →
      ∀ (S : Finset ℕ) (r : ℝ), 0 ≤ r → (∀ k ∈ S, (n:ℝ)^(-B) ≤ b/2^k ∧ b/2^k ≤ r) →
      PairData μ (fun i j z y => ∑ k ∈ S, U k i j z y)
        (D * r^(p/2)) (L * (1 + Real.log n)^L) ((n : ℝ)^(1-ε)) := by
  obtain ⟨D,L,ε,hD,hL,hε,h1,h2,h3⟩ := dyad_budget hb hp ha hB hBa hC
  refine ⟨D,L,ε,hD,hL,hε,?_⟩
  filter_upwards [h3, eventually_ge_atTop 1] with n hn hn'
  intro μ _ U h S r hr hS
  exact (h.sum hb hC S).mono (h1 S r hr (fun k hk => (hS k hk).2)) (h2 S n hn')
    (hn S (fun k hk => (hS k hk).1))

end KineticRiesz.Pro.Class
