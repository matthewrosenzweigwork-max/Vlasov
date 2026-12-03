/- Statement audit, exact-type checks (final verification 2026-12-03).
   Independent reconstruction of Theorem 1.1, both cases of Corollary 1.2, and Theorem 6.1. Each `example` is at the reconstructed type and its body is
   `exact <export>`. Run from the repository root:  lake env lean <this file>
   EXPECTED OUTPUT: exactly eight `#print axioms` lines, each
     '<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
   for the eight names in the order printed below, and no errors, warnings or `sorry`. -/
import Mathlib
import TerminalFieldCoulomb.EndToEnd

open MeasureTheory ProbabilityTheory Filter Topology Set TerminalFieldCoulomb
open scoped ENNReal NNReal

/-- anchor `thm_simple`: reconstructed type. -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C_T : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
    (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
          (∃ X V, IsGlobalCollisionFreeSolution P N (ν N) X₀ V₀ W X V) ∧
            PathwiseUnique P N (ν N) X₀ V₀ W) ∧
    (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
        (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
        (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
        ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν N) (X₀ N) (V₀ N) (W N) (X N) (V N),
        -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
        Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
            wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
              (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
        -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
        Tendsto (fun N => ∫⁻ ω,
            wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
        -- rate L43, both quantities, eventually in N
        ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
          (∫⁻ ω, wasserstein 2
              (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100))) ∧
          (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
              (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100)))) :=
  by exact TerminalFieldCoulomb.thm_simple T hT f₀ hf₀ f hf hfs Φ hΦ

/-- anchor `cor_frozen_a`: reconstructed type. -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 2 / 3 →
    (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
          (∃ X V, IsGlobalCollisionFreeSolution P N ((N : ℝ) ^ (-δ)) X₀ V₀ W X V) ∧
            PathwiseUnique P N ((N : ℝ) ^ (-δ)) X₀ V₀ W) ∧
    (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
        (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
        (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
        ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N ((N : ℝ) ^ (-δ)) (X₀ N) (V₀ N) (W N) (X N) (V N),
        -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
        Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
            wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
              (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
        -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
        Tendsto (fun N => ∫⁻ ω,
            wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
        -- rate L43, both quantities, eventually in N
        ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
          (∫⁻ ω, wasserstein 2
              (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100))) ∧
          (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
              (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100)))) :=
  by exact TerminalFieldCoulomb.cor_frozen_a T hT f₀ hf₀ f hf hfs Φ hΦ

/-- anchor `cor_frozen_b`: reconstructed type. -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C : ℝ, ∀ L : ℕ → ℝ, Tendsto (fun N : ℕ => L N / Real.sqrt (Real.log N)) atTop atTop →
      Tendsto (fun N : ℕ => L N / Real.log N) atTop (𝓝 0) →
    (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
          (∃ X V, IsGlobalCollisionFreeSolution P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W X V) ∧
            PathwiseUnique P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W) ∧
    (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
        (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
        (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
        ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) (X₀ N) (V₀ N) (W N) (X N) (V N),
        -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
        Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
            wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
              (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
        -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
        Tendsto (fun N => ∫⁻ ω,
            wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
        -- rate L43, both quantities, eventually in N
        ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
          (∫⁻ ω, wasserstein 2
              (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100))) ∧
          (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
              (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100)))) :=
  by exact TerminalFieldCoulomb.cor_frozen_b T hT f₀ hf₀ f hf hfs Φ hΦ

/-- anchor `thm_cube`: reconstructed type. -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C_T' : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T' < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
    (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
          (∃ X V, IsGlobalCollisionFreeSolution P N (ν N) X₀ V₀ W X V) ∧
            PathwiseUnique P N (ν N) X₀ V₀ W) ∧
    (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
        (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
        (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
        ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν N) (X₀ N) (V₀ N) (W N) (X N) (V N),
        -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
        Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
            wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
              (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
        -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
        Tendsto (fun N => ∫⁻ ω,
            wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
        -- rate L43, both quantities, eventually in N
        ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
          (∫⁻ ω, wasserstein 2
              (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
              ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100))) ∧
          (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
              (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
            ENNReal.ofReal (C * Real.exp
              (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100)))) :=
  by exact TerminalFieldCoulomb.thm_cube T hT f₀ hf₀ f hf hfs Φ hΦ

/-- end-to-end `thm_simple`: reconstructed type (f, Φ produced, unique, then the conclusion). -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g → ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C_T : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
          (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
            c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
        (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
            IsStandardLaunch P N f₀ X₀ V₀ W →
              (∃ X V, IsGlobalCollisionFreeSolution P N (ν N) X₀ V₀ W X V) ∧
                PathwiseUnique P N (ν N) X₀ V₀ W) ∧
        (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
            [∀ N, IsProbabilityMeasure (P N)]
            (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
            (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
            (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
            ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν N) (X₀ N) (V₀ N) (W N) (X N) (V N),
            -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
            Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                  (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
            -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
            Tendsto (fun N => ∫⁻ ω,
                wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
            -- rate L43, both quantities, eventually in N
            ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
              (∫⁻ ω, wasserstein 2
                  (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100))) ∧
              (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                  (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100)))) :=
  by exact TerminalFieldCoulomb.EndToEnd.thm_simple T hT f₀ hf₀

/-- end-to-end `cor_frozen_a`: reconstructed type (f, Φ produced, unique, then the conclusion). -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g → ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 2 / 3 →
        (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
            IsStandardLaunch P N f₀ X₀ V₀ W →
              (∃ X V, IsGlobalCollisionFreeSolution P N ((N : ℝ) ^ (-δ)) X₀ V₀ W X V) ∧
                PathwiseUnique P N ((N : ℝ) ^ (-δ)) X₀ V₀ W) ∧
        (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
            [∀ N, IsProbabilityMeasure (P N)]
            (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
            (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
            (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
            ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N ((N : ℝ) ^ (-δ)) (X₀ N) (V₀ N) (W N) (X N) (V N),
            -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
            Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                  (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
            -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
            Tendsto (fun N => ∫⁻ ω,
                wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
            -- rate L43, both quantities, eventually in N
            ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
              (∫⁻ ω, wasserstein 2
                  (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100))) ∧
              (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                  (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100)))) :=
  by exact TerminalFieldCoulomb.EndToEnd.cor_frozen_a T hT f₀ hf₀

/-- end-to-end `cor_frozen_b`: reconstructed type (f, Φ produced, unique, then the conclusion). -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g → ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C : ℝ, ∀ L : ℕ → ℝ, Tendsto (fun N : ℕ => L N / Real.sqrt (Real.log N)) atTop atTop →
          Tendsto (fun N : ℕ => L N / Real.log N) atTop (𝓝 0) →
        (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
            IsStandardLaunch P N f₀ X₀ V₀ W →
              (∃ X V, IsGlobalCollisionFreeSolution P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W X V) ∧
                PathwiseUnique P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W) ∧
        (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
            [∀ N, IsProbabilityMeasure (P N)]
            (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
            (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
            (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
            ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) (X₀ N) (V₀ N) (W N) (X N) (V N),
            -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
            Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                  (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
            -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
            Tendsto (fun N => ∫⁻ ω,
                wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
            -- rate L43, both quantities, eventually in N
            ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
              (∫⁻ ω, wasserstein 2
                  (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100))) ∧
              (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                  (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100)))) :=
  by exact TerminalFieldCoulomb.EndToEnd.cor_frozen_b T hT f₀ hf₀

/-- end-to-end `thm_cube`: reconstructed type (f, Φ produced, unique, then the conclusion). -/
example (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g → ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C_T' : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
          (∃ c, C_T' < c ∧ ∀ᶠ N : ℕ in atTop,
            c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
        (∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
            IsStandardLaunch P N f₀ X₀ V₀ W →
              (∃ X V, IsGlobalCollisionFreeSolution P N (ν N) X₀ V₀ W X V) ∧
                PathwiseUnique P N (ν N) X₀ V₀ W) ∧
        (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
            [∀ N, IsProbabilityMeasure (P N)]
            (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
            (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
            (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
            ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν N) (X₀ N) (V₀ N) (W N) (X N) (V N),
            -- (eq:benchmark) E sup_t W_1(μ_N(t), f_t) → 0
            Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                  (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
            -- (eq:pathclaim) E W_2^2(path empirical, Φ⁰_# f₀) → 0
            Tendsto (fun N => ∫⁻ ω,
                wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
            -- rate L43, both quantities, eventually in N
            ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
              (∫⁻ ω, wasserstein 2
                  (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                  ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100))) ∧
              (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                  (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                ENNReal.ofReal (C * Real.exp
                  (-(min (Real.log (1 / (ν N))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (ν N)))) / 100)))) :=
  by exact TerminalFieldCoulomb.EndToEnd.thm_cube T hT f₀ hf₀

#print axioms TerminalFieldCoulomb.thm_simple
#print axioms TerminalFieldCoulomb.cor_frozen_a
#print axioms TerminalFieldCoulomb.cor_frozen_b
#print axioms TerminalFieldCoulomb.thm_cube
#print axioms TerminalFieldCoulomb.EndToEnd.thm_simple
#print axioms TerminalFieldCoulomb.EndToEnd.cor_frozen_a
#print axioms TerminalFieldCoulomb.EndToEnd.cor_frozen_b
#print axioms TerminalFieldCoulomb.EndToEnd.thm_cube
