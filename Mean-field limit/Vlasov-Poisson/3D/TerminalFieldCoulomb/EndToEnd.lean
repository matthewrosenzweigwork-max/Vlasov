import Mathlib
import TerminalFieldCoulomb.Frozen.ThmSimple
import TerminalFieldCoulomb.Frozen.CorFrozenA
import TerminalFieldCoulomb.Frozen.CorFrozenB
import TerminalFieldCoulomb.Frozen.ThmCube
import TerminalFieldCoulomb.Frozen.ExistsUniqueClassicalVP
import TerminalFieldCoulomb.Frozen.ExistsUniqueCharacteristicFlow

 






namespace TerminalFieldCoulomb.EndToEnd

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- End-to-end form of `TerminalFieldCoulomb.thm_simple` (Theorem 1.1 (thm:simple, the corresponding source passage)).
The Vlasov–Poisson solution `f` (normalization `1`, the shared frozen class
`IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f`) and the characteristic flow `Φ` on
`[0, T]` are produced by the sealed `exists_unique_classicalVP` (proved by rescaling from
`Glassey.glassey_thm_4_1_1_plasma_proof`, the internal proof that the sealed anchor
`glassey_thm_4_1_1_plasma` wraps; the anchor constant itself is not referenced) and
`exists_unique_characteristicFlow`; `f` is unique for `t ≥ 0` and `Φ` on `[0, T]`.
The final conjunct is the frozen conclusion of `thm_simple`, verbatim, for these `f`, `Φ`, `hΦ`. -/
theorem thm_simple (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g →
          ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C_T : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
          (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
            c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
          (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
              Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                  wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                    (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
              Tendsto (fun N => ∫⁻ ω,
                  wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
              ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
                (∫⁻ ω, wasserstein 2
                    (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) ∧
                (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                    (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100)))) := by
  obtain ⟨f, ⟨hf, hfs⟩, hfu⟩ := exists_unique_classicalVP f₀ hf₀
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_unique_characteristicFlow T hT f₀ hf₀ f hf hfs
  exact ⟨f, ⟨hf, hfs⟩, hfu, Φ, hΦ, hΦu,
    _root_.TerminalFieldCoulomb.thm_simple T hT f₀ hf₀ f hf hfs Φ hΦ⟩

/-- End-to-end form of `TerminalFieldCoulomb.cor_frozen_a` (Corollary 1.2 (cor:frozen), first case, the corresponding source passage).
The Vlasov–Poisson solution `f` (normalization `1`, the shared frozen class
`IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f`) and the characteristic flow `Φ` on
`[0, T]` are produced by the sealed `exists_unique_classicalVP` (proved by rescaling from
`Glassey.glassey_thm_4_1_1_plasma_proof`, the internal proof that the sealed anchor
`glassey_thm_4_1_1_plasma` wraps; the anchor constant itself is not referenced) and
`exists_unique_characteristicFlow`; `f` is unique for `t ≥ 0` and `Φ` on `[0, T]`.
The final conjunct is the frozen conclusion of `cor_frozen_a`, verbatim, for these `f`, `Φ`, `hΦ`. -/
theorem cor_frozen_a (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g →
          ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 2 / 3 →
          (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
              Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                  wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                    (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
              Tendsto (fun N => ∫⁻ ω,
                  wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
              ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
                (∫⁻ ω, wasserstein 2
                    (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100))) ∧
                (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                    (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100)))) := by
  obtain ⟨f, ⟨hf, hfs⟩, hfu⟩ := exists_unique_classicalVP f₀ hf₀
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_unique_characteristicFlow T hT f₀ hf₀ f hf hfs
  exact ⟨f, ⟨hf, hfs⟩, hfu, Φ, hΦ, hΦu,
    _root_.TerminalFieldCoulomb.cor_frozen_a T hT f₀ hf₀ f hf hfs Φ hΦ⟩

/-- End-to-end form of `TerminalFieldCoulomb.cor_frozen_b` (Corollary 1.2 (cor:frozen), second case, the corresponding source passage).
The Vlasov–Poisson solution `f` (normalization `1`, the shared frozen class
`IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f`) and the characteristic flow `Φ` on
`[0, T]` are produced by the sealed `exists_unique_classicalVP` (proved by rescaling from
`Glassey.glassey_thm_4_1_1_plasma_proof`, the internal proof that the sealed anchor
`glassey_thm_4_1_1_plasma` wraps; the anchor constant itself is not referenced) and
`exists_unique_characteristicFlow`; `f` is unique for `t ≥ 0` and `Φ` on `[0, T]`.
The final conjunct is the frozen conclusion of `cor_frozen_b`, verbatim, for these `f`, `Φ`, `hΦ`. -/
theorem cor_frozen_b (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g →
          ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C : ℝ, ∀ L : ℕ → ℝ, Tendsto (fun N : ℕ => L N / Real.sqrt (Real.log N)) atTop atTop →
          Tendsto (fun N : ℕ => L N / Real.log N) atTop (𝓝 0) →
          (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
              Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                  wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                    (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
              Tendsto (fun N => ∫⁻ ω,
                  wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
              ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
                (∫⁻ ω, wasserstein 2
                    (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100))) ∧
                (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                    (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100)))) := by
  obtain ⟨f, ⟨hf, hfs⟩, hfu⟩ := exists_unique_classicalVP f₀ hf₀
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_unique_characteristicFlow T hT f₀ hf₀ f hf hfs
  exact ⟨f, ⟨hf, hfs⟩, hfu, Φ, hΦ, hΦu,
    _root_.TerminalFieldCoulomb.cor_frozen_b T hT f₀ hf₀ f hf hfs Φ hΦ⟩

/-- End-to-end form of `TerminalFieldCoulomb.thm_cube` (Theorem 6.1 (thm:cube, the corresponding source passage)).
The Vlasov–Poisson solution `f` (normalization `1`, the shared frozen class
`IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f`) and the characteristic flow `Φ` on
`[0, T]` are produced by the sealed `exists_unique_classicalVP` (proved by rescaling from
`Glassey.glassey_thm_4_1_1_plasma_proof`, the internal proof that the sealed anchor
`glassey_thm_4_1_1_plasma` wraps; the anchor constant itself is not referenced) and
`exists_unique_characteristicFlow`; `f` is unique for `t ≥ 0` and `Φ` on `[0, T]`.
The final conjunct is the frozen conclusion of `thm_cube`, verbatim, for these `f`, `Φ`, `hΦ`. -/
theorem thm_cube (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      (∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g →
          ∀ t, 0 ≤ t → g t = f t) ∧
      ∃ Φ : Phase → ℝ → Phase, ∃ hΦ : IsCharacteristicFlow T f Φ,
      (∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s) ∧
        ∃ C_T' : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
          (∃ c, C_T' < c ∧ ∀ᶠ N : ℕ in atTop,
            c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
          (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
              Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
                  wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                    (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
              Tendsto (fun N => ∫⁻ ω,
                  wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
              ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
                (∫⁻ ω, wasserstein 2
                    (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                    ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) ∧
                (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                    (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
                  ENNReal.ofReal (C * Real.exp
                    (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100)))) := by
  obtain ⟨f, ⟨hf, hfs⟩, hfu⟩ := exists_unique_classicalVP f₀ hf₀
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_unique_characteristicFlow T hT f₀ hf₀ f hf hfs
  exact ⟨f, ⟨hf, hfs⟩, hfu, Φ, hΦ, hΦu,
    _root_.TerminalFieldCoulomb.thm_cube T hT f₀ hf₀ f hf hfs Φ hΦ⟩

end TerminalFieldCoulomb.EndToEnd
