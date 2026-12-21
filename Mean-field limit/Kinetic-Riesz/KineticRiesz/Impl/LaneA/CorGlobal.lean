module
public import KineticRiesz.Impl.LaneA.GlobalAll
public import KineticRiesz.Frozen.LaneC.ThmMain
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneA

theorem cor_global {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (c : ℝ) (hc : c ≠ 0)
    (hs : EqRange d s)
    (hcase : (d = 3 ∨ d = 4) ∨ (2 ≤ d ∧ s = 0) ∨
      (5 ≤ d ∧ 0 < s ∧ s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) ∧ (c < 0 → s < 2)))
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀) :
    let K : Pos d → Pos d := fun x => c • rieszForce s x
    vlasovTStar K w f₀ = ⊤ ∧
    ∀ (T : ℝ), 0 < T →
      ∀ (Q : (N : ℕ) → Measure (Config d N)), (∀ N, IsProbabilityMeasure (Q N)) →
      ContiguousTo Q (prodLaw f₀) →
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε) :=
  KineticRiesz.Impl.LaneA.WeakEnvelope.global_consequences_of_main
    (@KineticRiesz.thm_main) s hs0 c hc hs hcase w f₀ hw hlen

end KineticRiesz.Impl.LaneA
