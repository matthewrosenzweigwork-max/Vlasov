module

public import KineticRiesz.Frozen.LaneB.PropCriterion
public import KineticRiesz.LaneE.TwoTimeFlow
public import KineticRiesz.Impl.LaneB.Glaeser
public import KineticRiesz.Pro.MainCScoreWitness
public import KineticRiesz.Pro.MainCLaws

/-! The full line 233 assertion for each of the two normalizations.
The weighted solution and all four conclusions are those of the
criterion, applied to the actual corrected densities. -/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneC
open KineticRiesz.Pro.MainC KineticRiesz.Impl.LaneB.Vacuum
variable {d : ℕ}

theorem thm_main (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)) :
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
  by
  obtain ⟨f, Φ, hsol, huniq, hc⟩ :=
    KineticRiesz.prop_criterion hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT Q hQ1 hQ
  refine ⟨f, Φ, hsol, huniq, ?_⟩
  let U : ℝ≥0 := ⟨T,hT0.le⟩
  obtain ⟨a₀,Ca,ha₀⟩ := (isLengthAdmissible_iff.mp hf₀).2.2.2
  obtain ⟨Z,hZ,-⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique
    (T := U) hd hKreg hs0 hK hrange hw hsol
  obtain ⟨χ,hχ⟩ := radial_exists d
  obtain ⟨ψ,hψ⟩ := scoreCutoff_exists
  exact (hc (corrected_laws (T := U) hd hKreg hs0 hK hrange hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ)).1

end KineticRiesz.Impl.LaneC
