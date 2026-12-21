module
public import KineticRiesz.Pro.MainCL2
public import KineticRiesz.Pro.MainCLimsup
public import KineticRiesz.Frozen.LaneB.PropCriterion

/-! Line 233 for the strict square-integrability range. The general anchor remains separate. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
variable {d : ℕ}

/-- Both normalizations and all the conclusions of thm:main when the
uncorrected force has singularity of order strictly less than d/2. -/
theorem thm_main_subcritical (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)) (hpd : (1 + s) * 2 < d) :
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
  let U : ℝ≥0 := ⟨T, hT0.le⟩
  obtain ⟨L, hL, hb⟩ := pair_square (T := U) hd hKreg hs0 hK hrange hw hf₀ hT hsol hpd
  obtain ⟨A, B, hA, hB, hm⟩ := fluct_limsup (T := U) hd hKreg hs0 hK hrange hw hf₀ hT0 hsol hL hb
  refine (hc ⟨A, B, hA, hB, fun m hm' =>
    ⟨fun N t => @prodDensity d N (f t), ?_, ?_, ?_, hm m hm'⟩⟩).1
  · exact fun N t ht Z => Finset.prod_nonneg fun i _ => hsol.nonneg t ht (Z i)
  · exact (product_regular (T := U) hd hKreg hs0 hK hrange hw hf₀ hsol).1
  · intro N t ht Z
    have hP : 0 ≤ prodDensity (f t) Z :=
      Finset.prod_nonneg fun i _ => hsol.nonneg t ht (Z i)
    exact ⟨mul_le_of_le_one_left hP (Real.exp_le_one_iff.mpr (by simp)),
      le_mul_of_one_le_left hP (Real.one_le_exp_iff.mpr (by positivity))⟩

#print axioms thm_main_subcritical
end KineticRiesz.Pro.MainC
