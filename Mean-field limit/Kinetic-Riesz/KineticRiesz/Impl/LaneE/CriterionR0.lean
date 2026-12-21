module

public import KineticRiesz.Impl.LaneA.WeightedCharSolEqOn
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Frozen.Shared.vlasovTStar

/-!
# prop:criterion, R0: the Vlasov solution on `[0,T]` and its uniqueness

The first two conjuncts of `prop_criterion` (the thm:main template, R-6b): for `T < T_*`
there is a member of the `T_*` class on `[0,T]` (definition of `T_*` as a supremum, l.228-232,
plus restriction to the shorter horizon) and it is unique on `[0,T]` (lane A's
`weightedCharSol_eqOn`, appB#contraction-class).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ}

/-- Restriction of the `T_*` class to a shorter horizon. -/
theorem isWeightedCharSol_mono {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T T' : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hTT : T ≤ T')
    (h : IsWeightedCharSol K w f₀ T' f Φ) : IsWeightedCharSol K w f₀ T f Φ := by
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 T' := Icc_subset_Icc_right hTT
  obtain ⟨C, hC⟩ := h.weighted
  exact
    { force_integrable := fun t ht => h.force_integrable t (hsub ht)
      flow_zero := h.flow_zero
      flow_continuous := fun t ht => h.flow_continuous t (hsub ht)
      flow_ode := fun z t ht => (h.flow_ode z t (hsub ht)).mono hsub
      nonneg := fun t ht => h.nonneg t (hsub ht)
      pushforward := fun t ht => h.pushforward t (hsub ht)
      regular := fun t ht => h.regular t (hsub ht)
      weighted := ⟨C, fun t ht => hC t (hsub ht)⟩ }

/-- `T < T_*` gives a member of the class on `[0,T]` (definition of `T_*`, l.228-232). -/
theorem exists_isWeightedCharSol_of_lt {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) :
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, IsWeightedCharSol K w f₀ T f Φ := by
  unfold vlasovTStar at hT
  obtain ⟨T', hT'⟩ := lt_iSup_iff.1 hT
  obtain ⟨⟨f, Φ, hsol⟩, hlt⟩ := lt_iSup_iff.1 hT'
  have hle : T ≤ (T' : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hlt
    exact hlt.1.le
  exact ⟨f, Φ, isWeightedCharSol_mono hle hsol⟩

/-- R0 of `prop_criterion`: existence on `[0,T]` and uniqueness on `[0,T]`, in the exact form of
the first two conjuncts of the frozen statement. -/
theorem criterion_R0 (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (T : ℝ)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) :
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) := by
  have _ := hs0
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hrange; linarith
  obtain ⟨f, Φ, hsol⟩ := exists_isWeightedCharSol_of_lt hT
  exact ⟨f, Φ, hsol, fun f' Φ' h' =>
    KineticRiesz.LaneA.weightedCharSol_eqOn hd hKreg hK hsd hw h' hsol⟩

end KineticRiesz.Impl.LaneE.Criterion
