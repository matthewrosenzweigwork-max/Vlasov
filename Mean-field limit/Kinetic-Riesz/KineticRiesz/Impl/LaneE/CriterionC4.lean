module

public import KineticRiesz.Impl.LaneE.CriterionTV
public import KineticRiesz.Impl.LaneE.CriterionSymm
public import KineticRiesz.LaneE.ProdLaw
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible

/-!
# prop:criterion, conjunct C4 (eq:TV) from C3

`f_t dz` is a probability measure on `[0,T]`; C4 in the exact frozen shape follows from C3
(measurability of the particle map and contiguity along every time sequence) by
`etvDist_margLE_eventually_le` and `lawAt_isSymmetric`. Consumer: `prop_criterion` conjunct C4.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

section C4

variable {d : ℕ}

/-- `f_t dz` is a probability measure on `[0,T]` (pushforward of `f₀ dz` by `Φ_t`). -/
theorem densMeas_isProbabilityMeasure_of_sol {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IsProbabilityMeasure (densMeas (f t)) := by
  have h0 : IsProbabilityMeasure (densMeas f₀) :=
    KineticRiesz.LaneE.densMeas_isProbabilityMeasure hf₀.1
  have : densMeas (f t) = (densMeas f₀).map (Φ t) := by
    unfold densMeas; rw [hsol.pushforward t ht]
  rw [this]; infer_instance

/-- C4 of `prop_criterion` (eq:TV) from C3 (contiguity along every time sequence and measurability
of the particle map), for any permutation-equivariant particle field. -/
theorem tv_clause_of_contiguity (F : (N : ℕ) → Config d N → Config d N)
    (hF : ∀ N, ∀ Z (σ : Equiv.Perm (Fin N)), F N (Z ∘ σ) = F N Z ∘ σ) {T : ℝ} (hT : 0 ≤ T)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (f : ℝ → Phase d → ℝ) (hf : ∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (densMeas (f t)))
    (hmeas : ∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
      AEMeasurable (fun Z => particlePath (F N) T Z t) (Q N))
    (hcont : ∀ tN : ℕ → Icc (0 : ℝ) T,
      ContiguousTo (fun N => lawAt (F N) T (Q N) (tN N)) (fun N => prodLaw (f (tN N)) N)) :
    (∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
      Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
        etvDist (margLE (k N) hk (lawAt (F N) T (Q N) t)) (prodLaw (f t) (k N)) ≤ ε := by
  intro hsym k hk1 hko ε hε
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  have hμp : ∀ N (t : Icc (0 : ℝ) T), IsProbabilityMeasure (lawAt (F N) T (Q N) t) := by
    intro N t; have := hQ1 N; unfold lawAt; infer_instance
  have hμs : ∀ N (t : Icc (0 : ℝ) T), IsSymmetric (lawAt (F N) T (Q N) t) := fun N t =>
    lawAt_isSymmetric (hF N) T (hsym N) t (hmeas N t)
  exact etvDist_margLE_eventually_le (fun N t => lawAt (F N) T (Q N) t) hμp hμs
    (fun t => densMeas (f t)) (fun t => hf t t.2) hcont k hk1 hko ε hε

end C4

end KineticRiesz.Impl.LaneE.Criterion
