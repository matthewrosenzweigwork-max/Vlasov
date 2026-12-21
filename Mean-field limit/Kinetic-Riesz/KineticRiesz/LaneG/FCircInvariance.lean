module

public import KineticRiesz.LaneG.Sec5Symmetry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Invariance of `f° = law(C, P + U₋)` for pairs (PRD-1 condition 1; l.6144-6148, th:failure l.492-493)

Pairs, `d ≥ 2`, l.5823-5843 and l.6141-6148:
* `C` and `P` have independent radial densities `r_C(‖x‖)` and `r_P(‖v‖)`.
* `U₋ = ±p n₋`, with equal signs, `p` of density `π` independent of `n₋`, and `n₋` of cap density `g` with respect to
  surface measure.
* In polar coordinates `p n₋` has the Lebesgue density `π(‖u‖) g(u/‖u‖) ‖u‖^{1-d}`. Its symmetrization over the sign
  is `pairVelDens`.
* `f°(x,v) = r_C(‖x‖) ∫ r_P(‖v - u‖) h(u) du` with `h = pairVelDens π g` (`fcircDens`).

Invariance under every `R` in the cap-data group `Gr` uses only the field `g ∘ R = g` of `IsSec5CapData`. At the
source instance, `Gr` is the set of isometries fixing `e_d` (the claim of th:failure).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG

open MeasureTheory

/-- Lebesgue density of `U₋ = ±p n₋`, symmetrized over the sign:
`h(u) = (π(‖u‖) g(u/‖u‖) + π(‖u‖) g(-u/‖u‖)) ‖u‖^{1-d} / 2`. -/
@[expose] def pairVelDens {d : ℕ} (π : ℝ → ℝ) (g : Pos d → ℝ) (u : Pos d) : ℝ :=
  (π ‖u‖ * g (‖u‖⁻¹ • u) + π ‖u‖ * g (‖u‖⁻¹ • -u)) * ‖u‖ ^ (1 - (d : ℝ)) / 2

/-- Density of `f° = law(C, P + U₋)` (eq:fixed): `r_C(‖x‖) ∫ r_P(‖v - u‖) h(u) du`. -/
@[expose] def fcircDens {d : ℕ} (rC rP : ℝ → ℝ) (h : Pos d → ℝ) (z : Phase d) : ℝ :=
  rC ‖z.1‖ * ∫ u, rP ‖z.2 - u‖ * h u

theorem pairVelDens_comp {d : ℕ} {π : ℝ → ℝ} {g : Pos d → ℝ} {R : Pos d ≃ₗᵢ[ℝ] Pos d}
    (hg : ∀ x, g (R x) = g x) (u : Pos d) : pairVelDens π g (R u) = pairVelDens π g u := by
  unfold pairVelDens
  rw [LinearIsometryEquiv.norm_map, ← map_neg, ← map_smul, ← map_smul, hg, hg]

/-- Generic invariance: radial `C`, `P` laws and an `R`-invariant velocity density give an invariant
`f°` under the diagonal action `(x,v) ↦ (Rx, Rv)`. -/
theorem fcircDens_comp {d : ℕ} (rC rP : ℝ → ℝ) {h : Pos d → ℝ} {R : Pos d ≃ₗᵢ[ℝ] Pos d}
    (hh : ∀ u, h (R u) = h u) (z : Phase d) :
    fcircDens rC rP h (phaseMapS R z) = fcircDens rC rP h z := by
  unfold fcircDens phaseMapS
  simp only [LinearIsometryEquiv.norm_map]
  congr 1
  rw [← (R.measurePreserving).integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← map_sub, LinearIsometryEquiv.norm_map, hh]

/-- f° invariance (PRD-1 condition 1): for cap data `(S, g, ε, U, Gr)` the pair `f°` is invariant
under every `R ∈ Gr`, for any radial center and boost profiles and any `p`-density. -/
theorem fcirc_invariant {d : ℕ} {S : Pos d ≃ₗᵢ[ℝ] Pos d} {g : Pos d → ℝ} {ε : ℝ} {U : Set (Pos d)}
    {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)} (hcap : IsSec5CapData S g ε U Gr) (rC rP π : ℝ → ℝ) :
    ∀ R ∈ Gr, ∀ z : Phase d,
      fcircDens rC rP (pairVelDens π g) (phaseMapS R z) = fcircDens rC rP (pairVelDens π g) z :=
  fun R hR z => fcircDens_comp rC rP (pairVelDens_comp (hcap.2.2.2.2.2.2.2.1 R hR)) z

/-- Source instance (th:failure, "invariance of `f_0` under simultaneous orthogonal transformations
of position and velocity fixing `e_d`"): with the source cap data of `exists_srcCapData`, `f°` is
invariant under every linear isometry fixing `e_d`. -/
theorem fcirc_invariant_src {d : ℕ} (hd : 2 ≤ d) {g : Pos d → ℝ} {ε : ℝ}
    (hcap : IsSec5CapData (srcS d) g ε
      (Metric.ball (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) ε)
      {R | R (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
        EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1})
    (rC rP π : ℝ → ℝ) (R : Pos d ≃ₗᵢ[ℝ] Pos d)
    (hR : R (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
      EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) (z : Phase d) :
    fcircDens rC rP (pairVelDens π g) (phaseMapS R z) = fcircDens rC rP (pairVelDens π g) z :=
  fcirc_invariant hcap rC rP π R hR z

end KineticRiesz.LaneG
