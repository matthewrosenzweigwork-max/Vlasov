module

public import KineticRiesz.LaneG.FailureTripleData
public import KineticRiesz.LaneG.PerturbTriple

/-!
# th:failure: dispersal of the triple data (`IsFailData1Disp`, `d = 1`) — DRAFT, pending ruling

Gap found while writing Fv1 (triples). Source l.6382-6385: "At either endpoint, distances within
groups are comparable to `h` by eq:tails, its analogue for triples, eq:motion and the lower bound on
limiting velocity gaps." For triples the "analogue" is the dispersal `c (1 + |τ|)` of the isolated
unit-coupling orbits near the displaced reference (sec:triple#asymptotics l.6062-6110; H's staged
`triple_asymptotics`). `IsFailData` (FailureDataAdm, unchanged) only places
`meanZeroLift '' tsupport χ` inside `tripleNbhd`, the `Classical.choose` of the frozen `lem_perturb`
neighbourhood, whose spec exposes orbit existence and eq:motion but no dispersal. So Fv1 for triples
is not derivable from `IsFailData` alone.

`IsFailData1Disp s δ` is a separate internal helper predicate on the numbers in `δ` (LANES 37
pattern): never a th:failure binder, no condition on any law; `d = 1` consumers only.
`exists_nhds_isFailData1Disp` (proved, from `triple_asymptotics`) shows the burden is dischargeable:
any bundle whose central phases lie in one fixed neighbourhood of the reference satisfies it, so the
provider's concrete bundle (F5 / D's Fi8b construction, support shrunk into that neighbourhood as
well) can carry it.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set Filter Topology KineticRiesz.LaneG

/-- Dispersal of the triple data (`d = 1` consumers only): the isolated unit-coupling orbit through
every central phase in the support of `χ` has all internal distances `≥ c (1 + |τ|)`. -/
@[expose] def IsFailData1Disp (s : ℝ) (δ : FailData 1) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config 1 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖

/-- Non-vacuity of the burden: one neighbourhood of the reference triple (depending only on `s`)
such that every bundle with central phases inside it is dispersing (H's `triple_asymptotics`). -/
theorem exists_nhds_isFailData1Disp {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ U ∈ 𝓝 (tripleRef (0 : Fin 1)), ∀ δ : FailData 1,
      meanZeroLift '' tsupport δ.χ ⊆ U → IsFailData1Disp s δ := by
  obtain ⟨U, hU, c, Cv, hc, hCv, hcol, hb⟩ := KineticRiesz.Impl.LaneG.Perturb.triple_asymptotics s ⟨hs, hs1⟩
  refine ⟨U, hU, fun δ hδ => ⟨c, hc, fun Y hY u hu hu0 τ a b hab => ?_⟩⟩
  exact (hb (meanZeroLift Y) (hδ ⟨Y, hY, rfl⟩) (isMeanZero_meanZeroLift Y) u hu hu0 τ).1 a b hab

end KineticRiesz.Impl.LaneG.Failure
