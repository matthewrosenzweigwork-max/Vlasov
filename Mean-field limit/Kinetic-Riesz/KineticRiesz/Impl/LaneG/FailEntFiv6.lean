module

public import KineticRiesz.Impl.LaneG.FailEntI4KZeroA
public import KineticRiesz.Impl.LaneG.FailEntOnePairEntropyA
public import KineticRiesz.Impl.LaneD.TriI4KDisch

/-!
# th:failure (iv), Fiv6: I4-K for the whole range `s ∈ [0, d)` from I3-Dk and the 5g output (lane G)

`failure_I4K_of_I3Dk_dens` assembles the hypothesis `hI4K` of the F20 assembly (`th_failure_pairs_of_subchains`,
`th_failure_triples_of_subchains`) at `(failF δ s, failLaw δ s)`:

* `0 < s` (pairs and triples): the staged `TriEnt.failure_I4K_pos_of_I3Dk` (Fiv4; good labels by `klDiv_goodMarg_le_of_I3Dk`, bad labels by
  the log bound) from `hI3`;
* `s = 0` (pairs): `failure_I4K_zero_of_I3Dk_onePairA` (Fiv5a, v3) with `ONEPAIR_A` from `failure_onePairA_of_dens` (Fiv5h, v3) from `hD`.

CONDITIONAL on exactly two premises, both sub-chain outputs: `hI3` (the I3-Dk v2 conclusion of sub-chain (iii), C's Fiii5; text byte-equal
to D's `hI3` block after stripping indentation, F's FIV6_BRIDGE_PLAN check) and `hD` (`[DENS_A]` of FIV5_IFACES v3, the output of 5g,
byte-copied from v3 by `Workers/G/tools/mk_fiv6.py`; only used at `s = 0`). Distinct name; never a provider; counted as Fiv6 once
Fiii5 and 5g close. Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

/-- **Fiv6** (CONDITIONAL on `hI3` = I3-Dk v2 conclusion and `hD` = `[DENS_A]`): I4-K on the whole th:failure range. -/
theorem failure_I4K_of_I3Dk_dens {d : ℕ} {s : ℝ} (δ : FailData d)
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hδ : IsFailData d s δ)
    (hreg : d = 1 → IsFailData1Reg d s δ)
    (hdisp : d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖)
    (hI3 :
      ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∀ hk : k ≤ grpSize d * n,
          ENNReal.ofReal (1 - ε) •
              ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k =>
                      grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
                ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                  (failMix δ s j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
            prodLaw (failF δ s) k)
    (hD : s = 0 → 2 ≤ d →
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ᶠ j : ℕ in atTop, ∃ C : ℝ, ∃ a : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        onePairMargA δ j lam n k hk pat ≤ ENNReal.ofReal (C * (n : ℝ) ^ a) • (volume : Measure (Config d k))) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        klDiv (margLE k hk (failLaw δ s j lam n)) (prodLaw (failF δ s) k) ≤ ENNReal.ofReal ε := by
  rcases hs with ⟨hsp, hsd⟩ | ⟨hs0, hd⟩
  · exact KineticRiesz.Impl.LaneD.TriEnt.failure_I4K_pos_of_I3Dk δ hsp hsd hδ hreg hdisp hI3
  · subst hs0
    have hD' := hD rfl hd
    have hOP := failure_onePairA_of_dens d δ hd hδ hD'
    exact failure_I4K_zero_of_I3Dk_onePairA d δ hd hδ hI3 hOP

end KineticRiesz.Impl.LaneG.FailEnt
