module

public import KineticRiesz.Impl.LaneD.TriI4K
public import KineticRiesz.Impl.LaneG.FailEntI4KPos

/-!
# th:failure (iv): I4-K for `s > 0` over the whole range (pairs and triples), CONDITIONAL

Source l.6474-6497. Pairs (`2 ≤ d`): lane F's staged `failure_I4K_pair_of_I3Dk_Fiii4pos` (FailEntI4KPos);
triples (`d = 1`): `failure_I4K_triple_of_I3Dk_Fiii4pos` (TriI4K). `hreg`, `hdisp`, `hpos` are byte-identical
to the premises of the staged `klDiv_failMix_le_of_Fiii4pos_v2` (Fiii4-pos v2, 03b13d34, and its two `d = 1`
guards); `hI3` is byte-identical to the premise of the staged `klDiv_goodMarg_le_of_I3Dk` (generator
tools/gen_TriI4KPos.py). CONDITIONAL on I3-Dk and Fiii4-pos v2: distinct name; never a provider; not counted.
The conclusion is the FAILURE_SPLIT I4-K body at `fc := failF δ s`, `P := failLaw δ s`, `m := grpSize d`.

Author D (LANES 57; reviewer B). Consumer: Fiv6 (I4-K assembly).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.TriEnt

open MeasureTheory Set Filter Topology Real InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal Nat

variable {d : ℕ}

/-- **I4-K (`s > 0`, pairs and triples).** CONDITIONAL on I3-Dk (`hI3`) and Fiii4-pos v2 (`hpos`), both
verbatim; `hreg`, `hdisp` are the Fiii4-pos v2 `d = 1` guards verbatim. Never a provider; not counted. -/
theorem failure_I4K_pos_of_I3Dk_Fiii4pos (δ : FailData d) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (hδ : IsFailData d s δ)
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
    (hpos :
  (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → IsFailData d s δ →
  (d = 1 → IsFailData1Reg d s δ) →
  (d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) →
  ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ Z ∂(failLaw δ s j lam n), ∀ i, b ≤ failF δ s (Z i)) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        klDiv (margLE k hk (failLaw δ s j lam n)) (prodLaw (failF δ s) k) ≤ ENNReal.ofReal ε := by
  by_cases hd : 2 ≤ d
  · exact failure_I4K_pair_of_I3Dk_Fiii4pos δ hd hs hsd hδ hI3 hpos
  · exact failure_I4K_triple_of_I3Dk_Fiii4pos δ hd hs hsd hδ hreg hdisp hI3 hpos

end KineticRiesz.Impl.LaneD.TriEnt
