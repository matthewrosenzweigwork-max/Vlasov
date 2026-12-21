module

public import KineticRiesz.Impl.LaneG.FailEntOnePairEntropy
public import KineticRiesz.Impl.LaneG.FailFiv5DefsA

/-!
# th:failure (iv), Fiv5h, member-pattern form (FIV5_IFACES v3, LANES 69; lane G)

[5h] of `Workers/F/shared/FIV5_IFACES.lean.txt` (v3): the polynomial subdensity bound `[DENS_A]` of the one-pair marginal
`onePairMargA δ j lam n k hk pat` for EVERY member pattern `pat : Fin k → Fin (grpSize d)` gives, with the positivity
`b ≤ failF` on the endpoint configurations (`fiii4_pos` transferred from `failLaw = symmLaw failMix` to `failMix`) and the generic step
`klDiv_map_le_log_of_density` (staged, R269; valid for every index map), the entropy bound `[ONEPAIR_A]`.

* `failure_onePairA_of_dens` — statement byte-copied from the [5h] block of FIV5_IFACES v3 by `Workers/G/tools/mk_onepairA.py`
  (`2 ≤ d → IsFailData d 0 δ → DENS_A → ONEPAIR_A`); CONDITIONAL only on the DENS_A premise (the output of sub-chain 5g), never a
  provider, not counted until 5g closes.

Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- **5h** (FIV5_IFACES v3 [5h], statement byte-copied). -/
theorem failure_onePairA_of_dens (d : ℕ) (δ : FailData d) :
  2 ≤ d → IsFailData d 0 δ →
  (∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ᶠ j : ℕ in atTop, ∃ C : ℝ, ∃ a : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        onePairMargA δ j lam n k hk pat ≤ ENNReal.ofReal (C * (n : ℝ) ^ a) • (volume : Measure (Config d k))) →
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        klDiv (onePairMargA δ j lam n k hk pat) (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal (ε * n) := by
  intro hd hδ hdens lam hlam k hk2 ε hε
  have hsr : (0 < (0 : ℝ) ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd⟩
  obtain ⟨hf, hfc, -⟩ := failF_pair_isProbDensity hd hδ
  filter_upwards [hdens lam hlam k hk2] with j hj
  obtain ⟨C, a, hC, hn⟩ := hj
  obtain ⟨b, hb, hbev⟩ := KineticRiesz.Impl.LaneC.FailIII.fiii4_pos d 0 δ hsr hδ
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) j lam hlam
  filter_upwards [hn, hbev, eventually_isProbabilityMeasure_failMix hsr hδ j lam,
    eventually_log_poly_le hC hb hε a k] with n hdn hbn hP hlog hk pat
  have hbd : ∀ᵐ Z ∂(failMix δ 0 j lam n), ∀ i, b ≤ failF δ 0 (Z i) := by
    rw [failLaw_eq_symmLaw_failMix] at hbn
    rw [ae_iff] at hbn ⊢
    set V := toMeasurable (symmLaw (failMix δ 0 j lam n)) {Z | ¬ ∀ i, b ≤ failF δ 0 (Z i)}
    have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
    have hV0 : failMix δ 0 j lam n V = 0 :=
      measure_eq_zero_of_symmLaw hVm (by rw [measure_toMeasurable]; exact hbn)
    exact measure_mono_null (subset_toMeasurable _ _) hV0
  have hmain := klDiv_map_le_log_of_density δ hf hfc j (lam := lam) (n := n) (k := k)
    (fun i => onePairIdxA (two_le_grpSize d) hk pat i) (K := C * (n : ℝ) ^ a) (b := b)
    (by positivity) hb (hdn hk pat) hbd
  exact hmain.trans (ENNReal.ofReal_le_ofReal hlog)

end KineticRiesz.Impl.LaneG.FailEnt
