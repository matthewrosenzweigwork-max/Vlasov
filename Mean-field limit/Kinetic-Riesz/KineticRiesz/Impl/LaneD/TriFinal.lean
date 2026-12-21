module

public import KineticRiesz.Impl.LaneD.TriLinear
public import KineticRiesz.Impl.LaneD.FailRegTriple

/-!
# th:failure (i), nodes Fi8 and Fi8b(2): I1-tri v2 and the unconditional d = 1 joint lemma

Author: worker-D. Reviewer: worker-B. Routes PRD-48 (Fi6) and PRD-49 (Fi7), accepted.

* `tri_I1tri_v2` (Fi8): the statement is the premise `hI1` of the staged
  `KineticRiesz.Impl.LaneG.Failure.exists_isFailData_triple_of_I1tri` (I1-tri v2, LANES 27), verbatim,
  under `{s : ℝ}`. Witnesses: `V = triV r`, `Up = triUp s`, `Um = triUm s` (Fi6, `fi6_core`), and the
  nondegenerate datum `epsData ε` (Fi7, `fi7_nondeg`).
* `exists_isFailData_and_reg_one` (Fi8b(2)): the O-reg burden text
  `0 < s → s < 1 → ∃ δ : FailData 1, IsFailData 1 s δ ∧ IsFailData1Reg 1 s δ`
  (Workers/G/shared/IsFailData1Reg.lean.txt, c5eb1da4), from the staged conditional
  `FailRegTriple.exists_isFailData_reg_triple_of_I1tri` applied to `tri_I1tri_v2`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailTriple

open Set Filter Topology Metric KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

/-- Fi8: I1-tri v2 (the premise `hI1` of `exists_isFailData_triple_of_I1tri`, verbatim). -/
theorem tri_I1tri_v2 {s : ℝ} :
    0 < s → s < 1 →
      ∃ V ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)), ∃ Up Um : Config 1 3 → Fin 3 → Pos 1,
        ContinuousOn Up V ∧ ContinuousOn Um V ∧
        (∀ X ∈ V, IsMeanZero X → ∀ w, IsTripleOrbit s 1 1 X w → ∀ a,
          Tendsto (fun t => (w t a).2) atTop (𝓝 (Up X a)) ∧
          Tendsto (fun t => (w t a).2) atBot (𝓝 (Um X a))) ∧
        (∀ X ∈ V, (fun a => ((X a).1, -(X a).2)) ∈ V →
          Um (fun a => ((X a).1, -(X a).2)) = fun a => -Up X a) ∧
        ∀ W ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)), ∃ X₀ ∈ W, IsMeanZero X₀ ∧
          (∀ a, (X₀ a).2 = 0) ∧ ∀ a b, Up X₀ a ≠ -Up X₀ b := by
  intro hs hs1
  obtain ⟨r, c, H, hV, -, hUpc, hUmc, hlim, hrev⟩ := fi6_core hs hs1
  exact ⟨triV r, hV, triUp s, triUm s, hUpc, hUmc, hlim, fun X _ _ => hrev X,
    fi7_nondeg hs hs1 H⟩

/-- Fi8b(2): the d = 1 joint lemma (O-reg burden text), unconditional. -/
theorem exists_isFailData_and_reg_one (s : ℝ) :
    0 < s → s < 1 → ∃ δ : FailData 1, IsFailData 1 s δ ∧ IsFailData1Reg 1 s δ :=
  KineticRiesz.Impl.LaneD.FailRegTriple.exists_isFailData_reg_triple_of_I1tri tri_I1tri_v2

end KineticRiesz.Impl.LaneD.FailTriple
