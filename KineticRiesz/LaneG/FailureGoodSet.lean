module

public import KineticRiesz.LaneG.FailureProb
public import KineticRiesz.Impl.LaneD.PairCompact

/-!
# th:failure, sub-chain (v), node Fv5e step E2: the parameter tuple lies a.s. in the I1-K good set

PRD-56 (accepted), B's condition C6. The premise is the body of D's staged `pairCentral_compact`
(I1-K) for the given `K`; the conclusion is the good-set premise of Fv1 pairs (statement (A)) for
a.e. parameter tuple under `Measure.pi (cpLaw ⊗ pairParamLaw)`, all groups at once
(coordinate pull-back by `snd` and `eval i`, then `ae_all_iff` over `Fin n`). UNCONDITIONAL.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

/-- **Fv5e step E2** (statement (C), accepted by B, EXCESS 0; condition C6): a.e. parameter tuple
lies in the I1-K good set for every group. Text byte-copied from shared/Fv1Pairs_Fv5e_stmt.lean.txt
(9e4609cb) by tools/mk_E2.py, except the unused binder `(hd : 2 ≤ d),` written `2 ≤ d →` (B, N-C1). -/
theorem fv5e_ae_goodSet :
  ∀ (d : ℕ) (s : ℝ) (δ : FailData d), 2 ≤ d → ((0 < s ∧ s < d) ∨ s = 0) → IsFailData d s δ →
  ∀ K : Set (PairParam d),
    (∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k ∈ K, k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q) →
  ∀ (j : ℕ) (lam : ℝ), 0 < lam → ∀ n : ℕ, 1 ≤ n →
    ∀ᵐ ω ∂(Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g))),
      ∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧
        w 0 = pairCentral s lam (grpSize d * n) (ω i).2 := by
  intro d s δ hd _ hδ K hK j lam hlam n hn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := id hδ
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have := isProbabilityMeasure_cpLaw hδ j
  have hN : 1 ≤ grpSize d * n := by
    have : 1 ≤ grpSize d := by simp [grpSize, hd]
    nlinarith
  have h1 := hK lam hlam (grpSize d * n) hN
  have h2 : ∀ᵐ x ∂((cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)),
      ∃ k ∈ K, ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧
        w 0 = pairCentral s lam (grpSize d * n) x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1] with x hx
    obtain ⟨k, hk, -, -, -, -, hw⟩ := hx
    exact ⟨k, hk, hw⟩
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g))
    (i := i)).eventually h2

end KineticRiesz.Impl.LaneG.Failure
