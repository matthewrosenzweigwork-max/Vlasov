module

public import KineticRiesz.Impl.LaneVA.FlowCDV5bCore
public import KineticRiesz.Impl.LaneV.FlowSepChart

/-!
# [FLOW-CD] node V5b: the isolated chart variations solve their ODEs on the enlarged set (lane VA)

`V5bP` of FLOWCD_D_SPLIT v1 (083e1ae0), proved for every `d` (`v5b_holds`), type byte-identical to the split. It follows
from `chart_iso_var_core` (module `FlowCDV5bCore`, which also holds the real definition `chartG`) because the `fiv5SE`
clauses `0 < b`, `w ≠ 0`, `n_σ + e ≠ 0`, `chartK ∈ K'` and `(ρ j).2.2 ∈ K'` (`j ≠ 0`) are exactly its hypotheses, with
`K' ⊆ IsPairParamDomain 0`. UNCONDITIONAL; no `fiv5SEc` is needed. Author VA (Sonnet 5.5); reviewer R.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV.FlowCDSplit

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneV
open KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- **[V5b]** isolated first/second chart variations solve the isolated variational equations (with `src2Int`). -/
theorem v5b_holds (d : ℕ) :
  ∀ {lam : ℝ}, 0 < lam → ∀ {n k : ℕ} (l : Fin n) (σ : ℝ)
  (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {K' : Set (PairParam d)},
    (∀ κ ∈ K', IsPairParamDomain 0 κ) → ∀ R : ℝ, ∀ z ∈ fiv5SE (k := k) l σ ρ pr K' R, ∀ ν : Fiv5In d k, ∀ t : ℝ,
      IntNoColl (chartG lam l σ ρ pr z t) ∧
      HasDerivAt (fun s => fderiv ℝ (fun z' => chartG lam l σ ρ pr z' s) z ν)
        (fderiv ℝ (intField 0 lam) (chartG lam l σ ρ pr z t) (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν)) t ∧
      HasDerivAt (fun s => fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' s) z' ν) z ν)
        (fderiv ℝ (intField 0 lam) (chartG lam l σ ρ pr z t)
            (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν) +
          src2Int lam (chartG lam l σ ρ pr z t) (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν)) t := by
  intro lam hlam n k l σ ρ pr K' hKdom R z hz ν t
  obtain ⟨-, -, hKρ, hb, hw, hne, hK0⟩ := hz
  exact chart_iso_var_core hlam l σ ρ pr hb hw hne (hKdom _ hK0) (fun j hj => hKdom _ (hKρ j hj)) ν t

end KineticRiesz.Impl.LaneV.FlowCDSplit
