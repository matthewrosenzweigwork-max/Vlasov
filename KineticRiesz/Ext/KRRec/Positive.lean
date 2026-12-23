module
public import KineticRiesz.Ext.KRRec.Motion
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


lemma pair_near {q : Param d} (hq : q ∈ core D j) (i : Fin 2) (o : Bool) :
    ∃ u ∈ pairUGood D,
      ‖(if o then srcS d (velocity q i o) else velocity q i o) - u‖ ≤ radIn (j-1) D.ρP := by
  obtain ⟨⟨_,hb⟩,⟨hp,hp',hm,hm',hn,hn',_⟩,_⟩ := hq
  have t : 0 < 1 / ((j:ℝ)+2) := by positivity
  cases o
  · have hg : q.2.1.1 • q.2.1.2.1 ∈ pairUGood D :=
      ⟨_,_,hp,t.trans_le hp',hm,t.trans_le hm',Or.inl rfl⟩
    by_cases h : i = 0
    · refine ⟨_,hg,?_⟩
      simpa [velocity,h] using hb
    · refine ⟨_,neg_mem_pairUGood hg,?_⟩
      simpa [velocity,h] using hb
  · have hg : q.2.1.1 • srcS d q.2.1.2.2.1 ∈ pairUGood D :=
      ⟨_,_,hp,t.trans_le hp',hn,t.trans_le hn',Or.inl rfl⟩
    by_cases h : i = 0
    · refine ⟨_,hg,?_⟩
      simpa [velocity,h] using hb
    · refine ⟨_,neg_mem_pairUGood hg,?_⟩
      simpa [velocity,h] using hb

lemma uniform_lower (hd : 2 ≤ d) (hD : IsFailData d s D) (j : ℕ) :
    ∃ ε β : ℝ, 0 < ε ∧ 0 < β ∧
      ∀ q ∈ core D j, ∀ i o (z : Phase d), ‖z.1 - q.1.1‖ ≤ ε →
      ‖z.2 - velocity q i o‖ ≤ ε →
      β ≤ failF D s (if o then phaseMapS (srcS d) z else z) := by
  have hC : 0 < D.ρC := hD.1
  have hP : 0 < D.ρP := hD.2.1
  let k := j-1
  have hr : 0 ≤ radOut k D.ρP := by
    unfold radOut
    have : 1 / (2 * ((k:ℝ)+2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact mul_nonneg (by linarith) hP.le
  obtain ⟨β,hβ,h⟩ := exists_failF_lower_pair hd hD (radOut_lt (j:=k) hC) hr (radOut_lt hP)
  let ε := min (D.ρC / (2 * ((k:ℝ)+2))) (D.ρP / (2 * ((k:ℝ)+2)))
  refine ⟨ε,β,by unfold ε; positivity,hβ,?_⟩
  intro q hq i o z hp hv
  obtain ⟨u,hu,hv'⟩ := pair_near hq i o
  have h1 : ‖z.1‖ ≤ radOut k D.ρC := by
    rw [radOut_eq,add_comm]
    exact (norm_le_norm_sub_add _ q.1.1).trans (add_le_add (hp.trans (min_le_left _ _)) hq.1.1)
  have h2 : ‖(if o then srcS d z.2 else z.2) - u‖ ≤ radOut k D.ρP := by
    rw [radOut_eq,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (if o then srcS d (velocity q i o)
      else velocity q i o) _).trans (add_le_add ?_ hv')
    have hv0 := hv.trans (min_le_right _ _)
    split
    · rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact hv0
    · exact hv0
  cases o
  · exact h _ _ _ h1 (subset_closure hu) h2
  · exact h (srcS d z.1) (srcS d z.2) u (by rw [LinearIsometryEquiv.norm_map]; exact h1)
      (subset_closure hu) h2

end KineticRiesz.Pro.Round.Recovery
