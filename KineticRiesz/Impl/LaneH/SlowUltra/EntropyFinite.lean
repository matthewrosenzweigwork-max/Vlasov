module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyBlocks
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal

universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

theorem klDiv_map_measEquiv (e : α ≃ᵐ β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv (P.map e) (Q.map e) = klDiv P Q := by
  have h₁ := klDiv_map_le P Q e.measurable
  have h₂ := klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable] at h₂
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [he,Measure.map_id,Measure.map_id] at h₂
  exact le_antisymm h₁ h₂

/-- All actual block marginals add, even though the blocks are not independent
under the original law. Independence is used only in the reference. -/
theorem finite_marginal_entropy_le [StandardBorelSpace α] [Nonempty α]
    (Q : Measure α) [IsProbabilityMeasure Q] :
    ∀ (n : ℕ) (P : Measure (Fin n → α)) [IsProbabilityMeasure P],
      ∑ i : Fin n, klDiv (P.map (Function.eval i)) Q ≤ klDiv P (Measure.pi fun _ : Fin n => Q)
  | 0, P, _ => by simp
  | n+1, P, _ => by
    let R := Measure.pi (fun _ : Fin n => Q)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0
    let M : Measure (α × (Fin n → α)) := P.map e
    let M' := M.map Prod.swap
    have hM : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (P.map e))
    have hM' : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure (M.map Prod.swap))
    have hRef : (Measure.pi fun _ : Fin (n+1) => Q).map e = Q.prod R :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Q) 0).map_eq
    have hh := klDiv_marginals_add_le M' R Q
    have hh' : klDiv M.snd R + klDiv M.fst Q ≤ klDiv M (Q.prod R) := by
      simpa only [M',Measure.fst_map_swap,Measure.snd_map_swap,← Measure.prod_swap (μ := Q) (ν := R),
        klDiv_map_swap] using hh
    have hF : M.fst = P.map (Function.eval 0) := by
      unfold M Measure.fst
      rw [Measure.map_map measurable_fst e.measurable]
      rfl
    have hS (i : Fin n) : M.snd.map (Function.eval i) = P.map (Function.eval i.succ) := by
      unfold M Measure.snd
      rw [Measure.map_map measurable_snd e.measurable,
        Measure.map_map (measurable_pi_apply i) (measurable_snd.comp e.measurable)]
      rfl
    have hi := finite_marginal_entropy_le Q n M.snd
    change (∑ i : Fin n, klDiv (M.snd.map (Function.eval i)) Q) ≤ klDiv M.snd R at hi
    simp_rw [hS] at hi
    rw [hF,add_comm] at hh'
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ _ := add_le_add le_rfl hi
      _ ≤ klDiv M (Q.prod R) := hh'
      _ = _ := by rw [← hRef]; exact klDiv_map_measEquiv e P _

/-- For (n) actual identically distributed blocks, the whole law pays (n)
times the entropy of one block. This does not require independent blocks. -/
theorem fixed_block_entropy_le [StandardBorelSpace α] [Nonempty α]
    {n : ℕ} (P : Measure (Fin n → α)) (Q W : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hm : ∀ i : Fin n, P.map (Function.eval i) = W) :
    (n : ℝ≥0∞) * klDiv W Q ≤ klDiv P (Measure.pi fun _ : Fin n => Q) := by
  have h := finite_marginal_entropy_le Q n P
  simp only [hm, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

end KineticRiesz.Impl.LaneH.SlowUltra
