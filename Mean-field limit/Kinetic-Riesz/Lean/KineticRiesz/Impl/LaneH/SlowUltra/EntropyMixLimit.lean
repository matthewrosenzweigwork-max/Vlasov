module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyFinite

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Topology Set InformationTheory Filter
open scoped ENNReal

theorem ennreal_limsup_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    limsup u atTop + liminf v atTop ≤ limsup (fun n => u n + v n) atTop := by
  rw [limsup_eq_iInf_iSup_of_nat',liminf_eq_iSup_iInf_of_nat',limsup_eq_iInf_iSup_of_nat']
  refine le_iInf fun M => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun N => ?_
  calc
    _ ≤ (⨆ j : ℕ, u (j + (M + N))) + (⨅ j : ℕ, v (j + N)) :=
      add_le_add (iInf_le (fun T : ℕ => ⨆ j : ℕ, u (j + T)) (M + N)) le_rfl
    _ = ⨆ j : ℕ, u (j + (M + N)) + (⨅ k : ℕ, v (k + N)) := ENNReal.iSup_add _
    _ ≤ _ := by
      refine iSup_le fun j => le_iSup_of_le (i := j + N) ?_
      have ha : j + (M + N) = j + N + M := by omega
      have hb : j + (M + N) = j + M + N := by omega
      conv_lhs => rw [ha]
      exact add_le_add le_rfl (by
        rw [← ha, hb]
        exact iInf_le (fun k : ℕ => v (k + N)) (j + M))

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [StandardBorelSpace α] [Nonempty α]

/-- Finite-entropy comparison, with the mutual-information debit explained by
the exact chain rule and its lower semicontinuity. This is the limsup
subtraction in eq:mixlim, valid even when some prelimit entropies are infinite. -/
theorem mixture_marginal_entropy_limsup (J : Measure (α × β)) (Jn : ℕ → Measure (α × β))
    (S : Measure β) [IsProbabilityMeasure J] [∀ n, IsProbabilityMeasure (Jn n)]
    [IsProbabilityMeasure S]
    (hfin : klDiv J (J.fst.prod J.snd) ≠ ⊤)
    (hTop : limsup (fun n => klDiv (Jn n) ((Jn n).fst.prod S)) atTop ≤ klDiv J (J.fst.prod S))
    (hBottom : klDiv J (J.fst.prod J.snd) ≤
      liminf (fun n => klDiv (Jn n) ((Jn n).fst.prod (Jn n).snd)) atTop) :
    limsup (fun n => klDiv (Jn n).snd S) atTop ≤ klDiv J.snd S := by
  have h := ennreal_limsup_add_liminf_le
    (fun n => klDiv (Jn n).snd S) (fun n => klDiv (Jn n) ((Jn n).fst.prod (Jn n).snd))
  simp_rw [← klDiv_mixture_split _ S] at h
  have h' := (add_le_add le_rfl hBottom).trans (h.trans hTop)
  rw [klDiv_mixture_split J S] at h'
  exact (ENNReal.add_le_add_iff_right hfin).1 h'

end KineticRiesz.Impl.LaneH.SlowUltra
