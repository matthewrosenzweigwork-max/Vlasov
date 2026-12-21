module

public import KineticRiesz.LaneG.FailureLaw

public section
namespace KRCycles
open MeasureTheory

variable {α : Type*} {n : ℕ}

@[expose] def pack (X : Fin n → α × α) (i : Fin (2*n)) : α :=
  let p := finProdFinEquiv.symm i
  if p.1 = (0 : Fin 2) then (X p.2).1 else (X p.2).2

@[simp] theorem pack_zero (X : Fin n → α × α) (i : Fin n) :
    pack X (finProdFinEquiv ((0 : Fin 2), i)) = (X i).1 := by
  simp [pack]

@[simp] theorem pack_one (X : Fin n → α × α) (i : Fin n) :
    pack X (finProdFinEquiv ((1 : Fin 2), i)) = (X i).2 := by
  simp [pack]

theorem measurable_pack [MeasurableSpace α] :
    Measurable (pack (n := n) (α := α)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases a
  · change Measurable (fun x : Fin n → α × α => pack x (finProdFinEquiv ((0 : Fin 2), j)))
    simp only [pack_zero]
    exact measurable_fst.comp (measurable_pi_apply j)
  · change Measurable (fun x : Fin n → α × α => pack x (finProdFinEquiv ((1 : Fin 2), j)))
    simp only [pack_one]
    exact measurable_snd.comp (measurable_pi_apply j)

end KRCycles
