module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# th:failure (iii), node Fiii5 (part 5e, E3 glue): filling the selected groups

The selected groups are `g : Fin q → Fin n` (injective), the selection predicate is `∃ l, g l = i`, and
`selEquiv g hg : Fin q ≃ {i // ∃ l, g l = i}`. For a selected tuple `x : Fin q → α` and an unselected tuple
`r`, the full configuration `(piEquivPiSubtypeProd _ _).symm (piCongrLeft _ (selEquiv g hg) x, r)` has
`x l` at `g l` (`fill_apply_g`) and `r ⟨i, hi⟩` at an unselected `i` (`fill_apply_not`). Consumer: the
section identification in the I3-Dk assembly (`cond_sepOff_le_lintegral` meets `section_integral_mem_*`).

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {n q : ℕ}

/-- The selected groups as an enumeration of the selection subtype. -/
@[expose] def selEquiv (g : Fin q → Fin n) (hg : Function.Injective g) : Fin q ≃ {i // ∃ l, g l = i} :=
  Equiv.ofBijective (fun l => ⟨g l, l, rfl⟩)
    ⟨fun _ _ h => hg (congrArg Subtype.val h), fun ⟨_, l, hl⟩ => ⟨l, Subtype.ext hl⟩⟩

theorem selEquiv_apply (g : Fin q → Fin n) (hg : Function.Injective g) (l : Fin q) :
    selEquiv g hg l = ⟨g l, l, rfl⟩ := rfl

theorem fill_apply_g (g : Fin q → Fin n) (hg : Function.Injective g) (x : Fin q → α)
    (r : {i // ¬ ∃ l, g l = i} → α) (l : Fin q) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) (fun i => ∃ l, g l = i)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => α) (selEquiv g hg) x, r) (g l) =
      x l := by
  change (if h' : (∃ l', g l' = g l) then
      (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => α) (selEquiv g hg) x) ⟨g l, h'⟩
      else r ⟨g l, h'⟩) = x l
  rw [dite_eq_left_of_eq_true (eq_true ⟨l, rfl⟩)]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : {i // ∃ l, g l = i} => α)
    (selEquiv g hg) x l

theorem fill_apply_not (g : Fin q → Fin n) (hg : Function.Injective g) (x : Fin q → α)
    (r : {i // ¬ ∃ l, g l = i} → α) {i : Fin n} (hi : ¬ ∃ l, g l = i) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) (fun i => ∃ l, g l = i)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => α) (selEquiv g hg) x, r) i =
      r ⟨i, hi⟩ := by
  change (if h' : (∃ l, g l = i) then
      (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => α) (selEquiv g hg) x) ⟨i, h'⟩
      else r ⟨i, h'⟩) = r ⟨i, hi⟩
  rw [dite_eq_right_of_eq_false (eq_false hi)]

end KineticRiesz.Impl.LaneC.FailIII
