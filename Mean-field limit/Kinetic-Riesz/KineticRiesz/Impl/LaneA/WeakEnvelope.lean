module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

/-! An elementary dual substitute for optimal transport in the identification
argument. The distorted map need not be continuous and the supremum need not
be attained. The constants are one, including on the two exceptional sets. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open Set MeasureTheory

variable {X : Type*} {c : X → X → ℝ} {a φ : X → ℝ} {F : X → X}

structure Cost (c : X → X → ℝ) : Prop where
  refl : ∀ x, c x x = 0
  nonneg : ∀ x y, 0 ≤ c x y
  symm : ∀ x y, c x y = c y x
  triangle : ∀ x y z, c x z ≤ c x y + c y z

structure Test (c : X → X → ℝ) (φ : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ φ x
  ub : ∀ x, φ x ≤ 1
  diff : ∀ x y, φ x - φ y ≤ c x y

def minor (c : X → X → ℝ) (a φ : X → ℝ) (F : X → X) (x y : X) :=
  φ (F y) - a y - c x y

def env (c : X → X → ℝ) (a φ : X → ℝ) (F : X → X) (x : X) :=
  max 0 (⨆ y, minor c a φ F x y)

theorem env_bounds (hc : Cost c) (ha : ∀ x, 0 ≤ a x) (hφ : Test c φ)
    (hd : ∀ x y, c (F x) (F y) ≤ c x y + a x + a y) :
    Test c (env c a φ F) ∧ (∀ x, |φ (F x) - env c a φ F x| ≤ a x) := by
  have hm (x y : X) : minor c a φ F x y ≤ 1 := by
    unfold minor
    linarith [hφ.ub (F y),ha y,hc.nonneg x y]
  have hb (x : X) : BddAbove (range (minor c a φ F x)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨y,rfl⟩
    exact hm x y
  have hl (x y : X) : minor c a φ F x y ≤ env c a φ F x :=
    (le_ciSup (hb x) y).trans (le_max_right _ _)
  have hp (x : X) : 0 ≤ env c a φ F x := le_max_left _ _
  refine ⟨⟨hp,fun x => ?_,fun x y => ?_⟩,fun x => ?_⟩
  · let : Nonempty X := ⟨x⟩
    exact max_le zero_le_one (ciSup_le (hm x))
  · let : Nonempty X := ⟨x⟩
    rw [sub_le_iff_le_add]
    refine max_le (add_nonneg (hc.nonneg _ _) (hp _)) (ciSup_le fun z => ?_)
    have h := hc.triangle y x z
    rw [hc.symm y x] at h
    have hl' := hl y z
    unfold minor at hl' ⊢
    linarith
  · let : Nonempty X := ⟨x⟩
    rw [abs_le]
    constructor
    · have hu : env c a φ F x ≤ φ (F x) + a x := by
        refine max_le (add_nonneg (hφ.pos _) (ha _)) (ciSup_le fun y => ?_)
        have h := hd y x
        rw [hc.symm y x] at h
        unfold minor
        linarith [hφ.diff (F y) (F x)]
      linarith
    · have hx := hl x x
      rw [minor,hc.refl] at hx
      linarith

theorem scaled_test {δ : ℝ} {d : X → X → ℝ} {M : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hl : ∀ x y, φ x - φ y ≤ M * d x y)
    (hp : ∀ x, 0 ≤ φ x) (hu : ∀ x, φ x ≤ 1)
    (hc : ∀ x y, δ * min (M * d x y) 1 ≤ c x y) :
    Test c (fun x => δ * φ x) := by
  refine ⟨fun x => mul_nonneg hδ (hp x),
    fun x => (mul_le_mul_of_nonneg_left (hu x) hδ).trans (by rw [mul_one]; exact hδ1),?_⟩
  intro x y
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_min (hl x y)
    ((sub_le_self _ (hp y)).trans (hu x))) hδ).trans (hc x y)

end KineticRiesz.Impl.LaneA.WeakEnvelope
