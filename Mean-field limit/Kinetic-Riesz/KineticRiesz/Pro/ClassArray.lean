module

public import KineticRiesz.Impl.LaneA.ThClassStability
public import KineticRiesz.Impl.LaneA.ThClassPathMeas
public import KineticRiesz.Frozen.LaneF.ArrayLaw
public import KineticRiesz.Frozen.LaneF.AdmData

/-!
The labelled finite-particle path in the conclusion of TC-19. No assumption on
uniqueness, measurability or collision avoidance is required of the chosen lift.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassStab

variable {d q n N : ℕ} {s T : ℝ} {side : Fin n → Fin q → ℕ}

lemma no_collision_within {i : Fin n} (hS : ∀ l, 0 < side i l)
    {Z : (Σ j, GridIdx (side j)) → Phase d}
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ γ α : GridIdx (side i), (∃ l, (α l).val ≠ 0) →
        c * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (side i l : ℝ)‖ ≤
          ‖(Z ⟨i, γ⟩).1 - (Z ⟨i, γ + α⟩).1‖)
    {γ γ' : GridIdx (side i)} (he : (Z ⟨i, γ⟩).1 = (Z ⟨i, γ'⟩).1) : γ = γ' := by
  by_contra hne
  have hzero : ∃ l, ((γ' - γ) l).val ≠ 0 := by
    by_contra! h
    apply hne
    rw [← idx_add_sub hS γ γ']
    funext l
    haveI : NeZero (side i l) := ⟨(hS l).ne'⟩
    have h0 : (γ' - γ) l = 0 := Fin.ext (h l)
    rw [Pi.add_apply, h0, add_zero]
  have hb := hl γ (γ' - γ) hzero
  rw [idx_add_sub hS, he, sub_self, norm_zero] at hb
  apply (not_lt_of_ge hb)
  apply mul_pos hc
  apply norm_pos_iff.mpr
  intro hz
  obtain ⟨l, hl⟩ := hzero
  have ha := one_le_abs_shortRep _ hl
  have ha' : (shortRep ((γ' - γ) l) : ℝ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one ha)
  have hS' : (side i l : ℝ) ≠ 0 := by exact_mod_cast (hS l).ne'
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') ha') hS' (congrFun hz l)

theorem labelled_path (hs : 0 ≤ s) (e : Fin N ≃ Σ i, GridIdx (side i))
    (Z : ℝ → (Σ i, GridIdx (side i)) → Phase d)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Z
        (fun b => ((Z t b).2, (N : ℝ)⁻¹ • ∑ b' ∈ Finset.univ.erase b,
          rieszForce s ((Z t b).1 - (Z t b').1))) (Icc 0 T) t)
    (hS : ∀ i l, 0 < side i l) {c : ℝ} (hc : 0 < c)
    (hcross : ∀ t ∈ Icc (0 : ℝ) T, ∀ b b' : Σ i, GridIdx (side i), b.1 ≠ b'.1 →
        0 < ‖(Z t b).1 - (Z t b').1‖)
    (hwithin : ∀ t ∈ Icc (0 : ℝ) T, ∀ (i : Fin n) (γ α : GridIdx (side i)),
      (∃ l, (α l).val ≠ 0) →
        c * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (side i l : ℝ)‖ ≤
          ‖(Z t ⟨i, γ⟩).1 - (Z t ⟨i, γ + α⟩).1‖) (t : Icc (0 : ℝ) T) :
    particlePath (odeField s 1) T (fun i => Z 0 (e i)) t = fun i => Z t (e i) := by
  classical
  have hI : ∀ u ∈ Icc (0 : ℝ) T, Function.Injective (fun b => (Z u b).1) := by
    rintro u hu ⟨i, γ⟩ ⟨j, γ'⟩ he
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i)
        (no_collision_within (hS i) hc (hwithin u hu i) he)
    · exact False.elim ((norm_pos_iff.mp (hcross u hu ⟨i, γ⟩ ⟨j, γ'⟩ hij)) (sub_eq_zero.mpr he))
  have hz : IsCFSolution (odeField s 1) T (fun i => Z 0 (e i)) (fun u i => Z u (e i)) := by
    refine ⟨rfl, fun u hu i j hij he => hij (e.injective (hI u hu he)), fun u hu => ?_⟩
    refine hasDerivWithinAt_pi.2 fun i => ?_
    have heq : odeField s 1 (fun j => Z u (e j)) i =
        ((Z u (e i)).2, (N : ℝ)⁻¹ • ∑ b' ∈ Finset.univ.erase (e i),
          rieszForce s ((Z u (e i)).1 - (Z u b').1)) := by
      simp only [odeField, pairField, one_div]
      congr 2
      refine Finset.sum_equiv e (fun j => ?_) (fun j _ => rfl)
      simp [Finset.mem_erase]
    rw [heq]
    exact hasDerivWithinAt_pi.1 (hd u hu) (e i)
  obtain ⟨CK, -, hKb⟩ := Impl.LaneG.Failure.kernelBounds_rieszForce (d := d) hs
  exact Impl.LaneE.Criterion.particlePath_eq_of_isCFSolution (1 / N)
    (Impl.LaneG.Failure.contDiffOn_rieszForce s) hKb hs hz t

end KineticRiesz.Pro.Class
