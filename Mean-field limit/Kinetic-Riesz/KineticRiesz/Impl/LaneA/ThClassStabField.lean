module

public import KineticRiesz.Impl.LaneA.ThClassStabODE
public import KineticRiesz.LaneG.FailureKernel
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.rieszForce

/-!
# th:class TC-19 layer 6b (author A): the array field of eq:ode (source l.4823-4826)

`arrField s N Z b = (v_b, N⁻¹ ∑_{b' ≠ b} K_s(x_b - x_{b'}))` on an index type `ι` (the array `Σ i, G_i`).
It is `C¹` on the open collision-free set `noColl`; `sepSet κ Rb` (bounded, pairwise position gaps `≥ κ > 0`)
is a compact subset of `noColl`. Used with `exists_fwd_of_apriori` for the existence clause of TC-19.
-/

set_option autoImplicit false

@[expose] public section

open Set

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The eq:ode field on an array of particles. -/
noncomputable def arrField (s : ℝ) (N : ℕ) (Z : ι → Phase d) : ι → Phase d := fun b =>
  ((Z b).2, (N : ℝ)⁻¹ • ∑ b' ∈ Finset.univ.erase b, rieszForce s ((Z b).1 - (Z b').1))

/-- Collision-free configurations. -/
def noColl (ι : Type*) (d : ℕ) : Set (ι → Phase d) := {Z | ∀ b b', b ≠ b' → (Z b).1 ≠ (Z b').1}

/-- Bounded configurations with pairwise position gaps at least `κ`. -/
def sepSet (ι : Type*) (d : ℕ) (κ Rb : ℝ) : Set (ι → Phase d) :=
  {Z | (∀ b, ‖Z b‖ ≤ Rb) ∧ ∀ b b', b ≠ b' → κ ≤ ‖(Z b).1 - (Z b').1‖}

theorem isOpen_noColl : IsOpen (noColl ι d) := by
  have h : noColl ι d = ⋂ b, ⋂ b', {Z : ι → Phase d | b ≠ b' → (Z b).1 ≠ (Z b').1} := by
    ext Z; simp [noColl]
  rw [h]
  refine isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun b' => ?_
  by_cases hb : b = b'
  · simp [hb]
  · simp only [ne_eq, hb, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)

theorem contDiffOn_arrField (s : ℝ) (N : ℕ) :
    ContDiffOn ℝ 1 (arrField (d := d) (ι := ι) s N) (noColl ι d) := by
  refine contDiffOn_pi.2 fun b => ?_
  refine ContDiffOn.prodMk ?_ ?_
  · exact (by fun_prop : ContDiff ℝ 1 fun Z : ι → Phase d => (Z b).2).contDiffOn
  · refine ContDiffOn.const_smul _ (ContDiffOn.sum fun b' hb' => ?_)
    have hne : b' ≠ b := Finset.ne_of_mem_erase hb'
    have hlin : ContDiff ℝ 1 fun Z : ι → Phase d => (Z b).1 - (Z b').1 := by fun_prop
    refine (KineticRiesz.Impl.LaneG.Failure.contDiffOn_rieszForce s).comp hlin.contDiffOn ?_
    intro Z hZ
    simp only [mem_compl_iff, mem_singleton_iff, sub_eq_zero]
    exact hZ b b' (Ne.symm hne)

theorem isCompact_sepSet (κ Rb : ℝ) : IsCompact (sepSet ι d κ Rb) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : sepSet ι d κ Rb = (⋂ b, {Z : ι → Phase d | ‖Z b‖ ≤ Rb}) ∩
        ⋂ b, ⋂ b', {Z : ι → Phase d | b ≠ b' → κ ≤ ‖(Z b).1 - (Z b').1‖} := by
      ext Z; simp [sepSet]
    rw [h]
    refine IsClosed.inter (isClosed_iInter fun b => isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun b => isClosed_iInter fun b' => ?_)
    by_cases hb : b = b'
    · simp [hb]
    · simp only [ne_eq, hb, not_false_eq_true, forall_const]
      exact isClosed_le continuous_const (by fun_prop)
  · refine (Metric.isBounded_closedBall (x := (0 : ι → Phase d)) (r := max Rb 0)).subset ?_
    intro Z hZ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun b => (hZ.1 b).trans (le_max_left _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem sepSet_subset (κ Rb : ℝ) (hκ : 0 < κ) : sepSet ι d κ Rb ⊆ noColl ι d := by
  intro Z hZ b b' hbb' h
  have := hZ.2 b b' hbb'
  rw [h, sub_self, norm_zero] at this
  linarith

end KineticRiesz.Impl.LaneA.ThClassStab
