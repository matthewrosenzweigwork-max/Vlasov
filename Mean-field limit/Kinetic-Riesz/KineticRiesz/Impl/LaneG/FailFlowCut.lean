module

public import KineticRiesz.LaneG.GroupOrbit
public import KineticRiesz.LaneG.FailureKernel
public import KineticRiesz.LaneG.PerturbMotion
public import KineticRiesz.Impl.LaneA.LocalFlowFlow
public import KineticRiesz.Impl.LaneH.G4b.Cutoff

/-!
# th:failure (iv), node Fiv5b-1a: smooth fields and their compactly supported cutoffs

Source: sec:logpair, l.6540-6545 (parameter derivatives of the exact motion on `[0,h]`; the source takes their
existence for granted). Plan: Workers/F/FIV5B_PLAN.txt, route (R1).

* `contDiffOn_pairField_top`: the `N`-body field `pairField c (rieszForce s)` is `C^n` (every `n`) on the
  collision-free set (the staged `GroupOrbit.contDiffOn_pairField_riesz` is order `1`).
* `IntNoColl`, `isOpen_intNoColl`, `contDiffOn_intField`: the same for the isolated-groups field `intField`
  on the set where members of one group do not collide.
* `contDiff_smul_of_tsupport`, `exists_cutField`: for `F` smooth on an open `U` and compact `K ⊆ U` there is a
  `C^∞` field `G` with compact support, bounded derivatives (A's `IsSmoothBddField` for `fun _ => G`) and
  `G = F` on an open `V ⊇ K`, `V ⊆ U`.

Reuse (provenance): H's staged `G4b.exists_smooth_cutoff` (smooth Urysohn), A's staged `IsSmoothBddField`,
G's staged `FailureKernel.contDiffOn_rieszForce` (all orders), `GroupOrbit.isOpen_noCollision`.
UNCONDITIONAL. Author F.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

/-- The `N`-body pair field with the Riesz kernel is `C^n` on the collision-free set, for every `n`. -/
theorem contDiffOn_pairField_top {N : ℕ} (c s : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (pairField (d := d) (N := N) c (rieszForce s)) {Z | NoCollision Z} := by
  intro Z hZ
  apply ContDiffAt.contDiffWithinAt
  unfold pairField
  rw [contDiffAt_pi]
  intro i
  refine ContDiffAt.prodMk ?_ ?_
  · fun_prop
  · refine ContDiffAt.const_smul _ ?_
    refine ContDiffAt.sum fun j hj => ?_
    have hij : (Z i).1 - (Z j).1 ≠ 0 := sub_ne_zero.mpr (hZ i j (Finset.mem_filter.mp hj).2.symm)
    have hlin : ContDiffAt ℝ n (fun x : Config d N => (x i).1 - (x j).1) Z := by fun_prop
    exact ContDiffAt.comp (g := rieszForce s) Z
      ((Failure.contDiffOn_rieszForce s).contDiffAt (isOpen_compl_singleton.mem_nhds hij)) hlin

/-- The ODE field is `C^n` on the collision-free set. -/
theorem contDiffOn_odeField_top {N : ℕ} (s lam : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (odeField (d := d) (N := N) s lam) {Z | NoCollision Z} :=
  contDiffOn_pairField_top _ s

/-- Members of one group do not collide. -/
@[expose] def IntNoColl {m n : ℕ} (Z : Config d (m * n)) : Prop :=
  ∀ j j' : Fin (m * n), j' ≠ j → grpOf j' = grpOf j → (Z j).1 ≠ (Z j').1

theorem noCollision_intNoColl {m n : ℕ} {Z : Config d (m * n)} (hZ : NoCollision Z) : IntNoColl Z :=
  fun j j' hj _ => hZ j j' (Ne.symm hj)

theorem isOpen_intNoColl (m n : ℕ) : IsOpen {Z : Config d (m * n) | IntNoColl Z} := by
  have : {Z : Config d (m * n) | IntNoColl Z} =
      ⋂ j : Fin (m * n), ⋂ j' : Fin (m * n), ⋂ (_ : j' ≠ j), ⋂ (_ : grpOf j' = grpOf j),
        {Z : Config d (m * n) | (Z j).1 ≠ (Z j').1} := by
    ext Z; simp [IntNoColl]
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun j' => ?_
  refine isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_ne_fun (by fun_prop) (by fun_prop)

/-- The isolated-groups field is `C^n` where members of one group do not collide. -/
theorem contDiffOn_intField {m n : ℕ} (s lam : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (intField (d := d) (m := m) (n := n) s lam) {Z | IntNoColl Z} := by
  intro Z hZ
  apply ContDiffAt.contDiffWithinAt
  unfold intField intForce
  rw [contDiffAt_pi]
  intro j
  refine ContDiffAt.prodMk ?_ ?_
  · fun_prop
  · refine ContDiffAt.const_smul _ ?_
    refine ContDiffAt.sum fun j' hj' => ?_
    have hj'' := (Finset.mem_filter.mp hj').2
    have hij : (Z j).1 - (Z j').1 ≠ 0 := sub_ne_zero.mpr (hZ j j' hj''.1 hj''.2)
    have hlin : ContDiffAt ℝ k (fun x : Config d (m * n) => (x j).1 - (x j').1) Z := by fun_prop
    exact ContDiffAt.comp (g := rieszForce s) Z
      ((Failure.contDiffOn_rieszForce s).contDiffAt (isOpen_compl_singleton.mem_nhds hij)) hlin

section Cut

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
/-- A smooth map times a smooth cutoff supported in the open set of smoothness is smooth everywhere. -/
theorem contDiff_smul_of_tsupport {F : B → B} {U : Set B} (hU : IsOpen U) {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n F U) {χ : B → ℝ} (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ⊆ U) :
    ContDiff ℝ n (fun z => χ z • F z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds (hχU hz)))
  · have h0 : (fun z => χ z • F z) =ᶠ[𝓝 z] fun _ => (0 : B) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- Cutoff of a field smooth on an open set: a `C^∞` compactly supported field with bounded derivatives
that agrees with `F` on an open neighbourhood of a given compact set. -/
theorem exists_cutField {F : B → B} {U : Set B} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U) {K : Set B} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ G : B → B, LaneA.LocalFlow.IsSmoothBddField (fun _ : ℝ => G) ∧ HasCompactSupport G ∧
      ∃ V : Set B, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn G F V := by
  obtain ⟨χ, hχ, hχU, hχc, V, hV, hKV, hV1⟩ := Impl.LaneH.G4b.exists_smooth_cutoff hK hU hKU
  set G : B → B := fun z => χ z • F z with hGdef
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := contDiff_smul_of_tsupport hU hF hχ hχU
  have hGc : HasCompactSupport G := hχc.smul_right
  have hbd : ∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j G y‖ ≤ C := fun j =>
    ((hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hGc.iteratedFDeriv j))
  refine ⟨G, ⟨fun _ => hG, fun j => ?_, fun j _ => ?_⟩, hGc, V ∩ U, hV.inter hU,
    subset_inter hKV hKU, inter_subset_right, fun x hx => ?_⟩
  · exact (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_snd
  · obtain ⟨C, hC⟩ := hbd j
    exact ⟨C, fun _ y => hC y⟩
  · simp [hGdef, hV1 x hx.1]

end Cut

end KineticRiesz.Impl.LaneG.FailEnt
