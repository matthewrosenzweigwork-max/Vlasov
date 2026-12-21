module

public import KineticRiesz.Impl.LaneG.FailFlowE1
public import KineticRiesz.Impl.LaneG.FailFlowE2Inst
public import KineticRiesz.Impl.LaneG.FailFlowCut

/-!
# [FLOW-CD] V5 helper: the second derivative of the `N`-body and isolated fields is the `src2` source (lane VA)

For a pair-sum field `F Z = (j ↦ ((Z j).2, c • ∑_{j' ∈ S j} K ((Z j).1 - (Z j').1)))` with `K` of class `C²` at every pair
difference of `X`, `D²F(X)[U, U] = (j ↦ (0, c • ∑_{j' ∈ S j} D²K(X_jj')[U_jj', U_jj']))`. The instances are the exact
field `odeField 0 lam` (source `src2`) and the isolated field `intField 0 lam` (source `src2Int`).
Reuse (provenance): staged `FailFlowE1.fderiv_sumField_apply`, `odeField_eq_sumField`, `intField_eq_sumField`;
`FailFlowE2Inst.src2`, `src2Int`. UNCONDITIONAL. Author VA (Sonnet 5.5); reviewer R.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneVA

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

/-- Second derivative of a pair-sum field in the diagonal direction `U`. -/
theorem fderiv2_sumField_apply {N : ℕ} (c : ℝ) {K : Pos d → Pos d} (S : Fin N → Finset (Fin N))
    {X : Config d N} (hK : ∀ j, ∀ j' ∈ S j, ContDiffAt ℝ 2 K ((X j).1 - (X j').1))
    (U : Config d N) (j : Fin N) :
    fderiv ℝ (fderiv ℝ (fun Z : Config d N => fun j => ((Z j).2, c • ∑ j' ∈ S j, K ((Z j).1 - (Z j').1)))) X U U j =
      (0, c • ∑ j' ∈ S j,
        iteratedFDeriv ℝ 2 K ((X j).1 - (X j').1) ![(U j).1 - (U j').1, (U j).1 - (U j').1]) := by
  set F : Config d N → Config d N := fun Z => fun j => ((Z j).2, c • ∑ j' ∈ S j, K ((Z j).1 - (Z j').1))
    with hFdef
  have hFc : ContDiffAt ℝ 2 F X := by
    rw [contDiffAt_pi]
    intro j
    refine ContDiffAt.prodMk (by fun_prop) (ContDiffAt.const_smul _ (ContDiffAt.sum fun j' hj' => ?_))
    have hlin : ContDiffAt ℝ 2 (fun x : Config d N => (x j).1 - (x j').1) X := by fun_prop
    exact (hK j j' hj').comp X hlin
  have hd1 : DifferentiableAt ℝ (fderiv ℝ F) X :=
    (hFc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  -- the first derivative is given by `fderiv_sumField_apply` near `X`
  have hevK : ∀ᶠ Z in 𝓝 X, ∀ j, ∀ j' ∈ S j, DifferentiableAt ℝ K ((Z j).1 - (Z j').1) := by
    refine Filter.eventually_all.2 fun j => (Filter.eventually_all_finset (S j)).2 fun j' hj' => ?_
    have hcont : Continuous (fun Z : Config d N => (Z j).1 - (Z j').1) := by fun_prop
    have h1 : ∀ᶠ y in 𝓝 ((X j).1 - (X j').1), ContDiffAt ℝ 2 K y := (hK j j' hj').eventually (by simp)
    exact (hcont.continuousAt.eventually h1).mono fun Z hZ => hZ.differentiableAt (by norm_num)
  set g : Config d N → Config d N := fun Z j =>
    ((U j).2, c • ∑ j' ∈ S j, fderiv ℝ K ((Z j).1 - (Z j').1) ((U j).1 - (U j').1)) with hgdef
  have hev : (fun Z => fderiv ℝ F Z U) =ᶠ[𝓝 X] g := by
    filter_upwards [hevK] with Z hZ
    funext j
    exact fderiv_sumField_apply c S (fun j j' hj' => hZ j j' hj') U j
  have e1 : fderiv ℝ (fun Z => fderiv ℝ F Z U) X U = fderiv ℝ (fderiv ℝ F) X U U := by
    have h := hd1.hasFDerivAt.clm_apply (hasFDerivAt_const U X)
    rw [h.fderiv]
    simp
  rw [← e1, hev.fderiv_eq]
  -- derivative of `g`
  set π₂ : Phase d →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  set P : Fin N → Config d N →L[ℝ] Phase d := fun j => ContinuousLinearMap.proj j
  set π₁ : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  set Δ : Fin N → Fin N → Config d N →L[ℝ] Pos d := fun j j' => π₁.comp (P j) - π₁.comp (P j')
  have hΔ : ∀ j j' (Z : Config d N), Δ j j' Z = (Z j).1 - (Z j').1 := fun _ _ _ => rfl
  have hcomp : ∀ j, HasFDerivAt (fun Z : Config d N =>
      ((U j).2, c • ∑ j' ∈ S j, fderiv ℝ K ((Z j).1 - (Z j').1) ((U j).1 - (U j').1)))
      ((0 : Config d N →L[ℝ] Pos d).prod (c • ∑ j' ∈ S j,
        ((fderiv ℝ K ((X j).1 - (X j').1)).comp (0 : Pos d →L[ℝ] Pos d) +
          (fderiv ℝ (fderiv ℝ K) ((X j).1 - (X j').1)).flip ((U j).1 - (U j').1)).comp (Δ j j'))) X := by
    intro j
    refine HasFDerivAt.prodMk (hasFDerivAt_const ((U j).2) X) ?_
    refine HasFDerivAt.const_smul ?_ c
    refine HasFDerivAt.fun_sum fun j' hj' => ?_
    have hdK : DifferentiableAt ℝ (fderiv ℝ K) ((X j).1 - (X j').1) :=
      ((hK j j' hj').fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 := (hdK.hasFDerivAt.clm_apply (hasFDerivAt_const ((U j).1 - (U j').1) ((X j).1 - (X j').1))).comp X
      (Δ j j').hasFDerivAt
    simpa only [Function.comp_def, hΔ] using h1
  have hall := hasFDerivAt_pi.2 hcomp
  rw [hall.fderiv]
  simp [Δ, π₁, P, iteratedFDeriv_two_apply]

/-- `D²(odeField 0 lam)(X)[U, U] = src2 lam X U` at a collision-free configuration. -/
theorem fderiv2_odeField_apply {m n : ℕ} (lam : ℝ) {X : Config d (m * n)} (hX : NoCollision X)
    (U : Config d (m * n)) :
    fderiv ℝ (fderiv ℝ (odeField (d := d) (N := m * n) 0 lam)) X U U = src2 lam X U := by
  funext j
  rw [odeField_eq_sumField (N := m * n) 0 lam]
  rw [fderiv2_sumField_apply (lam / ((m * n : ℕ) : ℝ)) (fun j => Finset.univ.filter (· ≠ j)) (fun j j' hj' => ?_) U j]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    exact Failure.contDiffAt_rieszForce_top 0 (sub_ne_zero.2 (hX j j' (Ne.symm hj'))) (n := 2)

/-- `D²(intField 0 lam)(G)[U, U] = src2Int lam G U` at a configuration without internal collisions. -/
theorem fderiv2_intField_apply {m n : ℕ} (lam : ℝ) {G : Config d (m * n)} (hG : IntNoColl G)
    (U : Config d (m * n)) :
    fderiv ℝ (fderiv ℝ (intField (d := d) (m := m) (n := n) 0 lam)) G U U = src2Int lam G U := by
  funext j
  rw [intField_eq_sumField (m := m) (n := n) 0 lam]
  rw [fderiv2_sumField_apply (lam / ((m * n : ℕ) : ℝ))
    (fun j => Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j)) (fun j j' hj' => ?_) U j]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    exact Failure.contDiffAt_rieszForce_top 0 (sub_ne_zero.2 (hG j j' hj'.1 hj'.2)) (n := 2)

end KineticRiesz.Impl.LaneVA
