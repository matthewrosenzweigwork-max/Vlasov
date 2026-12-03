import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedGen
import TerminalFieldCoulomb.Hierarchy.IsC12Algebra

/-!
# The exponential mark `w = e^{d(u-m)}` and its generator identity (the corresponding source passage)

For a `C^{1,2}` function `g` (the prescribed transition `u = P_{·,t} h` transported to `Phase1`)
solving the prescribed backward equation (`IsBackwardSol`), the mark
`cubeExpMark d m g = exp (d (g − m))` is `C^{1,2}` (`isC12On_cubeExpMark`), has
`∇ w = d w ∇ g` (`fderiv_cubeExpMark`), and satisfies the *sourced* backward equation

  `(∂_s + v·∇_y + E·∇_v + νΔ_v) w = ν d² |∇_v g|² w`  on `(0, T)`

(`cubeExpMark_isBackwardSolSrc`; the corresponding source passage of the source).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- The backward equation with a source: `∂_s w = −(∇w·(v, E) + νΔ_v w) + S` on `(0, T)`. -/
def IsBackwardSolSrc (T ν : ℝ) (E : ℝ → Space → Space) (w S : ℝ → Phase1 → ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ z : Phase1, HasDerivAt (fun r => w r z)
    (-(fderiv ℝ (w s) z (z.2, E s z.1) +
      ν * ∑ c, fderiv ℝ (fderiv ℝ (w s)) z (velUnit1 c) (velUnit1 c)) + S s z) s

/-- The exponential mark `e^{d (g − m)}`. -/
noncomputable def cubeExpMark {X : Type*} (d m : ℝ) (g : ℝ → X → ℝ) : ℝ → X → ℝ :=
  fun s z => Real.exp (d * (g s z - m))

/-- The source `ν d² |∇_v g|² w`. -/
noncomputable def cubeExpSrc (ν d m : ℝ) (g : ℝ → Phase1 → ℝ) : ℝ → Phase1 → ℝ :=
  fun s z => ν * d ^ 2 * (∑ c, (fderiv ℝ (g s) z (velUnit1 c)) ^ 2) * cubeExpMark d m g s z

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T d m : ℝ} {g : ℝ → X → ℝ}

theorem hasFDerivAt_cubeExpMark (hg : HRS.IsC12On T univ g) {t : ℝ} (ht : t ∈ Icc 0 T) (x : X) :
    HasFDerivAt (cubeExpMark d m g t) ((d * cubeExpMark d m g t x) • fderiv ℝ (g t) x) x := by
  have h := (((hg.hasFDerivAt t ht x trivial).sub_const m).const_mul d).exp
  refine h.congr_fderiv ?_
  ext v
  simp only [cubeExpMark, smul_apply, smul_eq_mul]
  ring

theorem fderiv_cubeExpMark (hg : HRS.IsC12On T univ g) {t : ℝ} (ht : t ∈ Icc 0 T) (x : X) :
    fderiv ℝ (cubeExpMark d m g t) x = (d * cubeExpMark d m g t x) • fderiv ℝ (g t) x :=
  (hasFDerivAt_cubeExpMark hg ht x).fderiv

theorem hasFDerivAt_fderiv_cubeExpMark (hg : HRS.IsC12On T univ g) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : X) :
    HasFDerivAt (fderiv ℝ (cubeExpMark d m g t))
      ((d * cubeExpMark d m g t x) • fderiv ℝ (fderiv ℝ (g t)) x +
        (d ^ 2 * cubeExpMark d m g t x) • (fderiv ℝ (g t) x).smulRight (fderiv ℝ (g t) x)) x := by
  have e : fderiv ℝ (cubeExpMark d m g t) =
      fun y => (d * cubeExpMark d m g t y) • fderiv ℝ (g t) y :=
    funext (fderiv_cubeExpMark hg ht)
  rw [e]
  have h1 : HasFDerivAt (fun y => d * cubeExpMark d m g t y)
      (d • ((d * cubeExpMark d m g t x) • fderiv ℝ (g t) x)) x :=
    ((hasFDerivAt_cubeExpMark hg ht x).const_mul d).congr_fderiv (by simp)
  have h2 := h1.smul (hg.hasFDerivAt_fderiv t ht x trivial)
  convert h2 using 1
  ext h k
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem fderiv_fderiv_cubeExpMark (hg : HRS.IsC12On T univ g) {t : ℝ} (ht : t ∈ Icc 0 T) (x : X) :
    fderiv ℝ (fderiv ℝ (cubeExpMark d m g t)) x =
      (d * cubeExpMark d m g t x) • fderiv ℝ (fderiv ℝ (g t)) x +
        (d ^ 2 * cubeExpMark d m g t x) • (fderiv ℝ (g t) x).smulRight (fderiv ℝ (g t) x) :=
  (hasFDerivAt_fderiv_cubeExpMark hg ht x).fderiv

theorem hasDerivWithinAt_cubeExpMark (hg : HRS.IsC12On T univ g) (x : X) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => cubeExpMark d m g r x)
      (d * cubeExpMark d m g t x * derivWithin (fun r => g r x) (Icc 0 T) t) (Icc 0 T) t := by
  have h := (((hg.hasDerivWithinAt x trivial t ht).sub_const m).const_mul d).exp
  refine h.congr_deriv ?_
  simp only [cubeExpMark]
  ring

theorem derivWithin_cubeExpMark (hT : 0 < T) (hg : HRS.IsC12On T univ g) (x : X) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    derivWithin (fun r => cubeExpMark d m g r x) (Icc 0 T) t =
      d * cubeExpMark d m g t x * derivWithin (fun r => g r x) (Icc 0 T) t :=
  (hasDerivWithinAt_cubeExpMark hg x ht).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem continuous_cubeExpMark (hg : HRS.IsC12On T univ g) :
    ContinuousOn (uncurry (cubeExpMark d m g)) (Icc 0 T ×ˢ univ) := by
  have := (hg.cont.sub continuousOn_const (g := fun _ => m)).const_smul d
  exact (Real.continuous_exp.comp_continuousOn (this)).congr fun p _ => by
    simp [cubeExpMark, uncurry]

/-- **The exponential mark is `C^{1,2}`.** -/
theorem isC12On_cubeExpMark (hT : 0 < T) (hg : HRS.IsC12On T univ g) :
    HRS.IsC12On T univ (cubeExpMark d m g) where
  cont := continuous_cubeExpMark hg
  hasFDerivAt t ht x _ := (hasFDerivAt_cubeExpMark hg ht x).differentiableAt.hasFDerivAt
  hasFDerivAt_fderiv t ht x _ :=
    (hasFDerivAt_fderiv_cubeExpMark hg ht x).differentiableAt.hasFDerivAt
  cont_fderiv := by
    have hdw : ContinuousOn (fun p : ℝ × X => d * cubeExpMark d m g p.1 p.2) (Icc 0 T ×ˢ univ) :=
      continuousOn_const.mul (continuous_cubeExpMark hg)
    refine ContinuousOn.congr (hdw.smul hg.cont_fderiv) fun p hp => ?_
    exact fderiv_cubeExpMark hg hp.1 p.2
  cont_fderiv₂ := by
    have hdw : ContinuousOn (fun p : ℝ × X => d * cubeExpMark d m g p.1 p.2) (Icc 0 T ×ˢ univ) :=
      continuousOn_const.mul (continuous_cubeExpMark hg)
    have hdw2 : ContinuousOn (fun p : ℝ × X => d ^ 2 * cubeExpMark d m g p.1 p.2)
        (Icc 0 T ×ˢ univ) :=
      continuousOn_const.mul (continuous_cubeExpMark hg)
    have hs : ContinuousOn (fun p : ℝ × X =>
        (fderiv ℝ (g p.1) p.2).smulRight (fderiv ℝ (g p.1) p.2)) (Icc 0 T ×ˢ univ) := by
      have h1 := (ContinuousLinearMap.smulRightL ℝ X (X →L[ℝ] ℝ)).continuous.comp_continuousOn
        hg.cont_fderiv
      exact h1.clm_apply hg.cont_fderiv
    refine ContinuousOn.congr ((hdw.smul hg.cont_fderiv₂).add (hdw2.smul hs)) fun p hp => ?_
    exact fderiv_fderiv_cubeExpMark hg hp.1 p.2
  hasDerivWithinAt x _ t ht := by
    rw [derivWithin_cubeExpMark hT hg x ht]
    exact hasDerivWithinAt_cubeExpMark hg x ht
  cont_deriv := by
    have hdw : ContinuousOn (fun p : ℝ × X => d * cubeExpMark d m g p.1 p.2) (Icc 0 T ×ˢ univ) :=
      continuousOn_const.mul (continuous_cubeExpMark hg)
    refine ContinuousOn.congr (hdw.mul hg.cont_deriv) fun p hp => ?_
    exact derivWithin_cubeExpMark hT hg p.2 hp.1

end

variable {T ν d m : ℝ} {E : ℝ → Space → Space} {g : ℝ → Phase1 → ℝ}

/-- **The mark identity** (the corresponding source passage): `w = e^{d(g−m)}` satisfies
`(∂_s + v·∇_y + E·∇_v + νΔ_v) w = ν d² |∇_v g|² w` on `(0, T)`, given the backward equation for
`g`. -/
theorem cubeExpMark_isBackwardSolSrc (hg : HRS.IsC12On T univ g) (hbw : IsBackwardSol T ν E g)
    (d m : ℝ) : IsBackwardSolSrc T ν E (cubeExpMark d m g) (cubeExpSrc ν d m g) := by
  intro s hs z
  have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have h := (((hbw s hs z).sub_const m).const_mul d).exp
  refine h.congr_deriv ?_
  simp only [fderiv_cubeExpMark hg hs', fderiv_fderiv_cubeExpMark hg hs', add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.sum_add_distrib, cubeExpSrc]
  simp only [cubeExpMark, sq, ← Finset.mul_sum]
  ring

end TerminalFieldCoulomb.Cube
