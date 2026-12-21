module

public import KineticRiesz.Impl.LaneD.L4Phi
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# lem:local, node L4 step 3c (part 3): the gradient representative as a function of velocity (lane D)

Source: proof of lem:local, l.9672-9700 (the amplitude of eq:regularavg and its first velocity derivative).
At a fixed position, BIneq's amplitude is `y v = (L v ∘ P v ∘ inr)^♯`, with `L v = Df₀(Z₀(x, v))` and
`P v = P_{(x,v)}(0, r)` (this is `L4Phi.yRep`, definitionally). `yRep_family` gives `C¹` and
`‖y v‖ ≤ ‖L v‖ ‖P v‖`, `‖Dy v‖ ≤ ‖L v‖ ‖DP v‖ + ‖DL v‖ ‖P v‖`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Y

open KineticRiesz.Impl.LaneD.L4Phi

theorem norm_fderiv_clm_comp_le {X E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {c : X → F →L[ℝ] G} {g : X → E →L[ℝ] F} {x : X}
    (hc : DifferentiableAt ℝ c x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => (c y).comp (g y)) x‖ ≤
      ‖c x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ c x‖ * ‖g x‖ := by
  rw [fderiv_clm_comp hc hg]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have he : ((ContinuousLinearMap.compL ℝ E F G (c x)).comp (fderiv ℝ g x) +
      ((ContinuousLinearMap.compL ℝ E F G).flip (g x)).comp (fderiv ℝ c x)) h =
      (c x).comp (fderiv ℝ g x h) + (fderiv ℝ c x h).comp (g x) := by
    simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(c x).comp (fderiv ℝ g x h)‖ ≤ ‖c x‖ * (‖fderiv ℝ g x‖ * ‖h‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm h) (norm_nonneg _))
  have h2 : ‖(fderiv ℝ c x h).comp (g x)‖ ≤ (‖fderiv ℝ c x‖ * ‖h‖) * ‖g x‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ c x).le_opNorm h) (norm_nonneg _))
  calc _ ≤ ‖c x‖ * (‖fderiv ℝ g x‖ * ‖h‖) + (‖fderiv ℝ c x‖ * ‖h‖) * ‖g x‖ := add_le_add h1 h2
    _ = _ := by ring

variable {d : ℕ}

/-- `v ↦ (L v ∘ P v ∘ inr)^♯`. -/
theorem yRep_family {Lf : Pos d → Phase d →L[ℝ] ℝ} {Pf : Pos d → Phase d →L[ℝ] Phase d}
    (hL : ContDiff ℝ 1 Lf) (hP : ContDiff ℝ 1 Pf) :
    ContDiff ℝ 1 (fun v => (InnerProductSpace.toDual ℝ (Pos d)).symm
        ((Lf v).comp ((Pf v).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))))) ∧
    ∀ v, ‖(InnerProductSpace.toDual ℝ (Pos d)).symm
        ((Lf v).comp ((Pf v).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))))‖ ≤ ‖Lf v‖ * ‖Pf v‖ ∧
      ‖fderiv ℝ (fun v => (InnerProductSpace.toDual ℝ (Pos d)).symm
        ((Lf v).comp ((Pf v).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))))) v‖ ≤
        ‖Lf v‖ * ‖fderiv ℝ Pf v‖ + ‖fderiv ℝ Lf v‖ * ‖Pf v‖ := by
  set ι := ContinuousLinearMap.inr ℝ (Pos d) (Pos d) with hι
  set T := (InnerProductSpace.toDual ℝ (Pos d)).symm with hT
  have hι1 : ‖ι‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ (Pos d) (Pos d)
  have hPi : ContDiff ℝ 1 (fun v => (Pf v).comp ι) := hP.clm_comp contDiff_const
  have hLP : ContDiff ℝ 1 (fun v => (Lf v).comp ((Pf v).comp ι)) := hL.clm_comp hPi
  have hTc : ContDiff ℝ 1 (fun v => T ((Lf v).comp ((Pf v).comp ι))) :=
    T.toContinuousLinearEquiv.contDiff.comp hLP
  refine ⟨hTc, fun v => ⟨?_, ?_⟩⟩
  · rw [LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hι1)
  · have hdL : DifferentiableAt ℝ Lf v := (hL.differentiable one_ne_zero) v
    have hdP : DifferentiableAt ℝ Pf v := (hP.differentiable one_ne_zero) v
    have hdPi : DifferentiableAt ℝ (fun v => (Pf v).comp ι) v := (hPi.differentiable one_ne_zero) v
    have hTn : ‖fderiv ℝ (fun v => T ((Lf v).comp ((Pf v).comp ι))) v‖ =
        ‖fderiv ℝ (fun v => (Lf v).comp ((Pf v).comp ι)) v‖ := by
      rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one]
      exact LinearIsometryEquiv.norm_iteratedFDeriv_comp_left T
        (fun v => (Lf v).comp ((Pf v).comp ι)) v 1
    have h1 := norm_fderiv_clm_comp_le hdL hdPi
    have h2 : ‖fderiv ℝ (fun v => (Pf v).comp ι) v‖ ≤ ‖fderiv ℝ Pf v‖ := by
      have h := norm_fderiv_clm_comp_le (g := fun _ : Pos d => ι) hdP (differentiableAt_const ι)
      have hz : ‖Pf v‖ * ‖fderiv ℝ (fun _ : Pos d => ι) v‖ = 0 := by
        rw [fderiv_const_apply, ContinuousLinearMap.opNorm_zero, mul_zero]
      rw [hz, zero_add] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ Pf v)) hι1)
    have h3 : ‖(Pf v).comp ι‖ ≤ ‖Pf v‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hι1)
    rw [hTn]
    refine (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_left h2 (norm_nonneg (Lf v))
    · exact mul_le_mul_of_nonneg_left h3 (norm_nonneg (fderiv ℝ Lf v))

/-- `yRep` is the family above, definitionally. -/
theorem yRep_eq (L : Phase d →L[ℝ] ℝ) (P0 : ℝ → Phase d →L[ℝ] Phase d) (r : ℝ) :
    yRep L P0 r = (InnerProductSpace.toDual ℝ (Pos d)).symm
      (L.comp ((P0 r).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))) := rfl

end KineticRiesz.Impl.LaneD.L4Y
