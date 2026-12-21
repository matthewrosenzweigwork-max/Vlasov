module

public import KineticRiesz.Impl.LaneD.L4Phi
public import KineticRiesz.Impl.LaneD.TwoTime
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# lem:local, node L4 step 3c-5 (L4Pt-b): measurability and integrability for the B-inequality (lane D)

Source: proof of lem:local, l.9672-9700 ("integrate in terminal velocity"). `bIneq` requires these inputs:
- the `(r, v)` integrand `⟪y_r(v), D^mF_r(w_r v)[a_{c,r}(v)]⟫` is integrable on `(0, t] × ℝ^d`;
- `Rest` is integrable with `∫|Rest| ≤ R`.
Both follow from joint continuity and a bound `C (1 + ‖v‖)^{-(d+1)}`.

* `continuous_propagator_joint`: `(r, z) ↦ D(Y_u ∘ Yi_r)(Y_r (Yi_t z))` is jointly continuous.
* `continuous_yRep_joint`: the gradient representative `y_r` is jointly continuous in `(r, z)`.
* `integrable_prod_of_bound`: a continuous function on `ℝ × Pos d` with
  `|g(r, v)| ≤ C (1 + ‖v‖)^{-(d+1)}` for `r ∈ (0, t]` is integrable on `(0, t] × Pos d`.
* `integrable_of_bound`, `integral_abs_le_of_bound`: the same in `v` alone, with `∫|g| ≤ C ∫(1 + ‖v‖)^{-(d+1)}`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4PtB

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.TwoTime KineticRiesz.Impl.LaneD.L4Phi

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The propagator at a terminal time `t` is jointly continuous in `(r, z)`. -/
theorem continuous_propagator_joint {Y Yi : ℝ → B → B} (hY : JC Y)
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (u t : ℝ) :
    Continuous (fun q : ℝ × B => fderiv ℝ (Y u ∘ Yi q.1) (Y q.1 (Yi t q.2))) := by
  have hYic : Continuous (Yi t) := (hYs t).2.continuous
  have hDYc : Continuous (fun q : ℝ × B => fderiv ℝ (Y q.1) (Yi t q.2)) :=
    hY.fderiv.continuous.comp (continuous_fst.prodMk (hYic.comp continuous_snd))
  have hDuc : Continuous (fun q : ℝ × B => fderiv ℝ (Y u) (Yi t q.2)) :=
    ((hYs u).1.continuous_fderiv (by simp)).comp (hYic.comp continuous_snd)
  have hinvEq : ∀ r p, fderiv ℝ (Yi r) (Y r p) = Ring.inverse (fderiv ℝ (Y r) p) := by
    intro r p
    obtain ⟨h1, h2⟩ := fderiv_inv_comp hinv hYs r p
    let U : (B →L[ℝ] B)ˣ := ⟨fderiv ℝ (Y r) p, fderiv ℝ (Yi r) (Y r p),
      by rw [ContinuousLinearMap.mul_def]; exact h1, by rw [ContinuousLinearMap.mul_def]; exact h2⟩
    change _ = Ring.inverse (U : B →L[ℝ] B)
    rw [Ring.inverse_unit]
    rfl
  have hIc : Continuous (fun q : ℝ × B => Ring.inverse (fderiv ℝ (Y q.1) (Yi t q.2))) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨h1, h2⟩ := fderiv_inv_comp hinv hYs q.1 (Yi t q.2)
    let U : (B →L[ℝ] B)ˣ := ⟨fderiv ℝ (Y q.1) (Yi t q.2), fderiv ℝ (Yi q.1) (Y q.1 (Yi t q.2)),
      by rw [ContinuousLinearMap.mul_def]; exact h1, by rw [ContinuousLinearMap.mul_def]; exact h2⟩
    exact (NormedRing.inverse_continuousAt U).comp
      (f := fun q : ℝ × B => fderiv ℝ (Y q.1) (Yi t q.2)) hDYc.continuousAt
  have he : (fun q : ℝ × B => fderiv ℝ (Y u ∘ Yi q.1) (Y q.1 (Yi t q.2))) =
      fun q => (fderiv ℝ (Y u) (Yi t q.2)).comp (Ring.inverse (fderiv ℝ (Y q.1) (Yi t q.2))) := by
    funext q
    rw [fderiv_comp (Y q.1 (Yi t q.2)) (((hYs u).1.differentiable (by simp)) _)
      (((hYs q.1).2.differentiable (by simp)) _), (hinv q.1).1 (Yi t q.2), hinvEq q.1]
  rw [he]
  exact hDuc.clm_comp hIc

variable {d : ℕ}

/-- The gradient representative is jointly continuous in `(r, z)`. -/
theorem continuous_yRep_joint {Lf : Phase d → Phase d →L[ℝ] ℝ} (hL : Continuous Lf)
    {P0 : Phase d → ℝ → Phase d →L[ℝ] Phase d} (hP : Continuous (fun q : ℝ × Phase d => P0 q.2 q.1)) :
    Continuous (fun q : ℝ × Phase d => yRep (Lf q.2) (P0 q.2) q.1) := by
  unfold yRep
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp
    ((hL.comp continuous_snd).clm_comp (hP.clm_comp continuous_const))

theorem integrable_weight_d (d : ℕ) :
    Integrable (fun v : Pos d => (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :=
  integrable_one_add_norm (E := Pos d) (μ := volume) (r := (d : ℝ) + 1)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith)

/-- Integrability on `(0, t] × Pos d` from continuity and velocity decay. -/
theorem integrable_prod_of_bound {g : ℝ × Pos d → ℝ} (hg : Continuous g) {t C : ℝ}
    (hb : ∀ r ∈ Ioc 0 t, ∀ v, |g (r, v)| ≤ C * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :
    Integrable g ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hc : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc 0 t)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact integrable_const C
  have hbd : Integrable (fun p : ℝ × Pos d => C * (1 + ‖p.2‖) ^ (-((d : ℝ) + 1)))
      ((volume.restrict (Ioc 0 t)).prod volume) :=
    hc.mul_prod (integrable_weight_d d)
  refine hbd.mono' hg.aestronglyMeasurable ?_
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioc 0 t)).prod (volume : Measure (Pos d))), p.1 ∈ Ioc 0 t :=
    (Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  rw [Real.norm_eq_abs]
  exact hb p.1 hp p.2

/-- Integrability in velocity from continuity and decay. -/
theorem integrable_of_bound {g : Pos d → ℝ} (hg : Continuous g) {C : ℝ}
    (hb : ∀ v, |g v| ≤ C * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) : Integrable g :=
  ((integrable_weight_d d).const_mul C).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hb v)

/-- `∫|g| ≤ C ∫(1 + ‖v‖)^{-(d+1)}`. -/
theorem integral_abs_le_of_bound {g : Pos d → ℝ} {C : ℝ}
    (hb : ∀ v, |g v| ≤ C * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :
    ∫ v, |g v| ≤ C * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => abs_nonneg _)
    ((integrable_weight_d d).const_mul C) (Filter.Eventually.of_forall hb)

end KineticRiesz.Impl.LaneD.L4PtB
