module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# lem:local, node L2d (part P): state derivatives of time integrals (lane D)

Source: proof of lem:local, l.9636-9672 and l.9732-9734 ("these bounds come from the first-order
variation system at each derivative order"). Differentiating the integrated variational identities
`D Z_{u,t} = 1 - ∫_u^t DH_r(Z_{r,t}) ∘ D Z_{r,t} dr` in the state needs differentiation under the time
integral, to every order.

* `hasFDerivAt_integral_param`: if `G u` is differentiable and `(u, z) ↦ G u z`,
  `(u, z) ↦ D(G u) z` are jointly continuous, then `z ↦ ∫_a^b G u z du` has derivative
  `∫_a^b D(G u) z du`;
* `iteratedFDeriv_integral_param`: if every `G u` is `C^∞` and every `(u, z) ↦ D^j (G u) z` is jointly
  continuous, then `D^n (z ↦ ∫_a^b G u z du) = z ↦ ∫_a^b D^n (G u) z du` for every `n`.

The joint-continuity hypotheses are the form in which L1a (`flow_smooth`) and `IsSmoothBddField`
supply regularity. Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric

namespace KineticRiesz.Impl.LaneD.ParamInt

variable {E : Type} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [ProperSpace E] [CompleteSpace F] in
/-- A continuous linear equivalence commutes with interval integrals (stated with normed instances,
to avoid the seminormed instance path of multilinear-map spaces). -/
theorem map_intervalIntegral {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X ≃L[ℝ] Y) (f : ℝ → X) (a b : ℝ) :
    L (∫ u in a..b, f u) = ∫ u in a..b, L (f u) := by
  simp only [intervalIntegral, map_sub, L.integral_comp_comm]

omit [CompleteSpace F] in
/-- Differentiation under a time integral, with joint continuity in place of domination. -/
theorem hasFDerivAt_integral_param {G : ℝ → E → F} (hd : ∀ u, Differentiable ℝ (G u))
    (hc : Continuous (fun p : ℝ × E => G p.1 p.2))
    (hc' : Continuous (fun p : ℝ × E => fderiv ℝ (G p.1) p.2)) (a b : ℝ) (z : E) :
    HasFDerivAt (fun z => ∫ u in a..b, G u z) (∫ u in a..b, fderiv ℝ (G u) z) z := by
  have hK : IsCompact (uIcc a b ×ˢ closedBall z 1) :=
    isCompact_uIcc.prod (isCompact_closedBall z 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc'.continuousOn
  have hcu : ∀ x, Continuous (fun u => G u x) := fun x =>
    hc.comp (continuous_id.prodMk continuous_const)
  have hcu' : Continuous (fun u => fderiv ℝ (G u) z) :=
    hc'.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x u => G u x) (F' := fun x u => fderiv ℝ (G u) x) (bound := fun _ => C)
    (ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x => (hcu x).aestronglyMeasurable)
    ((hcu z).intervalIntegrable a b) hcu'.aestronglyMeasurable
    (ae_of_all _ fun u hu x hx =>
      hC (u, x) ⟨uIoc_subset_uIcc hu, ball_subset_closedBall hx⟩)
    intervalIntegrable_const
    (ae_of_all _ fun u _ x _ => (hd u x).hasFDerivAt)

/-- All state derivatives of a time integral, under joint continuity of the integrand's
state derivatives. -/
theorem iteratedFDeriv_integral_param (a b : ℝ) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : ℝ → E → F},
      (∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G u)) →
      (∀ j : ℕ, Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) p.2)) →
      iteratedFDeriv ℝ n (fun z => ∫ u in a..b, G u z) =
        fun z => ∫ u in a..b, iteratedFDeriv ℝ n (G u) z := by
  induction n with
  | zero =>
    intro F _ _ _ G _ _
    funext z
    rw [iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp]
    exact map_intervalIntegral (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
      (fun u => G u z) a b
  | succ n ih =>
    intro F _ _ _ G hs hc
    have hc1 : ∀ j : ℕ, Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j
        (fun y => fderiv ℝ (G p.1) y) p.2) := by
      intro j
      have he : ∀ (f : E → F) (y : E), iteratedFDeriv ℝ j (fun y => fderiv ℝ f y) y =
          (continuousMultilinearCurryRightEquiv' ℝ j E F) (iteratedFDeriv ℝ (j + 1) f y) := by
        intro f y
        rw [iteratedFDeriv_succ_eq_comp_right]
        simp
      simp_rw [he]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp (hc (j + 1))
    have hs1 : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ (G u) y) := fun u =>
      (hs u).fderiv_right le_rfl
    have hc' : Continuous (fun p : ℝ × E => fderiv ℝ (G p.1) p.2) := by
      exact ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).continuous.comp (hc1 0)).congr
        fun p => by simp [iteratedFDeriv_zero_eq_comp]
    have hc0 : Continuous (fun p : ℝ × E => G p.1 p.2) := by
      exact ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp (hc 0)).congr
        fun p => by simp [iteratedFDeriv_zero_eq_comp]
    have hfd : (fun z => fderiv ℝ (fun z => ∫ u in a..b, G u z) z) =
        fun z => ∫ u in a..b, fderiv ℝ (G u) z := funext fun z =>
      (hasFDerivAt_integral_param (fun u => (hs u).differentiable (by simp)) hc0 hc' a b z).fderiv
    have hG1 : ∀ u, iteratedFDeriv ℝ (n + 1) (G u) =
        (continuousMultilinearCurryRightEquiv' ℝ n E F).symm ∘
          iteratedFDeriv ℝ n (fun y => fderiv ℝ (G u) y) :=
      fun u => funext fun _ => iteratedFDeriv_succ_eq_comp_right
    funext z
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd, ih hs1 hc1]
    simp only [hG1, Function.comp_apply]
    exact map_intervalIntegral (X := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (E →L[ℝ] F))
      (Y := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F)
      (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv _ a b

end KineticRiesz.Impl.LaneD.ParamInt
