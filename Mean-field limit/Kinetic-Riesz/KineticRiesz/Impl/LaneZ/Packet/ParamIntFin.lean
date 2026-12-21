module

public import KineticRiesz.Impl.LaneZ.Packet.FdBFin
public import KineticRiesz.Impl.LaneD.ParamInt
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# lem:packet S-D2 (`ysmall_Ck`), file 2: state derivatives of a time integral at finite order (lane Z, Sonnet 5.5)

Source: l.7355-7360 (`D^k(Y_u - ξ - u w) = λ ∫_0^u (u-v) a(v) D^k(E_v ∘ Y_v) dv`: differentiate the integral equation in the phase).
The staged `LaneD.ParamInt.iteratedFDeriv_integral_param` needs `C^∞` slices; S-D2 only has `C^{m-1}`, so this file proves the
same statement for `C^n` slices with jointly continuous state derivatives of order `≤ n` (same induction, reusing the staged
`hasFDerivAt_integral_param` and `map_intervalIntegral`), together with the clamping lemma that turns hypotheses given on
`Icc 0 u*` into global joint continuity (`JCn`) for the clamped family.

* `iteratedFDeriv_integral_param_fin`: `z ↦ ∫_a^b G u z du` is `C^n` and `D^n` commutes with the integral;
* `clampI`, `jcn_clamp`: `JCn n (v ↦ g (clampI u* v))` from slice smoothness and joint continuity on `Icc 0 u* ×ˢ univ`.

No frozen statement; internal helpers.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric

namespace KineticRiesz.Impl.LaneZ.Packet

open KineticRiesz.Impl.LaneD.ParamInt

/-- All state derivatives of order `≤ n` of a time integral, under joint continuity of the integrand's
state derivatives of order `≤ n` (finite-order analogue of `ParamInt.iteratedFDeriv_integral_param`). -/
theorem iteratedFDeriv_integral_param_fin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (a b : ℝ) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : ℝ → E → F},
      (∀ u, ContDiff ℝ (n : WithTop ℕ∞) (G u)) →
      (∀ j : ℕ, j ≤ n → Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) p.2)) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun z => ∫ u in a..b, G u z) ∧
      iteratedFDeriv ℝ n (fun z => ∫ u in a..b, G u z) =
        fun z => ∫ u in a..b, iteratedFDeriv ℝ n (G u) z := by
  induction n with
  | zero =>
    intro F _ _ _ G hs hc
    have hc0 : Continuous (fun p : ℝ × E => G p.1 p.2) := by
      exact ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp (hc 0 le_rfl)).congr
        fun p => by simp [iteratedFDeriv_zero_eq_comp]
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : E) (u : ℝ) => G u z) (hc0.comp continuous_swap) a b
    · funext z
      rw [iteratedFDeriv_zero_eq_comp]
      simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp]
      exact map_intervalIntegral (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
        (fun u => G u z) a b
  | succ n ih =>
    intro F _ _ _ G hs hc
    have hc1 : ∀ j : ℕ, j ≤ n → Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j
        (fun y => fderiv ℝ (G p.1) y) p.2) := by
      intro j hj
      have he : ∀ (f : E → F) (y : E), iteratedFDeriv ℝ j (fun y => fderiv ℝ f y) y =
          (continuousMultilinearCurryRightEquiv' ℝ j E F) (iteratedFDeriv ℝ (j + 1) f y) := by
        intro f y
        rw [iteratedFDeriv_succ_eq_comp_right]
        simp
      simp_rw [he]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp (hc (j + 1) (by omega))
    have hs1 : ∀ u, ContDiff ℝ (n : WithTop ℕ∞) (fun y => fderiv ℝ (G u) y) := fun u =>
      (hs u).fderiv_right (by push_cast; exact le_rfl)
    have hc' : Continuous (fun p : ℝ × E => fderiv ℝ (G p.1) p.2) := by
      exact ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).continuous.comp (hc1 0 (Nat.zero_le n))).congr
        fun p => by simp [iteratedFDeriv_zero_eq_comp]
    have hc0 : Continuous (fun p : ℝ × E => G p.1 p.2) := by
      exact ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp (hc 0 (Nat.zero_le _))).congr
        fun p => by simp [iteratedFDeriv_zero_eq_comp]
    have hd : ∀ u, Differentiable ℝ (G u) := fun u =>
      (hs u).differentiable (by simp)
    have hfd : (fun z => fderiv ℝ (fun z => ∫ u in a..b, G u z) z) =
        fun z => ∫ u in a..b, fderiv ℝ (G u) z := funext fun z =>
      (hasFDerivAt_integral_param hd hc0 hc' a b z).fderiv
    have ih' := ih hs1 hc1
    refine ⟨?_, ?_⟩
    · have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [hcast]
      refine contDiff_succ_iff_fderiv.2 ⟨fun z => ?_, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
      · exact (hasFDerivAt_integral_param hd hc0 hc' a b z).differentiableAt
      · have hfd' : fderiv ℝ (fun z => ∫ u in a..b, G u z) = fun z => ∫ u in a..b, fderiv ℝ (G u) z := hfd
        rw [hfd']; exact ih'.1
    · have hG1 : ∀ u, iteratedFDeriv ℝ (n + 1) (G u) =
          (continuousMultilinearCurryRightEquiv' ℝ n E F).symm ∘
            iteratedFDeriv ℝ n (fun y => fderiv ℝ (G u) y) :=
        fun u => funext fun _ => iteratedFDeriv_succ_eq_comp_right
      funext z
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd, ih'.2]
      simp only [hG1, Function.comp_apply]
      exact map_intervalIntegral (X := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (E →L[ℝ] F))
        (Y := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F)
        (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv _ a b

/-- Clamp the time variable to `[0, u*]`. -/
@[expose] def clampI (ustar : ℝ) (v : ℝ) : ℝ := max 0 (min v ustar)

theorem continuous_clampI (ustar : ℝ) : Continuous (clampI ustar) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clampI_mem {ustar : ℝ} (hu : 0 ≤ ustar) (v : ℝ) : clampI ustar v ∈ Icc (0 : ℝ) ustar :=
  ⟨le_max_left _ _, max_le hu (min_le_right _ _)⟩

theorem clampI_of_mem {ustar v : ℝ} (hv : v ∈ Icc (0 : ℝ) ustar) : clampI ustar v = v := by
  unfold clampI
  rw [min_eq_left hv.2, max_eq_right hv.1]

/-- Hypotheses on `Icc 0 u*` give global joint continuity for the clamped family. -/
theorem jcn_clamp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} {ustar : ℝ} (hu : 0 ≤ ustar) {g : ℝ → E → F}
    (hs : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ (n : WithTop ℕ∞) (g v))
    (hc : ∀ j : ℕ, j ≤ n → ContinuousOn
      (fun q : ℝ × E => iteratedFDeriv ℝ j (g q.1) q.2) (Icc (0 : ℝ) ustar ×ˢ (univ : Set E))) :
    JCn n (fun v => g (clampI ustar v)) := by
  refine ⟨fun v => hs _ (clampI_mem hu v), fun j hj => ?_⟩
  have hcl : Continuous (fun p : ℝ × E => (clampI ustar p.1, p.2)) :=
    ((continuous_clampI ustar).comp continuous_fst).prodMk continuous_snd
  exact (hc j hj).comp_continuous hcl (fun p => ⟨clampI_mem hu p.1, mem_univ _⟩)

end KineticRiesz.Impl.LaneZ.Packet
