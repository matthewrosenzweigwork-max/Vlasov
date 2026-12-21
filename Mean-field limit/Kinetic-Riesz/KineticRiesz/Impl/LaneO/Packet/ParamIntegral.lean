module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Lane O checked helper: lem:packet S-E3 node `param_integral` (differentiation under the integral, finite order)
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Technique: induction on the order `n`, generalised over the (complete) target space, with
`hasFDerivAt_integral_of_dominated_of_fderiv_le` at each step (as in staged `LaneD.ParamInt.hasFDerivAt_integral_param`, but with domination by a
constant on the `ξ`-ball instead of compactness of a time interval, which is what S-E3 needs: `G` is supported in `‖ξ‖ ≤ R₀`).
The `y`-derivative of `F` is `R ∘ D F` with `R : (P →L V) →L (Y →L V)`, `R f = f ∘ inr`, `‖R‖ ≤ 1`, so the derivative integrand is again a function of the same
kind with the same constant (target space `Y →L V`). Statement: if `F : Pos d × Pos d → V` is `C^n`, vanishes for `‖ξ‖ > R₀`, and `‖D^j F‖ ≤ K` for `j ≤ n`,
then `y ↦ ∫ ξ, F (ξ, y)` is `C^n` with `‖D^j ·‖ ≤ vol(closedBall 0 R₀) · K`, `j ≤ n`. Mathlib + frozen `Pos` only. No frozen statement. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz

/-- Precomposition with the second-factor inclusion is a continuous linear map of norm `≤ 1`. -/
theorem exists_inrComp (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ R : (Pos d × Pos d →L[ℝ] V) →L[ℝ] (Pos d →L[ℝ] V), ‖R‖ ≤ 1 ∧
      ∀ f, R f = f.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := by
  have hinr : ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by simp [Prod.norm_def]
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => f.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl } 1 (fun f => ?_), ?_, fun f => rfl⟩
  · simp only [one_mul]
    exact (f.opNorm_comp_le _).trans (by simpa using mul_le_mul_of_nonneg_left hinr (norm_nonneg f))
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _

variable {d : ℕ}

/-- Domination of a `ξ`-supported function by a constant on the `ξ`-ball. -/
theorem slice_dom {V : Type} [NormedAddCommGroup V] {R0 K : ℝ} {F : Pos d × Pos d → V}
    (hs : ∀ p : Pos d × Pos d, R0 < ‖p.1‖ → F p = 0) (hK : ∀ p, ‖F p‖ ≤ K) (ξ y : Pos d) :
    ‖F (ξ, y)‖ ≤ (closedBall (0 : Pos d) R0).indicator (fun _ => K) ξ := by
  by_cases hξ : ξ ∈ closedBall (0 : Pos d) R0
  · rw [indicator_of_mem hξ]
    exact hK _
  · rw [indicator_of_notMem hξ]
    have : R0 < ‖ξ‖ := by simpa using hξ
    simp [hs (ξ, y) this]

theorem integrable_indicator_ball (R0 K : ℝ) :
    Integrable ((closedBall (0 : Pos d) R0).indicator fun _ => K) (volume : Measure (Pos d)) :=
  (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)

/-- The slice integral is bounded by `vol(closedBall 0 R₀) · K`. -/
theorem norm_slice_integral_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {R0 K : ℝ} {F : Pos d × Pos d → V}
    (hs : ∀ p : Pos d × Pos d, R0 < ‖p.1‖ → F p = 0) (hK : ∀ p, ‖F p‖ ≤ K) (y : Pos d) :
    ‖∫ ξ, F (ξ, y)‖ ≤ (volume (closedBall (0 : Pos d) R0)).toReal * K := by
  have h := norm_integral_le_of_norm_le (integrable_indicator_ball (d := d) R0 K)
    (ae_of_all (volume : Measure (Pos d)) fun ξ => slice_dom hs hK ξ y)
  rw [integral_indicator_const _ measurableSet_closedBall] at h
  simpa [Measure.real] using h

/-- **S-E3 node `param_integral`.** -/
theorem param_integral (R0 : ℝ) (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (F : Pos d × Pos d → V) (K : ℝ),
      ContDiff ℝ (n : WithTop ℕ∞) F → (∀ p : Pos d × Pos d, R0 < ‖p.1‖ → F p = 0) →
      (∀ j : ℕ, j ≤ n → ∀ p, ‖iteratedFDeriv ℝ j F p‖ ≤ K) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun y : Pos d => ∫ ξ, F (ξ, y)) ∧
      ∀ j : ℕ, j ≤ n → ∀ y, ‖iteratedFDeriv ℝ j (fun y : Pos d => ∫ ξ, F (ξ, y)) y‖ ≤
        (volume (closedBall (0 : Pos d) R0)).toReal * K := by
  induction n with
  | zero =>
    intro V _ _ _ F K hF hs hK
    have hK0 : ∀ p, ‖F p‖ ≤ K := fun p => by simpa using hK 0 le_rfl p
    have hFc : Continuous F := hF.continuous
    refine ⟨?_, fun j hj y => ?_⟩
    · rw [Nat.cast_zero, contDiff_zero]
      exact continuous_of_dominated (bound := (closedBall (0 : Pos d) R0).indicator fun _ => K)
        (fun y => (hFc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (fun y => ae_of_all _ fun ξ => slice_dom hs hK0 ξ y) (integrable_indicator_ball R0 K)
        (ae_of_all _ fun ξ => hFc.comp (continuous_const.prodMk continuous_id))
    · obtain rfl : j = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      exact norm_slice_integral_le hs hK0 y
  | succ n ih =>
    intro V _ _ _ F K hF hs hK
    obtain ⟨R, hR1, hRf⟩ := exists_inrComp d V
    have hn1 : ((n : ℕ) : WithTop ℕ∞) + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by push_cast; exact le_rfl
    have hFd : Differentiable ℝ F := hF.differentiable (by exact_mod_cast Nat.succ_ne_zero n)
    have hK0 : ∀ p, ‖F p‖ ≤ K := fun p => by simpa using hK 0 (Nat.zero_le _) p
    have hKnn : 0 ≤ K := (norm_nonneg _).trans (hK0 0)
    have hfd : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ F) := hF.fderiv_right hn1
    set F' : Pos d × Pos d → (Pos d →L[ℝ] V) := fun p => R (fderiv ℝ F p) with hF'def
    have hF'cd : ContDiff ℝ (n : WithTop ℕ∞) F' := R.contDiff.comp hfd
    have hF's : ∀ p : Pos d × Pos d, R0 < ‖p.1‖ → F' p = 0 := by
      intro p hp
      have hev : F =ᶠ[𝓝 p] fun _ => (0 : V) :=
        Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_fst.norm)).mem_nhds hp)
          fun q hq => hs q hq
      simp [hF'def, hev.fderiv_eq]
    have hF'K : ∀ j : ℕ, j ≤ n → ∀ p, ‖iteratedFDeriv ℝ j F' p‖ ≤ K := by
      intro j hj p
      have h1 : ‖iteratedFDeriv ℝ j (R ∘ fderiv ℝ F) p‖ ≤ ‖R‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ F) p‖ :=
        R.norm_iteratedFDeriv_comp_left (hfd.contDiffAt) (by exact_mod_cast hj)
      rw [norm_iteratedFDeriv_fderiv] at h1
      have h2 := hK (j + 1) (by omega) p
      exact h1.trans (by simpa using mul_le_mul hR1 h2 (norm_nonneg _) zero_le_one)
    obtain ⟨hH'cd, hH'b⟩ := ih F' K hF'cd hF's hF'K
    have hderiv : ∀ y : Pos d, HasFDerivAt (fun y => ∫ ξ, F (ξ, y)) (∫ ξ, F' (ξ, y)) y := by
      intro y
      have hFc : Continuous F := hF.continuous
      have hF'c : Continuous F' := hF'cd.continuous
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y ξ => F (ξ, y))
        (F' := fun y ξ => F' (ξ, y)) (bound := (closedBall (0 : Pos d) R0).indicator fun _ => K)
        (s := univ) univ_mem
        (Eventually.of_forall fun x =>
          (hFc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_
        (hF'c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
        (integrable_indicator_ball R0 K) ?_
      · exact (integrable_indicator_ball R0 K).mono'
          (hFc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun ξ => slice_dom hs hK0 ξ y)
      · refine ae_of_all _ fun ξ x _ => slice_dom hF's (fun p => ?_) ξ x
        simpa using hF'K 0 (Nat.zero_le _) p
      · refine ae_of_all _ fun ξ x _ => ?_
        have h : HasFDerivAt (fun x' => F (ξ, x'))
            ((fderiv ℝ F (ξ, x)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) x :=
          (hFd (ξ, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right ξ x)
        show HasFDerivAt (fun x' => F (ξ, x')) (R (fderiv ℝ F (ξ, x))) x
        rw [hRf]
        exact h
    have hfdH : fderiv ℝ (fun y : Pos d => ∫ ξ, F (ξ, y)) = fun y => ∫ ξ, F' (ξ, y) :=
      funext fun y => (hderiv y).fderiv
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    refine ⟨?_, fun j hj y => ?_⟩
    · rw [hcast, contDiff_succ_iff_fderiv]
      refine ⟨fun y => (hderiv y).differentiableAt, fun h => ?_, ?_⟩
      · exact absurd h (by simp)
      · rw [hfdH]; exact hH'cd
    · cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact norm_slice_integral_le hs hK0 y
      | succ j =>
        rw [← norm_iteratedFDeriv_fderiv, hfdH]
        exact hH'b j (by omega) y

end KineticRiesz.Impl.LaneO.Packet
end
