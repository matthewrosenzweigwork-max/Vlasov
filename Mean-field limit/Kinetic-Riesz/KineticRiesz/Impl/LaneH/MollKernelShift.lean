module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# lem:local, node N3d (helper): differentiation under a shifted integral (author H)

`sint χ J u z = ∫ y, χ y • u (z - J y)` for an integrable weight `χ` on `Y` and a continuous linear
`J : Y →L[ℝ] E`. If `u` is `C^∞` with every derivative bounded, then `sint χ J u` is `C^∞` and
`D^k (sint χ J u) = sint χ J (D^k u)`.

Consumers in N3d: `J = inl` on phase space (`mollPhase`, c3), `J = id` on position space
(`χ ⋆ F`, c4/c5), and `χ = f`, `J = fst`, `u = χ_ε` (the density side of N3d-b).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH.MollKernel

open MeasureTheory Filter Topology Metric

variable {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shifted integral `z ↦ ∫ y, χ y • u (z - J y)`. -/
@[expose] def sint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : Y → ℝ) (J : Y →L[ℝ] E)
    (u : E → F) (z : E) : F :=
  ∫ y, χ y • u (z - J y)

omit [NormedSpace ℝ Y] in
theorem integrable_smul_of_norm_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : Y → ℝ} (hχ : Integrable χ) {v : Y → F} (hv : Continuous v) {C : ℝ}
    (hC : ∀ y, ‖v y‖ ≤ C) : Integrable (fun y => χ y • v y) :=
  (hχ.norm.mul_const C).mono' (hχ.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (ae_of_all _ fun y => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))

theorem bdd_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) : ∃ C : ℝ, ∀ z, ‖u z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb 0
  exact ⟨C, fun z => by simpa only [norm_iteratedFDeriv_zero] using hC z⟩

theorem bdd_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (fderiv ℝ u) z‖ ≤ C := fun k => by
  obtain ⟨C, hC⟩ := hb (k + 1)
  exact ⟨C, fun z => by rw [norm_iteratedFDeriv_fderiv]; exact hC z⟩

theorem hasFDerivAt_sint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : Y → ℝ} (hχ : Integrable χ) (J : Y →L[ℝ] E) {u : E → F}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) (z₀ : E) :
    HasFDerivAt (sint χ J u) (sint χ J (fderiv ℝ u) z₀) z₀ := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
  have huc : Continuous u := hdiff.continuous
  have hu'c : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  obtain ⟨C0, hC0⟩ := bdd_zero hb
  obtain ⟨C1, hC1⟩ := bdd_zero (bdd_fderiv hb)
  have hint : ∀ z, Integrable (fun y => χ y • u (z - J y)) := fun z =>
    integrable_smul_of_norm_le hχ (huc.comp (continuous_const.sub J.continuous)) fun y => hC0 _
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z y =>
      χ y • fderiv ℝ u (z - J y)) (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hint z).1) (hint z₀)
    (integrable_smul_of_norm_le hχ (hu'c.comp (continuous_const.sub J.continuous))
      fun y => hC1 _).1
    (bound := fun y => ‖χ y‖ * C1) (ae_of_all _ fun y z _ => ?_) (hχ.norm.mul_const C1)
    (ae_of_all _ fun y z _ => ?_)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
  · have h2 := (hdiff (z - J y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (J y))
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_smul (χ y)

theorem fderiv_sint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : Y → ℝ} (hχ : Integrable χ) (J : Y →L[ℝ] E) {u : E → F}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) :
    fderiv ℝ (sint χ J u) = sint χ J (fderiv ℝ u) :=
  funext fun z => (hasFDerivAt_sint hχ J hu hb z).fderiv

theorem contDiff_sint_nat {χ : Y → ℝ} (hχ : Integrable χ) (J : Y →L[ℝ] E) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : E → F},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u →
      (∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) → ContDiff ℝ n (sint χ J u) := by
  induction n with
  | zero =>
    intro F _ _ _ u hu hb
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun z => (hasFDerivAt_sint hχ J hu hb z).continuousAt
  | succ n ih =>
    intro F _ _ _ u hu hb
    exact (contDiff_succ_iff_hasFDerivAt (n := n)).2
      ⟨_, ih (hu.fderiv_right (by simp)) (bdd_fderiv hb), fun z => hasFDerivAt_sint hχ J hu hb z⟩

theorem contDiff_sint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : Y → ℝ} (hχ : Integrable χ) (J : Y →L[ℝ] E) {u : E → F}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sint χ J u) :=
  contDiff_infty.2 fun n => contDiff_sint_nat hχ J n hu hb

omit [OpensMeasurableSpace Y] [SecondCountableTopology Y] in
/-- A continuous linear equivalence commutes with the shifted integral. -/
theorem map_sint {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (L : F ≃L[ℝ] F') (χ : Y → ℝ) (J : Y →L[ℝ] E) (H : E → F) (z : E) :
    L (sint χ J H z) = sint χ J (fun e => L (H e)) z := by
  unfold sint
  rw [← L.integral_comp_comm]
  simp only [map_smul]

/-- `D^k (sint χ J u) = sint χ J (D^k u)`. -/
theorem iteratedFDeriv_sint {χ : Y → ℝ} (hχ : Integrable χ) (J : Y →L[ℝ] E) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : E → F},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u →
      (∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) →
      iteratedFDeriv ℝ k (sint χ J u) = sint χ J (iteratedFDeriv ℝ k u) := by
  induction k with
  | zero =>
    intro F _ _ _ u _ _
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    funext z
    exact map_sint (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv χ J u z
  | succ k ih =>
    intro F _ _ _ u hu hb
    have hfd : (fun z => fderiv ℝ (sint χ J u) z) = sint χ J (fderiv ℝ u) :=
      fderiv_sint hχ J hu hb
    have hu1 : iteratedFDeriv ℝ (k + 1) u =
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm ∘
          iteratedFDeriv ℝ k (fun y => fderiv ℝ u y) :=
      funext fun _ => iteratedFDeriv_succ_eq_comp_right
    funext z
    rw [iteratedFDeriv_succ_eq_comp_right, hfd, ih (hu.fderiv_right (by simp)) (bdd_fderiv hb), hu1]
    exact map_sint (F := ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] F))
      (F' := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) F)
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.toContinuousLinearEquiv χ J _ z

omit [OpensMeasurableSpace Y] [SecondCountableTopology Y] in
/-- Pointwise bound by the weighted integral of the norm. -/
theorem norm_sint_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : Y → ℝ)
    (J : Y →L[ℝ] E) (u : E → F) (z : E) :
    ‖sint χ J u z‖ ≤ ∫ y, ‖χ y‖ * ‖u (z - J y)‖ :=
  (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (ae_of_all _ fun _ => norm_smul _ _)))

end KineticRiesz.Impl.LaneH.MollKernel
