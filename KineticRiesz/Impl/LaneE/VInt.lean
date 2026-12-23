module

public import KineticRiesz.Impl.LaneE.FlowFinLip

/-!
# B2 / O3 (part 1): finite-order differentiation of velocity integrals

`vInt μ G x = ∫ v, G (x, v) ∂μ`. For `Phase d` and `μ = volume` this is the frozen `spatialDensity`
(by `rfl`). Suppose `G` is `C^n`, vanishes for `‖v‖ > Rv`, and satisfies `‖D^j G‖ ≤ M j` for `j ≤ n`. Then
`vInt μ G` is `C^n` and `‖D^j (vInt μ G)‖ ≤ μ.real (closedBall 0 Rv) * M j` (`vInt_contDiff_bound`).

Consequences: a difference bound (`vInt` is linear) and a Lipschitz bound for the top derivative
(`vInt_topLip`, by translation in `x`). Differentiation under the integral sign uses Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le`, by induction on the order and with the codomain
generalised. D's staged `ParamInt` (time integrals, `C^∞` hypotheses for the iterated form) is not
needed here.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.VInt

open Set MeasureTheory Metric KineticRiesz.Impl.LaneE.FlowFin
open scoped ContDiff

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The velocity integral `x ↦ ∫ v, G (x, v) ∂μ`. -/
noncomputable def vInt [MeasurableSpace V] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) (G : X × V → F) (x : X) : F :=
  ∫ v, G (x, v) ∂μ

section Deriv

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vanishing for `‖v‖ > Rv` passes to the derivative. -/
theorem fderiv_eq_zero_of_vanish {G : X × V → F} {Rv : ℝ} (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0)
    (x : X) (v : V) (hv : Rv < ‖v‖) : fderiv ℝ G (x, v) = 0 := by
  have hopen : IsOpen {p : X × V | Rv < ‖p.2‖} := isOpen_lt continuous_const continuous_snd.norm
  have heq : G =ᶠ[nhds (x, v)] fun _ => 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hv) fun p hp => hs p.1 p.2 hp
  rw [heq.fderiv_eq, fderiv_const_apply]

/-- The `x`-partial derivative, as a function on the product. -/
noncomputable def xDeriv (G : X × V → F) (p : X × V) : X →L[ℝ] F :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ X V)

/-- Precomposition with `inl`, a map of norm `≤ 1`. -/
noncomputable def preInl : (X × V →L[ℝ] F) →L[ℝ] (X →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ X (X × V) F).flip (ContinuousLinearMap.inl ℝ X V)

theorem preInl_apply (φ : X × V →L[ℝ] F) : preInl (X := X) (V := V) φ = φ.comp (ContinuousLinearMap.inl ℝ X V) :=
  rfl

theorem norm_preInl_le : ‖preInl (X := X) (V := V) (F := F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
    rw [preInl_apply, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ X V))

theorem xDeriv_eq (G : X × V → F) : xDeriv G = fun p => preInl (fderiv ℝ G p) := rfl

end Deriv

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

section Basic

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure V) [IsFiniteMeasureOnCompacts μ]

theorem integrable_bnd (Rv M : ℝ) : Integrable ((closedBall (0 : V) Rv).indicator fun _ => M) μ :=
  (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [IsFiniteMeasureOnCompacts μ] in
theorem integral_bnd (Rv M : ℝ) :
    ∫ v, (closedBall (0 : V) Rv).indicator (fun _ => M) v ∂μ = μ.real (closedBall 0 Rv) * M := by
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedSpace ℝ F] [IsFiniteMeasureOnCompacts μ] in
theorem norm_le_bnd {G : X × V → F} {Rv M : ℝ} (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0)
    (hM : ∀ p, ‖G p‖ ≤ M) (x : X) (v : V) :
    ‖G (x, v)‖ ≤ (closedBall (0 : V) Rv).indicator (fun _ => M) v := by
  by_cases hv : v ∈ closedBall (0 : V) Rv
  · rw [indicator_of_mem hv]; exact hM _
  · rw [indicator_of_notMem hv, hs x v (by simpa using hv), norm_zero]

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
theorem integrable_slice {G : X × V → F} (hG : Continuous G) {Rv M : ℝ}
    (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0) (hM : ∀ p, ‖G p‖ ≤ M) (x : X) :
    Integrable (fun v => G (x, v)) μ :=
  (integrable_bnd μ Rv M).mono' (hG.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (ae_of_all _ fun v => norm_le_bnd hs hM x v)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem norm_vInt_le {G : X × V → F} {Rv M : ℝ} (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0)
    (hM : ∀ p, ‖G p‖ ≤ M) (x : X) : ‖vInt μ G x‖ ≤ μ.real (closedBall 0 Rv) * M := by
  rw [vInt, ← integral_bnd μ Rv M]
  exact norm_integral_le_of_norm_le (integrable_bnd μ Rv M) (ae_of_all _ fun v => norm_le_bnd hs hM x v)

omit [NormedSpace ℝ X] in
theorem continuous_vInt {G : X × V → F} (hG : Continuous G) {Rv M : ℝ}
    (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0) (hM : ∀ p, ‖G p‖ ≤ M) : Continuous (vInt μ G) :=
  continuous_of_dominated (fun x => (hG.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => ae_of_all _ fun v => norm_le_bnd hs hM x v) (integrable_bnd μ Rv M)
    (ae_of_all _ fun v => hG.comp (Continuous.prodMk_left v))

omit [NormedSpace ℝ X] in
theorem vInt_sub [CompleteSpace F] {G G' : X × V → F} (hG : Continuous G) (hG' : Continuous G') {Rv M M' : ℝ}
    (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0) (hM : ∀ p, ‖G p‖ ≤ M)
    (hs' : ∀ x v, Rv < ‖v‖ → G' (x, v) = 0) (hM' : ∀ p, ‖G' p‖ ≤ M') :
    vInt μ G - vInt μ G' = vInt μ (G - G') := by
  funext x
  simp only [Pi.sub_apply, vInt]
  rw [integral_sub (integrable_slice μ hG hs hM x) (integrable_slice μ hG' hs' hM' x)]

end Basic

variable (μ : Measure V) [IsFiniteMeasureOnCompacts μ]

theorem hasFDerivAt_vInt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : X × V → F} (hG : ContDiff ℝ 1 G) {Rv M0 M1 : ℝ} (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0)
    (hM0 : ∀ p, ‖G p‖ ≤ M0) (hM1 : ∀ p, ‖fderiv ℝ G p‖ ≤ M1) (x : X) :
    HasFDerivAt (vInt μ G) (vInt μ (xDeriv G) x) x := by
  have hGc : Continuous G := hG.continuous
  have hDc : Continuous (xDeriv G) := by
    rw [xDeriv_eq]; exact (preInl (X := X) (V := V) (F := F)).continuous.comp (hG.continuous_fderiv (by simp))
  have hsD : ∀ x v, Rv < ‖v‖ → xDeriv G (x, v) = 0 := fun x v hv => by
    rw [xDeriv, fderiv_eq_zero_of_vanish hs x v hv, ContinuousLinearMap.zero_comp]
  have hMD : ∀ p, ‖xDeriv G p‖ ≤ M1 := fun p => by
    rw [xDeriv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ X V)).trans (hM1 p))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x v => G (x, v))
    (F' := fun x v => xDeriv G (x, v)) (bound := (closedBall (0 : V) Rv).indicator fun _ => M1)
    (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (hGc.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (integrable_slice μ hGc hs hM0 x) (hDc.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (ae_of_all _ fun v y _ => norm_le_bnd hsD hMD y v) (integrable_bnd μ Rv M1)
    (ae_of_all _ fun v y _ => ?_)
  have hd : HasFDerivAt G (fderiv ℝ G (y, v)) (y, v) :=
    ((hG.differentiable (by simp)) (y, v)).hasFDerivAt
  exact hd.comp y (hasFDerivAt_prodMk_left y v)

/-- **O3 core.** Finite-order regularity and bounds of a velocity integral. -/
theorem vInt_contDiff_bound (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (G : X × V → F) (Rv : ℝ) (M : ℕ → ℝ), ContDiff ℝ n G → (∀ x v, Rv < ‖v‖ → G (x, v) = 0) →
      (∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j G p‖ ≤ M j) →
      ContDiff ℝ n (vInt μ G) ∧
        ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (vInt μ G) x‖ ≤ μ.real (closedBall 0 Rv) * M j := by
  have hM0 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : X × V → F) (M : ℝ),
      (∀ p, ‖iteratedFDeriv ℝ 0 G p‖ ≤ M) → ∀ p, ‖G p‖ ≤ M := fun G M h p => by
    simpa using h p
  induction n with
  | zero =>
    intro F _ _ _ G Rv M hG hs hM
    have hc : Continuous G := by simpa using hG
    refine ⟨?_, fun j hj x => ?_⟩
    · simpa using continuous_vInt μ hc hs (hM0 G (M 0) (hM 0 le_rfl))
    · obtain rfl : j = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      exact norm_vInt_le μ hs (hM0 G (M 0) (hM 0 le_rfl)) x
  | succ n ih =>
    intro F _ _ _ G Rv M hG hs hM
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hM1 : ∀ p, ‖fderiv ℝ G p‖ ≤ M 1 := fun p =>
      calc ‖fderiv ℝ G p‖ = ‖iteratedFDeriv ℝ 0 (fderiv ℝ G) p‖ := norm_iteratedFDeriv_zero.symm
        _ = ‖iteratedFDeriv ℝ (0 + 1) G p‖ := norm_iteratedFDeriv_fderiv
        _ ≤ M 1 := hM 1 (by omega) p
    have hfd : fderiv ℝ (vInt μ G) = vInt μ (xDeriv G) := funext fun x =>
      (hasFDerivAt_vInt μ hG1 hs (hM0 G (M 0) (hM 0 (by omega))) hM1 x).fderiv
    have hdiff : Differentiable ℝ (vInt μ G) := fun x =>
      (hasFDerivAt_vInt μ hG1 hs (hM0 G (M 0) (hM 0 (by omega))) hM1 x).differentiableAt
    have hGn : ContDiff ℝ n (fderiv ℝ G) := hG.fderiv_right (by exact_mod_cast le_refl (n + 1))
    have hDn : ContDiff ℝ n (xDeriv G) := by
      rw [xDeriv_eq]; exact (preInl (X := X) (V := V) (F := F)).contDiff.comp hGn
    have hsD : ∀ x v, Rv < ‖v‖ → xDeriv G (x, v) = 0 := fun x v hv => by
      rw [xDeriv, fderiv_eq_zero_of_vanish hs x v hv, ContinuousLinearMap.zero_comp]
    have hMD : ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j (xDeriv G) p‖ ≤ M (j + 1) := fun j hj p => by
      rw [xDeriv_eq]
      refine (norm_iteratedFDeriv_clm_comp_le (g := fderiv ℝ G) (preInl (X := X) (V := V) (F := F))
        norm_preInl_le hGn hj p).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact hM (j + 1) (by omega) p
    obtain ⟨hIc, hIb⟩ := ih (xDeriv G) Rv (fun j => M (j + 1)) hDn hsD hMD
    refine ⟨?_, fun j hj x => ?_⟩
    · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      exact ⟨hdiff, by simp, hfd ▸ hIc⟩
    · rcases j with _ | j
      · rw [norm_iteratedFDeriv_zero]
        exact norm_vInt_le μ hs (hM0 G (M 0) (hM 0 (by omega))) x
      · rw [← norm_iteratedFDeriv_fderiv, hfd]
        exact hIb j (by omega) x

/-- Lipschitz bound for the top derivative of a velocity integral, from a Lipschitz bound in `x` for the
top derivative of `G`. -/
theorem vInt_topLip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ}
    {G : X × V → F} (hG : ContDiff ℝ n G) {Rv : ℝ} (M : ℕ → ℝ) (hs : ∀ x v, Rv < ‖v‖ → G (x, v) = 0)
    (hM : ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j G p‖ ≤ M j) {L : ℝ}
    (hL : ∀ p (a : X), ‖iteratedFDeriv ℝ n G (p + (a, 0)) - iteratedFDeriv ℝ n G p‖ ≤ L * ‖a‖)
    (x a : X) :
    ‖iteratedFDeriv ℝ n (vInt μ G) (x + a) - iteratedFDeriv ℝ n (vInt μ G) x‖ ≤
      μ.real (closedBall 0 Rv) * (L * ‖a‖) := by
  set Ga : X × V → F := fun p => G (p + (a, 0)) - G p with hGa
  have hGac : ContDiff ℝ n Ga := (hG.comp (contDiff_id.add contDiff_const)).sub hG
  have hsa : ∀ x v, Rv < ‖v‖ → Ga (x, v) = 0 := fun x v hv => by
    show G ((x, v) + (a, 0)) - G (x, v) = 0
    rw [Prod.mk_add_mk, add_zero, hs _ _ hv, hs _ _ hv, sub_zero]
  have hMa : ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j Ga p‖ ≤ M j + M j := fun j hj p => by
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
    rw [hGa, show (fun p => G (p + (a, 0)) - G p) = (fun p => G (p + (a, 0))) - G from rfl,
      iteratedFDeriv_sub_apply (f := fun p => G (p + (a, 0))) (g := G) ((hG.comp (contDiff_id.add contDiff_const)).contDiffAt.of_le hj')
        (hG.contDiffAt.of_le hj'), iteratedFDeriv_comp_add_right]
    exact (norm_sub_le _ _).trans (add_le_add (hM j hj _) (hM j hj _))
  have hc0 : ∀ p, ‖G p‖ ≤ M 0 := fun p => by simpa using hM 0 (Nat.zero_le _) p
  have hGcont : Continuous G := hG.continuous
  have heq : (fun y => vInt μ G (y + a) - vInt μ G y) = vInt μ Ga := by
    have h1 : (fun y => vInt μ G (y + a)) = vInt μ (fun p => G (p + (a, 0))) := by
      funext y; simp only [vInt, Prod.mk_add_mk, add_zero]
    rw [show (fun y => vInt μ G (y + a) - vInt μ G y) = (fun y => vInt μ G (y + a)) - vInt μ G from rfl,
      h1, vInt_sub μ (G := fun p => G (p + (a, 0))) (G' := G) (hGcont.comp (continuous_id.add continuous_const)) hGcont
        (M := M 0) (M' := M 0) (fun x v hv => by
          show G ((x, v) + (a, 0)) = 0
          rw [Prod.mk_add_mk, add_zero]; exact hs _ _ hv)
        (fun p => hc0 _) hs hc0]
    rfl
  have hVc : ContDiff ℝ n (vInt μ G) := (vInt_contDiff_bound μ n G Rv M hG hs hM).1
  rw [← iteratedFDeriv_shift_sub hVc a x, heq]
  have hLa : ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j Ga p‖ ≤
      (fun j => if j = n then L * ‖a‖ else M j + M j) j := fun j hj p => by
    by_cases hjn : j = n
    · subst hjn
      simp only [ite_true]
      rw [hGa, iteratedFDeriv_shift_sub hG]
      exact hL p a
    · simp only [hjn, ite_false]; exact hMa j hj p
  have := (vInt_contDiff_bound μ n Ga Rv _ hGac hsa hLa).2 n le_rfl x
  simpa using this

end KineticRiesz.Impl.LaneE.VInt
