module

public import KineticRiesz.Impl.LaneA.ThClassStrip
public import KineticRiesz.Impl.LaneA.ThClassSelf
public import KineticRiesz.Impl.LaneA.ThClassSubmult
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# th:class TC-18b/c layer 2a (author A): the between-grid Taylor expansion (source l.4645-4650)

For `F_α(u,v) = K_s(x - O_α x' + u - O_α v)` and `B_j(α) = D^j F_α(0)` (the `B` of TC-17a, eq:strip):
- `hasSum_taylor`: `F_α(w) = ∑_j (j!)⁻¹ B_j(α)(w,…,w)` for `‖w‖ < r` with the polydisc radius `r` of
  `cG_polydisc` (one-variable complex Taylor series along `t ↦ 𝔊((ια,0) + t·w)`);
- `continuous_Bm`, `Bm_periodic`: `α ↦ B_j(α)` is continuous (operator norm) and `2π`-periodic;
- `Bsc j σ e α = (B_j(α)(E_σ))_e`, the scalar coefficients on the basis `E` of `Pos d × Pos d`, with
  `abs_coeff_Bsc_le`: their cosine/sine coefficients are bounded by those of `B_j` (the TC-17a quantity).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex

namespace KineticRiesz.Impl.LaneA.ThClassTaylor

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassStrip KineticRiesz.Impl.LaneA.ThClassSubmult

variable {d : ℕ}

/-- `F_α(u,v) = K_s(x - O_α x' + u - O_α v)`. -/
noncomputable def Fr (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) (uv : Pos d × Pos d) :
    Pos d :=
  rieszForce s (x - planeRotation q hq α x' + uv.1 - planeRotation q hq α uv.2)

/-- `B_j(α) = D^j F_α(0)` (the `B` of TC-17a). -/
noncomputable def Bm (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ) (α : Fin q → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d × Pos d) (Pos d) :=
  iteratedFDeriv ℝ j (Fr s q hq x x' α) 0

/-! ### 1. Taylor series along a complex line -/

theorem iteratedDeriv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : E → F) (a W : E) (n : ℕ) (hf : ContDiffAt ℂ (n : ℕ∞) f a) :
    iteratedDeriv n (fun t : ℂ => f (a + t • W)) 0 = iteratedFDeriv ℂ n f a (fun _ => W) := by
  set f₁ : E → F := fun w => f (a + w) with hf₁
  have hf₁0 : ContDiffAt ℂ (n : ℕ∞) f₁ 0 :=
    (show ContDiffAt ℂ (n : ℕ∞) f (a + 0) by rwa [add_zero]).comp (0 : E)
      (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hUo, h0U, hUc⟩ : ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ ContDiffOn ℂ (n : ℕ∞) f₁ U := by
    refine ⟨{w | ContDiffAt ℂ (n : ℕ∞) f₁ w}, ?_, hf₁0, fun w hw =>
      (show ContDiffAt ℂ (n : ℕ∞) f₁ w from hw).contDiffWithinAt⟩
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    exact (ContDiffAt.eventually hw (by simp))
  set L : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) W with hL
  have hLt : ∀ t, L t = t • W := fun t => by simp [hL]
  have e : (fun t : ℂ => f (a + t • W)) = f₁ ∘ L := by
    funext t; simp only [Function.comp_apply, hf₁, hLt]
  have hU' : IsOpen ((L : ℂ → E) ⁻¹' U) := hUo.preimage L.continuous
  have h0U' : (0 : ℂ) ∈ (L : ℂ → E) ⁻¹' U := by
    simp only [Set.mem_preimage, map_zero]; exact h0U
  have s2 : iteratedFDeriv ℂ n (f₁ ∘ L) 0 = (iteratedFDeriv ℂ n f₁ 0).compContinuousLinearMap fun _ => L := by
    rw [← iteratedFDerivWithin_of_isOpen n hU' h0U']
    rw [L.iteratedFDerivWithin_comp_right hUc hUo.uniqueDiffOn hU'.uniqueDiffOn
      (by rw [map_zero]; exact h0U) le_rfl]
    rw [map_zero, iteratedFDerivWithin_of_isOpen n hUo h0U]
  have s3 : iteratedFDeriv ℂ n f₁ 0 = iteratedFDeriv ℂ n f (a + 0) := iteratedFDeriv_comp_add_left n a 0
  rw [iteratedDeriv_eq_iteratedFDeriv, e, s2, ContinuousMultilinearMap.compContinuousLinearMap_apply, s3,
    add_zero]
  simp only [hLt, one_smul]

theorem reL_complex_smul (c : ℝ) (v : Fin d → ℂ) : reL ((c : ℂ) • v) = c • reL v := by
  rw [Complex.coe_smul, map_smul]

/-- Taylor expansion of `F_α` on the polydisc of `cG_polydisc` (source l.4645-4650). -/
theorem hasSum_taylor (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ)
    (hp : x - planeRotation q hq α x' ≠ 0) {r : ℝ} (hr1 : r ≤ 1)
    (hr : r * (8 * ‖x'‖ + 11) ≤ ‖x - planeRotation q hq α x'‖ / (8 * d))
    (w : Pos d × Pos d) (hw : ‖w‖ < r) :
    HasSum (fun n => ((n.factorial : ℝ))⁻¹ • Bm s q hq x x' n α (fun _ => w)) (Fr s q hq x x' α w) := by
  set a : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) := ((fun l => (α l : ℂ)), 0) with ha
  set W := embL q w with hW
  have hWn : ‖W‖ ≤ ‖w‖ := norm_embL_le q w
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hw
  set μ : ℝ := max ‖w‖ (r / 2) with hμ
  have hμ0 : 0 < μ := lt_max_of_lt_right (by linarith)
  have hμr : μ < r := max_lt hw (by linarith)
  set R : ℝ := r / μ with hR
  have hR1 : 1 < R := (one_lt_div hμ0).2 hμr
  set φ : ℂ → (Fin d → ℂ) := fun t => cG s q hq x x' (a + t • W) with hφ
  have hdiff : DifferentiableOn ℂ φ (Metric.ball 0 R) := by
    intro t ht
    have htR : ‖t‖ < R := by simpa using ht
    have hnear : ‖(a + t • W) - a‖ ≤ r := by
      rw [add_sub_cancel_left, norm_smul]
      calc ‖t‖ * ‖W‖ ≤ R * μ :=
            mul_le_mul htR.le (hWn.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        _ = r := div_mul_cancel₀ r hμ0.ne'
    have h := (cG_polydisc s hs q hq x x' α hp hr1 hr (a + t • W) hnear).1
    exact ((h.differentiableAt (by simp)).comp t
      ((differentiableAt_const _).add (differentiableAt_id.smul_const W))).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR1
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff h1
  have hca : ∀ n : ℕ, ContDiffAt ℂ (n : ℕ∞) (cG s q hq x x') a := fun n =>
    ((cG_polydisc s hs q hq x x' α hp hr1 hr a (by rw [sub_self, norm_zero]; exact hr0.le)).1).of_le
      (by exact_mod_cast le_top)
  have hT' := hT.mapL (reL : (Fin d → ℂ) →L[ℝ] Pos d)
  have hlim : reL (φ 1) = Fr s q hq x x' α w := by
    have : a + (1 : ℂ) • W = ((fun l => (α l : ℂ)), (cι w.1, cι w.2)) := by
      rw [one_smul, hW, embL_apply, ha]; simp
    simp only [hφ, this, cG_real, reL_cι, Fr]
  rw [hlim] at hT'
  convert hT' using 1
  funext n
  simp only [sub_zero, one_pow, one_smul]
  rw [iteratedDeriv_line _ a W n (hca n)]
  rw [show ((n.factorial : ℂ))⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, reL_complex_smul]
  congr 1
  exact iteratedFDeriv_real_eq s hs q hq x x' α hp n (fun _ => w)

/-! ### 2. Continuity and periodicity of `α ↦ B_j(α)` -/

theorem Bm_eq (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ) (α : Fin q → ℝ)
    (hp : x - planeRotation q hq α x' ≠ 0) :
    Bm s q hq x x' j α = (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => embL q))
      ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin j => (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) (Fin d → ℂ) (Pos d) reL)
        ((iteratedFDeriv ℂ j (cG s q hq x x') ((fun l => (α l : ℂ)), 0)).restrictScalars ℝ)) := by
  refine ContinuousMultilinearMap.ext fun m => ?_
  exact iteratedFDeriv_real_eq s hs q hq x x' α hp j m

theorem continuous_Bm (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (hp : ∀ α, x - planeRotation q hq α x' ≠ 0) (j : ℕ) :
    Continuous (Bm s q hq x x' j) := by
  have hfun : Bm s q hq x x' j = fun α => (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => embL q))
      ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin j => (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) (Fin d → ℂ) (Pos d) reL)
        ((iteratedFDeriv ℂ j (cG s q hq x x') ((fun l => (α l : ℂ)), 0)).restrictScalars ℝ)) :=
    funext fun α => Bm_eq s hs q hq x x' j α (hp α)
  rw [hfun]
  have hD : Continuous fun α : Fin q → ℝ =>
      iteratedFDeriv ℂ j (cG s q hq x x') ((fun l => (α l : ℂ)), (0 : (Fin d → ℂ) × (Fin d → ℂ))) := by
    have hemb : Continuous fun α : Fin q → ℝ =>
        ((fun l => (α l : ℂ)), (0 : (Fin d → ℂ) × (Fin d → ℂ))) :=
      (continuous_pi fun l => continuous_ofReal.comp (continuous_apply l)).prodMk continuous_const
    refine continuous_iff_continuousAt.2 fun α => ?_
    have hca : ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq x x') ((fun l => (α l : ℂ)), 0) :=
      (cG_polydisc s hs q hq x x' α (hp α) (r := 0) (by norm_num) (by rw [zero_mul]; positivity) _
        (by simp)).1
    have h1 := (hca.differentiableAt_iteratedFDeriv (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j)).continuousAt
    exact ContinuousAt.comp (g := iteratedFDeriv ℂ j (cG s q hq x x'))
      (f := fun α' : Fin q → ℝ => ((fun l => (α' l : ℂ)), (0 : (Fin d → ℂ) × (Fin d → ℂ)))) (x := α)
      h1 hemb.continuousAt
  exact (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
    (ContinuousMultilinearMap.continuous_restrictScalars.comp hD))

theorem Fr_periodic (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) (l : Fin q) :
    Fr s q hq x x' (Function.update α l (α l + 2 * Real.pi)) = Fr s q hq x x' α := by
  have hrot : planeRotation q hq (Function.update α l (α l + 2 * Real.pi)) = planeRotation q hq α := by
    refine KineticRiesz.Impl.LaneA.ThClass.planeRotation_congr q hq (fun l' => ?_) (fun l' => ?_)
    · rcases eq_or_ne l' l with rfl | h
      · simp [Real.cos_add_two_pi]
      · simp [Function.update_of_ne h]
    · rcases eq_or_ne l' l with rfl | h
      · simp [Real.sin_add_two_pi]
      · simp [Function.update_of_ne h]
  funext uv
  simp only [Fr, hrot]

theorem Bm_periodic (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ) (α : Fin q → ℝ) (l : Fin q) :
    Bm s q hq x x' j (Function.update α l (α l + 2 * Real.pi)) = Bm s q hq x x' j α := by
  simp only [Bm, Fr_periodic]

theorem Bm_zero_apply (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ)
    (m : Fin 0 → Pos d × Pos d) : Bm s q hq x x' 0 α m = rieszForce s (x - planeRotation q hq α x') := by
  have h0 : planeRotation q hq α 0 = 0 := by
    ext i; simp only [planeRotation, PiLp.toLp_apply, WithLp.ofLp_zero, Pi.zero_apply]; split_ifs <;> simp
  rw [Bm, iteratedFDeriv_zero_apply]
  simp [Fr, h0]

/-! ### 3. Scalar coefficients on the basis of `Pos d × Pos d` -/

/-- Basis of `Pos d × Pos d`: `inl c ↦ (e_c, 0)`, `inr c ↦ (0, e_c)`. -/
noncomputable def Eb : Fin d ⊕ Fin d → Pos d × Pos d :=
  Sum.elim (fun c => (eb c, 0)) (fun c => (0, eb c))

theorem norm_Eb (σ : Fin d ⊕ Fin d) : ‖Eb σ‖ = 1 := by
  rcases σ with c | c <;> simp [Eb, Prod.norm_def, norm_eb]

/-- Scalar coefficient `(B_j(α)(E_σ))_e`. -/
noncomputable def Bsc (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ) (σ : Fin j → Fin d ⊕ Fin d)
    (e : Fin d) (α : Fin q → ℝ) : ℝ :=
  (Bm s q hq x x' j α (fun t => Eb (σ t))).ofLp e

/-- Evaluation at `E_σ`, coordinate `e`, as a continuous linear map. -/
noncomputable def evL (j : ℕ) (σ : Fin j → Fin d ⊕ Fin d) (e : Fin d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d × Pos d) (Pos d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj e : Pos d →L[ℝ] ℝ).comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Pos d × Pos d) (Pos d) (fun t => Eb (σ t)))

theorem evL_apply (j : ℕ) (σ : Fin j → Fin d ⊕ Fin d) (e : Fin d)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d × Pos d) (Pos d)) :
    evL j σ e T = (T (fun t => Eb (σ t))).ofLp e := rfl

theorem abs_evL_le (j : ℕ) (σ : Fin j → Fin d ⊕ Fin d) (e : Fin d)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d × Pos d) (Pos d)) : |evL j σ e T| ≤ ‖T‖ := by
  rw [evL_apply, ← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (T (fun t => Eb (σ t))) e).trans ((T.le_opNorm _).trans (le_of_eq ?_))
  simp [norm_Eb]

theorem continuous_Bsc (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (hp : ∀ α, x - planeRotation q hq α x' ≠ 0) (j : ℕ) (σ : Fin j → Fin d ⊕ Fin d) (e : Fin d) :
    Continuous (Bsc s q hq x x' j σ e) :=
  (evL j σ e).continuous.comp (continuous_Bm s hs q hq x x' hp j)

theorem Bsc_periodic (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ) (σ : Fin j → Fin d ⊕ Fin d)
    (e : Fin d) (α : Fin q → ℝ) (l : Fin q) :
    Bsc s q hq x x' j σ e (Function.update α l (α l + 2 * Real.pi)) = Bsc s q hq x x' j σ e α := by
  simp only [Bsc, Bm_periodic]

/-- The scalar cosine/sine coefficients are bounded by the norms of the multilinear ones (TC-17a's quantity). -/
theorem abs_coeff_Bsc_le (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (hp : ∀ α, x - planeRotation q hq α x' ≠ 0) (j : ℕ) (σ : Fin j → Fin d ⊕ Fin d) (e : Fin d)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (k : Fin q → ℤ) :
    |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
        wt (∑ l, (k l : ℝ) * α l) * Bsc s q hq x x' j σ e α| ≤
      ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
        wt (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' j α‖ := by
  set box := Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)) with hbox
  have hθc : Continuous fun α : Fin q → ℝ => ∑ l, (k l : ℝ) * α l :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hcont : Continuous fun α => wt (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' j α :=
    (hwt.comp hθc).smul (continuous_Bm s hs q hq x x' hp j)
  have hint : Integrable (fun α => wt (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' j α) (volume.restrict box) :=
    hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcomm : ∫ α in box, wt (∑ l, (k l : ℝ) * α l) * Bsc s q hq x x' j σ e α =
      evL j σ e (∫ α in box, wt (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' j α) := by
    rw [← (evL j σ e).integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    simp only [map_smul, smul_eq_mul, evL_apply, Bsc]
  rw [hcomm, ← smul_eq_mul, ← map_smul]
  exact abs_evL_le j σ e _

end KineticRiesz.Impl.LaneA.ThClassTaylor
