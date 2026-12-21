module

public import KineticRiesz.Impl.LaneA.ThClassRestrict
public import KineticRiesz.Impl.LaneA.ThClassFourier
public import KineticRiesz.Impl.LaneA.ThClassCauchy

/-!
# th:class TC-17a layer 6 (author A): the angular Taylor coefficient `ψ` and its strip estimates

`psiM s q hq x x' j v ζ = D^j 𝔊 (ζ, 0) v` (complex iterated derivative in all variables, applied to fixed
directions `v`). For real `α` with `x - O_α x' ≠ 0` this is the complexified Taylor coefficient of eq:strip.
- `psiM_periodic`: `2π`-periodic in each complex angle (from `cG_periodic`);
- `psiM_differentiableAt`: holomorphic wherever `𝔊` is smooth at `(ζ, 0)`;
- `psiM_strip`: on the strip `|Im ζ_ℓ| ≤ ρ` (other angles real), `𝔊` is smooth at `(ζ,0)` and
  `‖ψ‖ ≤ 2^{(s+4)/2} ‖x - O_α x'‖^{-(s+1)} (j/ρ)^j ∏‖v_i‖` (Cauchy on the polydisc of radius `ρ`);
- `norm_integral_cos_le`, `norm_integral_sin_le`: the cosine and sine coefficients obey the bound of
  `norm_fourier_box_le` (contour shift with `k` and `-k`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex

namespace KineticRiesz.Impl.LaneA.ThClassStrip

open KineticRiesz

variable {d : ℕ}

/-- The complexified angular Taylor coefficient `ζ ↦ D^j 𝔊 (ζ, 0) v`. -/
noncomputable def psiM (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ)
    (v : Fin j → (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) (ζ : Fin q → ℂ) : Fin d → ℂ :=
  iteratedFDeriv ℂ j (cG s q hq x x') (ζ, 0) v

theorem update_add_eq_add_single {n : ℕ} (ζ : Fin n → ℂ) (l : Fin n) (t : ℂ) :
    Function.update ζ l (ζ l + t) = ζ + Pi.single l t := by
  funext i
  rcases eq_or_ne i l with rfl | h
  · simp
  · simp [h]

theorem psiM_periodic (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ)
    (v : Fin j → (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) (z : Fin q → ℂ) (l : Fin q) :
    psiM s q hq x x' j v (Function.update z l (z l + 2 * Real.pi)) = psiM s q hq x x' j v z := by
  set e : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) := (Pi.single l ((2 * Real.pi : ℝ) : ℂ), 0) with he
  have hfun : (fun w => cG s q hq x x' (w + e)) = cG s q hq x x' := by
    funext w
    have : w + e = (Function.update w.1 l (w.1 l + 2 * Real.pi), w.2) := by
      rw [update_add_eq_add_single, he]; refine Prod.ext ?_ ?_ <;> simp
    rw [this, cG_periodic]
  unfold psiM
  have hpt : (Function.update z l (z l + 2 * Real.pi), (0 : (Fin d → ℂ) × (Fin d → ℂ))) =
      (z, (0 : (Fin d → ℂ) × (Fin d → ℂ))) + e := by
    rw [update_add_eq_add_single, he]; push_cast; simp
  rw [hpt, ← iteratedFDeriv_comp_add_right, hfun]

theorem psiM_differentiableAt (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : ℕ)
    (v : Fin j → (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) (ζ : Fin q → ℂ)
    (h : ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq x x') (ζ, 0)) :
    DifferentiableAt ℂ (psiM s q hq x x' j v) ζ := by
  have h1 : DifferentiableAt ℂ (iteratedFDeriv ℂ j (cG s q hq x x')) (ζ, 0) :=
    h.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)
  have h2 : DifferentiableAt ℂ (fun ζ : Fin q → ℂ => (ζ, (0 : (Fin d → ℂ) × (Fin d → ℂ)))) ζ :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have h3 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin j => (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)))
    (Fin d → ℂ) v).differentiableAt.comp ζ (h1.comp ζ h2)
  exact h3

theorem norm_cshift_sub_le {n : ℕ} (α : Fin n → ℝ) (l : Fin n) (c : ℝ) :
    ‖cshift α l c - fun j => (α j : ℂ)‖ ≤ |c| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg c)).2 fun i => ?_
  rcases eq_or_ne i l with rfl | h
  · simp [cshift]
  · simp [cshift, Function.update_of_ne h]

/-- Strip estimate: smoothness of `𝔊` at `(cshift α ℓ c, 0)` and the Cauchy bound for `ψ` there. -/
theorem psiM_strip (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ)
    (hp : x - planeRotation q hq α x' ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 2 * ρ ≤ 1)
    (hρp : 2 * ρ * (8 * ‖x'‖ + 11) ≤ ‖x - planeRotation q hq α x'‖ / (8 * d))
    (l : Fin q) {c : ℝ} (hc : |c| ≤ ρ) (j : ℕ) (v : Fin j → (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) :
    ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq x x') (cshift α l c, 0) ∧
      ‖psiM s q hq x x' j v (cshift α l c)‖ ≤
        2 ^ ((s + 4) / 2) * ‖x - planeRotation q hq α x'‖ ^ (-(s + 1)) * ((j : ℝ) / ρ) ^ j *
          ∏ i, ‖v i‖ := by
  have hball : ∀ ξ ∈ Metric.closedBall ((cshift α l c, 0) : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) ρ,
      ‖ξ - ((fun j => (α j : ℂ)), 0)‖ ≤ 2 * ρ := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_eq_norm] at hξ
    have e : ξ - ((fun j => (α j : ℂ)), 0) = (ξ - (cshift α l c, 0)) +
        ((cshift α l c - fun j => (α j : ℂ)), (0 : (Fin d → ℂ) × (Fin d → ℂ))) := by
      ext <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(((cshift α l c - fun j => (α j : ℂ)), (0 : (Fin d → ℂ) × (Fin d → ℂ))) :
        (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)))‖ ≤ ρ := by
      rw [Prod.norm_def, norm_zero]
      exact max_le ((norm_cshift_sub_le α l c).trans hc) hρ.le
    linarith
  have hpd := fun ξ (hξ : ξ ∈ Metric.closedBall ((cshift α l c, 0) :
      (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) ρ) =>
    cG_polydisc s hs q hq x x' α hp hρ1 hρp ξ (hball ξ hξ)
  have hcen : ((cshift α l c, 0) : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) ∈
      Metric.closedBall ((cshift α l c, 0) : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) ρ :=
    Metric.mem_closedBall_self hρ.le
  refine ⟨(hpd _ hcen).1, ?_⟩
  have hC := norm_iteratedFDeriv_le_of_closedBall j _ ρ hρ (fun ξ hξ => (hpd ξ hξ).1)
    (fun ξ hξ => (hpd ξ hξ).2)
  unfold psiM
  refine ((iteratedFDeriv ℂ j (cG s q hq x x') (cshift α l c, 0)).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_right hC (Finset.prod_nonneg fun i _ => norm_nonneg _)

variable {m : ℕ}

theorem trig_cos_smul (θ : ℝ) (w : Fin d → ℂ) :
    Real.cos θ • w = (1 / 2 : ℂ) • (Complex.exp (-(θ : ℂ) * I) • w + Complex.exp ((θ : ℂ) * I) • w) := by
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

theorem trig_sin_smul (θ : ℝ) (w : Fin d → ℂ) :
    Real.sin θ • w = (I / 2 : ℂ) • (Complex.exp (-(θ : ℂ) * I) • w - Complex.exp ((θ : ℂ) * I) • w) := by
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  linear_combination (Complex.sin (θ : ℂ) * w i) * I_sq

/-- Both Fourier exponentials `e^{∓ikα}` obey the contour bound. -/
theorem norm_fourier_pm_le (l : Fin (m + 1)) (k : Fin (m + 1) → ℤ) {η : ℝ} (hη : 0 ≤ η)
    {ψ : (Fin (m + 1) → ℂ) → (Fin d → ℂ)} {G : (Fin (m + 1) → ℝ) → ℝ}
    (hdiff : ∀ (α : Fin (m + 1) → ℝ) (c : ℝ), |c| ≤ η → DifferentiableAt ℂ ψ (cshift α l c))
    (hper : ∀ z : Fin (m + 1) → ℂ, ψ (Function.update z l (z l + 2 * Real.pi)) = ψ z)
    (hGc : ContinuousOn G (tbox (m + 1)))
    (hbound : ∀ α ∈ tbox (m + 1), ∀ c : ℝ, |c| ≤ η → ‖ψ (cshift α l c)‖ ≤ G α) :
    ‖∫ α in tbox (m + 1), Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • ψ (fun j => (α j : ℂ))‖ ≤
        Real.exp (-(η * |(k l : ℝ)|)) * ∫ α in tbox (m + 1), G α ∧
    ‖∫ α in tbox (m + 1), Complex.exp (((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • ψ (fun j => (α j : ℂ))‖ ≤
        Real.exp (-(η * |(k l : ℝ)|)) * ∫ α in tbox (m + 1), G α := by
  refine ⟨norm_fourier_box_le l k hη hdiff hper hGc hbound, ?_⟩
  have h := norm_fourier_box_le l (-k) hη hdiff hper hGc hbound
  have hk : |(((-k) l : ℤ) : ℝ)| = |(k l : ℝ)| := by simp
  have hint : ∀ α : Fin (m + 1) → ℝ, Complex.exp (-((∑ j, (((-k) j : ℤ) : ℝ) * α j : ℝ) : ℂ) * I) =
      Complex.exp (((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) := by
    intro α
    congr 1
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg, neg_neg]
  rw [hk] at h
  simpa only [hint] using h

theorem continuous_psi_real {ψ : (Fin (m + 1) → ℂ) → (Fin d → ℂ)} (l : Fin (m + 1))
    (hdiff : ∀ α : Fin (m + 1) → ℝ, DifferentiableAt ℂ ψ (cshift α l 0)) :
    Continuous fun α : Fin (m + 1) → ℝ => ψ (fun j => (α j : ℂ)) := by
  have hcof : Continuous fun α : Fin (m + 1) → ℝ => fun j => (α j : ℂ) :=
    continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)
  refine continuous_iff_continuousAt.2 fun α => ?_
  have := (hdiff α).continuousAt
  rw [cshift_zero] at this
  exact this.comp hcof.continuousAt

/-- The cosine and sine coefficients obey the contour bound. -/
theorem norm_integral_cos_sin_le (l : Fin (m + 1)) (k : Fin (m + 1) → ℤ) {η : ℝ} (hη : 0 ≤ η)
    {ψ : (Fin (m + 1) → ℂ) → (Fin d → ℂ)} {G : (Fin (m + 1) → ℝ) → ℝ}
    (hdiff : ∀ (α : Fin (m + 1) → ℝ) (c : ℝ), |c| ≤ η → DifferentiableAt ℂ ψ (cshift α l c))
    (hper : ∀ z : Fin (m + 1) → ℂ, ψ (Function.update z l (z l + 2 * Real.pi)) = ψ z)
    (hGc : ContinuousOn G (tbox (m + 1)))
    (hbound : ∀ α ∈ tbox (m + 1), ∀ c : ℝ, |c| ≤ η → ‖ψ (cshift α l c)‖ ≤ G α) :
    ‖∫ α in tbox (m + 1), Real.cos (∑ j, (k j : ℝ) * α j) • ψ (fun j => (α j : ℂ))‖ ≤
        Real.exp (-(η * |(k l : ℝ)|)) * ∫ α in tbox (m + 1), G α ∧
    ‖∫ α in tbox (m + 1), Real.sin (∑ j, (k j : ℝ) * α j) • ψ (fun j => (α j : ℂ))‖ ≤
        Real.exp (-(η * |(k l : ℝ)|)) * ∫ α in tbox (m + 1), G α := by
  obtain ⟨h1, h2⟩ := norm_fourier_pm_le l k hη hdiff hper hGc hbound
  set E := Real.exp (-(η * |(k l : ℝ)|)) * ∫ α in tbox (m + 1), G α
  have hbox : IsCompact (tbox (m + 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hψc := continuous_psi_real l (fun α => hdiff α 0 (by simpa using hη))
  have hi : ∀ σ : ℂ, IntegrableOn (fun α : Fin (m + 1) → ℝ =>
      Complex.exp (σ * ((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • ψ (fun j => (α j : ℂ))) (tbox (m + 1)) := by
    intro σ
    refine (Continuous.continuousOn ?_).integrableOn_compact hbox
    refine Continuous.smul (M := ℂ) ?_ hψc
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)))).mul continuous_const)
  have hi1 := hi (-1)
  have hi2 := hi 1
  simp only [neg_one_mul, one_mul] at hi1 hi2
  constructor
  · simp_rw [trig_cos_smul]
    rw [MeasureTheory.integral_smul, integral_add hi1 hi2, norm_smul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [this]
    linarith [norm_add_le (∫ α in tbox (m + 1), Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) •
      ψ (fun j => (α j : ℂ))) (∫ α in tbox (m + 1), Complex.exp (((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) •
      ψ (fun j => (α j : ℂ)))]
  · simp_rw [trig_sin_smul]
    rw [MeasureTheory.integral_smul, integral_sub hi1 hi2, norm_smul]
    have : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [this]
    linarith [norm_sub_le (∫ α in tbox (m + 1), Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) •
      ψ (fun j => (α j : ℂ))) (∫ α in tbox (m + 1), Complex.exp (((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) •
      ψ (fun j => (α j : ℂ)))]

end KineticRiesz.Impl.LaneA.ThClassStrip
