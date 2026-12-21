module

public import KineticRiesz.Impl.LaneD.FivTideODE
public import KineticRiesz.Impl.LaneD.FivTideAcc
public import KineticRiesz.Impl.LaneG.FailFiv5VarFlow

/-!
# th:failure (iv), node Fiv5 5e-TIDE, step G3: integrating the half-difference variation at either endpoint
(source l.6615-6645; l.6598 "Reversal of time ... gives the other case")

For a first variation `v` along a collision-free motion `x` on `[-h, h]` with vanishing pair-`p₀p₁` half differences
at time `0`, and the acceleration comparison `‖A - g‖ ≤ M ‖u‖ + η` on `[-h, h]` (from `accel_pt`), the time-reflected
functions `u(t) = U(σt)`, `u'(t) = σU'(σt)` (`σ = ±1`) satisfy `tide_ode` on `[0, h]`. Output:
`‖σU'(σh) - ∫₀ʰ g(σt)‖ ≤ C_u ∫_{-h}^h t²M + ηh` and `‖U(σh) - ∫₀ʰ (h-t) g(σt)‖ ≤ h(...)`.
UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open Set Filter MeasureTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

theorem sigma_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem mapsTo_sigma_mul {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    MapsTo (fun t : ℝ => σ * t) (Icc 0 h) (Icc (-h) h) := by
  intro t ht
  rcases hσ with rfl | rfl
  · simp only [one_mul]; exact ⟨by linarith [ht.1, ht.2], ht.2⟩
  · simp only [neg_one_mul]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

/-- `∫₀ʰ f(σt) ≤ ∫_{-h}^h f` for `f ≥ 0` continuous on `[-h, h]`. -/
theorem integral_sigma_le {f : ℝ → ℝ} {h σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : 0 ≤ h)
    (hfc : ContinuousOn f (Icc (-h) h)) (hf0 : ∀ t ∈ Icc (-h) h, 0 ≤ f t) :
    ∫ t in (0 : ℝ)..h, f (σ * t) ≤ ∫ t in (-h)..h, f t := by
  have hfi : IntervalIntegrable f volume (-h) h :=
    hfc.intervalIntegrable_of_Icc (by linarith)
  have hae : 0 ≤ᵐ[volume.restrict (Ioc (-h) h)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hf0 t (Ioc_subset_Icc_self ht))
  rcases hσ with rfl | rfl
  · simp only [one_mul]
    exact intervalIntegral.integral_mono_interval (by linarith) hh le_rfl hae hfi
  · simp only [neg_one_mul]
    rw [intervalIntegral.integral_comp_neg (fun t => f t), neg_zero]
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) hh hae hfi

variable {d : ℕ}

theorem pairPosCLM_fderiv_odeField {N : ℕ} (lam : ℝ) {X : Config d N} (hX : NoCollision X) (V : Config d N)
    (p₀ p₁ : Fin N) : pairPosCLM p₀ p₁ (fderiv ℝ (odeField 0 lam) X V) = pairVelCLM p₀ p₁ V := by
  rw [pairPosCLM_apply, pairVelCLM_apply, fderiv_odeField_apply 0 lam hX V p₀,
    fderiv_odeField_apply 0 lam hX V p₁]

/-- **5e-TIDE G3**: the half-difference variation at the endpoint `σh`. -/
theorem tide_time {N : ℕ} {lam h Kb τ G η σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : 0 ≤ h) (hKb : 0 ≤ Kb)
    (hτ : 0 < τ) (hη : 0 ≤ η) (hG : 0 ≤ G) {x v : ℝ → Config d N} {p₀ p₁ : Fin N} {g : ℝ → Pos d}
    {M : ℝ → ℝ}
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t))
    (hv : ∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t)
    (hv0p : pairPosCLM p₀ p₁ (v 0) = 0) (hv0v : pairVelCLM p₀ p₁ (v 0) = 0)
    (hM0 : ∀ t ∈ Icc (-h) h, 0 ≤ M t) (hMc : ContinuousOn M (Icc (-h) h))
    (hMt : ∀ t ∈ Icc (-h) h, t ^ 2 * M t ≤ 1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hgc : ContinuousOn g (Icc (-h) h)) (hg : ∀ t ∈ Icc (-h) h, ‖g t‖ ≤ G)
    (ha : ∀ t ∈ Icc (-h) h, ‖pairVelCLM p₀ p₁ (fderiv ℝ (odeField 0 lam) (x t) (v t)) - g t‖ ≤
      M t * ‖pairPosCLM p₀ p₁ (v t)‖ + η) :
    ‖σ • pairVelCLM p₀ p₁ (v (σ * h)) - ∫ t in (0 : ℝ)..h, g (σ * t)‖ ≤
        2 * (G + η) * Real.exp (Kb / 2) * (∫ t in (-h)..h, t ^ 2 * M t) + η * h ∧
      ‖pairPosCLM p₀ p₁ (v (σ * h)) - ∫ t in (0 : ℝ)..h, (h - t) • g (σ * t)‖ ≤
        h * (2 * (G + η) * Real.exp (Kb / 2) * (∫ t in (-h)..h, t ^ 2 * M t) + η * h) := by
  have hmaps := mapsTo_sigma_mul (h := h) hσ
  have hss := sigma_sq hσ
  have hsq : ∀ t : ℝ, (σ * t) ^ 2 = t ^ 2 := fun t => by
    rw [mul_pow, show σ ^ 2 = σ * σ by ring, hss, one_mul]
  have hσc : ContinuousOn (fun t : ℝ => σ * t) (Icc 0 h) := (continuous_const.mul continuous_id).continuousOn
  set u : ℝ → Pos d := fun t => pairPosCLM p₀ p₁ (v (σ * t)) with hu
  set u' : ℝ → Pos d := fun t => σ • pairVelCLM p₀ p₁ (v (σ * t)) with hu'
  set a : ℝ → Pos d := fun t => pairVelCLM p₀ p₁ (fderiv ℝ (odeField 0 lam) (x (σ * t)) (v (σ * t))) with ha'
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => σ * t) σ t := fun t => by
    simpa using (hasDerivAt_id t).const_mul σ
  have hU : ∀ t ∈ Icc 0 h, HasDerivWithinAt u (u' t) (Icc 0 h) t := by
    intro t ht
    have hs := hmaps ht
    have h1 : HasDerivWithinAt (fun s => pairPosCLM p₀ p₁ (v s))
        (pairVelCLM p₀ p₁ (v (σ * t))) (Icc (-h) h) (σ * t) := by
      have := (pairPosCLM p₀ p₁).hasFDerivAt.comp_hasDerivWithinAt (σ * t) (hv (σ * t) hs)
      rwa [pairPosCLM_fderiv_odeField lam (hxNC _ hs)] at this
    exact h1.scomp t (hlin t).hasDerivWithinAt hmaps
  have hU' : ∀ t ∈ Icc 0 h, HasDerivWithinAt u' (a t) (Icc 0 h) t := by
    intro t ht
    have hs := hmaps ht
    have h1 : HasDerivWithinAt (fun s => pairVelCLM p₀ p₁ (v s))
        (pairVelCLM p₀ p₁ (fderiv ℝ (odeField 0 lam) (x (σ * t)) (v (σ * t)))) (Icc (-h) h) (σ * t) :=
      (pairVelCLM p₀ p₁).hasFDerivAt.comp_hasDerivWithinAt (σ * t) (hv (σ * t) hs)
    have h2 : HasDerivWithinAt u' (σ • σ • a t) (Icc 0 h) t :=
      (h1.scomp t (hlin t).hasDerivWithinAt hmaps).const_smul σ
    rwa [smul_smul, hss, one_smul] at h2
  have hu0 : u 0 = 0 := by simp only [hu, mul_zero]; exact hv0p
  have hu'0 : u' 0 = 0 := by simp only [hu', mul_zero]; rw [hv0v, smul_zero]
  have hM0' : ∀ t ∈ Icc 0 h, 0 ≤ M (σ * t) := fun t ht => hM0 _ (hmaps ht)
  have hMc' : ContinuousOn (fun t => M (σ * t)) (Icc 0 h) := hMc.comp hσc hmaps
  have hMt' : ∀ t ∈ Icc 0 h, t ^ 2 * M (σ * t) ≤ 1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 := by
    intro t ht
    have := hMt _ (hmaps ht)
    rwa [hsq] at this
  have hgc' : ContinuousOn (fun t => g (σ * t)) (Icc 0 h) := hgc.comp hσc hmaps
  have hg' : ∀ t ∈ Icc 0 h, ‖g (σ * t)‖ ≤ G := fun t ht => hg _ (hmaps ht)
  have ha2 : ∀ t ∈ Icc 0 h, ‖a t - g (σ * t)‖ ≤ M (σ * t) * ‖u t‖ + η := fun t ht => ha _ (hmaps ht)
  obtain ⟨-, h2, h3⟩ := tide_ode hh hKb hτ hη hG hU hU' hu0 hu'0 hM0' hMc' hMt' hgc' hg' ha2
  have hint : ∫ t in (0 : ℝ)..h, t ^ 2 * M (σ * t) ≤ ∫ t in (-h)..h, t ^ 2 * M t := by
    have e : (fun t => t ^ 2 * M (σ * t)) = fun t => (fun s => s ^ 2 * M s) (σ * t) := by
      funext t; simp only [hsq]
    rw [e]
    refine integral_sigma_le hσ hh ((continuousOn_id.pow 2).mul hMc) (fun t ht => ?_)
    exact mul_nonneg (sq_nonneg t) (hM0 t ht)
  have hC0 : 0 ≤ 2 * (G + η) * Real.exp (Kb / 2) := by positivity
  have hb := mul_le_mul_of_nonneg_left hint hC0
  refine ⟨h2.trans (by linarith), h3.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hh

end KineticRiesz.Impl.LaneD.Fiv5
