module

public import KineticRiesz.Impl.LaneA.ThClassStabCore

/-!
# th:class TC-19 layer 6c-2 (author A): the stability argument at one `N` (source l.4823-4865)

`yA/wA` are the deformations of a solution `Zc` of eq:ode against the representatives `Ξ`. Pieces:
`stabA_zero_le` (eq:noise gives `𝒜(0) ≤ 3 n^R n e^{-n^θ}`, l.4851), `integral_rate_le` (the rate integral with
`Λ` clamped by `projIcc`, P58-2), `apriori_sol` (`𝒜 ≤ B` on `[0,b]` for a solution on `[0,b]`, via `apriori_bound`
with barrier `ε·thr`), `pointwise_of_small` (proximity, cross-grid and within-grid bounds from `𝒜 ≤ B`, l.4853-4865),
`mem_sepSet_of` (the uniform separation set used for continuation).
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClassWithinGrid
  KineticRiesz.Impl.LaneA.ThClassSubmult

variable {d q : ℕ}

theorem stabA_zero_le (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ} {nR ε C₀ θ : ℝ}
    (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Ξ : ℝ → Fin ng → Phase d)
    (yw : ((i : Fin ng) → GridIdx (sd i) → Pos d) × ((i : Fin ng) → GridIdx (sd i) → Pos d))
    (h0 : Zc 0 = arrayMap hq (Ξ 0, yw)) (hN : NoiseOK θ yw.1 yw.2)
    (hnR : 1 ≤ nR) (hε1 : ε ≤ 1) :
    stabA nR ε C₀ (yA hq Zc Ξ) (wA hq Zc Ξ) 0 ≤ 3 * nR * ng * Real.exp (-(ng : ℝ) ^ θ) := by
  have hy : yA hq Zc Ξ 0 = yw.1 := by
    funext i α
    simp only [yA, h0, arrayMap, phaseRotation, rot_neg_rot, add_sub_cancel_left]
  have hw : wA hq Zc Ξ 0 = yw.2 := by
    funext i α
    simp only [wA, h0, arrayMap, phaseRotation, rot_neg_rot, add_sub_cancel_left]
  have hi : ∀ i, anorm 1 1 (yw.1 i) + anorm 1 0 (yw.2 i) ≤ Real.exp (-(ng : ℝ) ^ θ) := by
    intro i
    refine le_trans (le_of_eq ?_) (hN i)
    simp only [anorm, one_mul, pow_one, pow_zero, mul_one, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ i, nR * anorm 1 0 (yw.1 i) + ε * anorm 1 1 (yw.1 i) + anorm 1 0 (yw.2 i) ≤
      3 * nR * Real.exp (-(ng : ℝ) ^ θ) := by
    intro i
    have a0 := anorm_mono (1 : ℝ) (Nat.zero_le 1) (yw.1 i)
    have n1 := anorm_nonneg (1 : ℝ) 1 (yw.1 i)
    have n2 := anorm_nonneg (1 : ℝ) 0 (yw.2 i)
    have hx := hi i
    have e1 : ε * anorm 1 1 (yw.1 i) ≤ nR * anorm 1 1 (yw.1 i) :=
      mul_le_mul_of_nonneg_right (hε1.trans hnR) n1
    have e2 : nR * anorm 1 0 (yw.1 i) ≤ nR * anorm 1 1 (yw.1 i) :=
      mul_le_mul_of_nonneg_left a0 (by linarith)
    have e3 : anorm 1 0 (yw.2 i) ≤ nR * anorm 1 0 (yw.2 i) := by nlinarith
    have e4 : nR * (anorm 1 1 (yw.1 i) + anorm 1 0 (yw.2 i)) ≤ nR * Real.exp (-(ng : ℝ) ^ θ) :=
      mul_le_mul_of_nonneg_left hx (by linarith)
    nlinarith
  unfold stabA
  rw [hy, hw, mul_zero, sub_zero]
  calc ∑ i, (nR * anorm 1 0 (yw.1 i) + ε * anorm 1 1 (yw.1 i) + anorm 1 0 (yw.2 i))
      ≤ ∑ _i : Fin ng, 3 * nR * Real.exp (-(ng : ℝ) ^ θ) := Finset.sum_le_sum fun i _ => hterm i
    _ = 3 * nR * ng * Real.exp (-(ng : ℝ) ^ θ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem integral_rate_le {Λ : ℝ → ℝ} {T nR ε C C₀ L : ℝ} (hT : 0 ≤ T) (hΛ : ContinuousOn Λ (Icc 0 T))
    (hC : 0 ≤ C) (hnR : 0 ≤ nR) (hL : ∫ t in (0 : ℝ)..T, Λ t ≤ L) :
    ∫ τ in (0 : ℝ)..T, (nR + C₀ * ε + C * nR⁻¹ * Λ (projIcc (0 : ℝ) T hT τ)) ≤
      T * (nR + C₀ * ε) + C * nR⁻¹ * L := by
  have hc : Continuous (fun τ => Λ (projIcc (0 : ℝ) T hT τ)) :=
    hΛ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc 0 T hT t).2
  have heq : ∫ τ in (0 : ℝ)..T, Λ (projIcc (0 : ℝ) T hT τ) = ∫ τ in (0 : ℝ)..T, Λ τ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hT] at hτ
    simp only [projIcc_of_mem hT hτ]
  have hg : Continuous (fun τ => C * nR⁻¹ * Λ (projIcc (0 : ℝ) T hT τ)) := continuous_const.mul hc
  rw [intervalIntegral.integral_add (f := fun _ => nR + C₀ * ε) intervalIntegrable_const
      (hg.intervalIntegrable 0 T),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, heq, smul_eq_mul, sub_zero]
  have := mul_le_mul_of_nonneg_left hL (mul_nonneg hC (inv_nonneg.2 hnR))
  linarith

/-- `𝒜 ≤ B` on `[0,b]` for a solution of eq:ode on `[0,b]`, `b ≤ T` (barrier `ε·thr`, rate clamped by `projIcc`). -/
theorem apriori_sol (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (s : ℝ) (N : ℕ) (exc : Finset (Fin ng))
    (Ξ : ℝ → Fin ng → Phase d) (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Λ : ℝ → ℝ)
    {T b nR ε C C₀ η thr A0b L : ℝ} (hT : 0 ≤ T) (hb0 : 0 ≤ b) (hbT : b ≤ T)
    (hΞ : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t' => Ξ t' i)
      ((Ξ t i).2, accR s hq N sd exc (fun j => (Ξ t j).1) i) (Icc 0 T) t)
    (hZ : ∀ t ∈ Icc (0 : ℝ) b, HasDerivWithinAt Zc (arrField s N (Zc t)) (Icc 0 b) t)
    (hnR : 0 < nR) (hε : 0 < ε) (hεR : ε ≤ nR) (hC : 0 ≤ C) (hC₀1 : 1 ≤ C₀) (hCC₀ : C ≤ C₀)
    (hη : 0 ≤ η) (hρ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ 1 - C₀ * ε * t)
    (hΛc : ContinuousOn Λ (Icc 0 T)) (hΛ0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Λ t)
    (hFB : ∀ t ∈ Icc (0 : ℝ) T, ∀ (y : (i : Fin ng) → GridIdx (sd i) → Pos d) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
      ∑ i, anorm ρ 1 (y i) ≤ thr →
      ∑ i, anorm ρ 0 (wdotA s hq N sd exc (fun j => (Ξ t j).1) y i) ≤
        C * Λ t * ∑ i, anorm ρ 0 (y i) + C * ε ^ 2 * ∑ i, anorm ρ 2 (y i) + η)
    (hA0 : stabA nR ε C₀ (yA hq Zc Ξ) (wA hq Zc Ξ) 0 ≤ A0b)
    (hL : ∫ t in (0 : ℝ)..T, Λ t ≤ L)
    (hB : (A0b + η * T) * Real.exp (T * (nR + C₀ * ε) + C * nR⁻¹ * L) < ε * thr) :
    ∀ t ∈ Icc (0 : ℝ) b, stabA nR ε C₀ (yA hq Zc Ξ) (wA hq Zc Ξ) t ≤
      (A0b + η * T) * Real.exp (T * (nR + C₀ * ε) + C * nR⁻¹ * L) := by
  have hcont : Continuous (fun τ => Λ (projIcc (0 : ℝ) T hT τ)) :=
    hΛc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc 0 T hT t).2
  have hΛc0 : ∀ τ, 0 ≤ Λ (projIcc (0 : ℝ) T hT τ) := fun τ => hΛ0 _ (projIcc 0 T hT τ).2
  have hsub : Icc (0 : ℝ) b ⊆ Icc 0 T := Icc_subset_Icc_right hbT
  have hΞb : ∀ t ∈ Icc (0 : ℝ) b, ∀ i, HasDerivWithinAt (fun t' => Ξ t' i)
      ((Ξ t i).2, accR s hq N sd exc (fun j => (Ξ t j).1) i) (Icc 0 b) t :=
    fun t ht i => (hΞ i t (hsub ht)).mono hsub
  refine apriori_bound (fun τ => Λ (projIcc (0 : ℝ) T hT τ)) (yA hq Zc Ξ) (wA hq Zc Ξ)
    (fun t => wdotA s hq N sd exc (fun j => (Ξ t j).1) (yA hq Zc Ξ t)) hnR hε hεR hC hC₀1 hCC₀ hη hcont hΛc0
    hb0 hbT ?_ ?_ ?_ hA0 (integral_rate_le hT hΛc hC hnR.le hL) hB
  · intro i α t ht
    exact hasDerivWithinAt_yA hq
      (G := fun b' => (N : ℝ)⁻¹ • ∑ b'' ∈ Finset.univ.erase b', rieszForce s ((Zc t b').1 - (Zc t b'').1))
      (hZ t ht) (hΞb t ht) i α
  · intro i α t ht
    have h := hasDerivWithinAt_wA hq
      (G := fun b' => (N : ℝ)⁻¹ • ∑ b'' ∈ Finset.univ.erase b', rieszForce s ((Zc t b').1 - (Zc t b'').1))
      (hZ t ht) (hΞb t ht) i α
    refine h.congr_deriv ?_
    simp only [wdotA, x_eq, Sigma.eta]
  · intro t ht hg
    have hmem := hsub ht
    have e : Λ (projIcc (0 : ℝ) T hT t) = Λ t := by simp only [projIcc_of_mem hT hmem]
    rw [e]
    have h1 : 0 ≤ C₀ * ε * t := mul_nonneg (mul_nonneg (by linarith) hε.le) ht.1
    exact hFB t hmem (yA hq Zc Ξ t) _ (hρ t hmem) (by linarith) hg

/-- Proximity, cross-grid and within-grid bounds at one time from `𝒜(t) ≤ B` (l.4853-4865). -/
theorem pointwise_of_small (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (hS : ∀ i l, 0 < sd i l)
    (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Ξ : ℝ → Fin ng → Phase d) (t : ℝ)
    {nR ε C₀ Bx E2 thr nA δ Cd : ℝ} (hnR : 1 ≤ nR) (hε : 0 < ε) (hρ : 0 ≤ 1 - C₀ * ε * t)
    (hA : stabA nR ε C₀ (yA hq Zc Ξ) (wA hq Zc Ξ) t ≤ Bx) (hBE : Bx ≤ E2) (hBthr : Bx ≤ ε * thr)
    (hE4 : 4 * E2 ≤ nA) (hsep : ∀ i j, i ≠ j → nA < gridDist q hq (Ξ t i).1 (Ξ t j).1)
    (hδ : 0 < δ) (hrad : ∀ i l, δ ≤ planeRadius q hq l (Ξ t i).1) (hCd0 : 0 ≤ Cd)
    (hCd : ∀ (S : Fin q → ℕ), (∀ l, 0 < S l) → ∀ (α γ : GridIdx S) (ρ : ℝ), 0 ≤ ρ →
      ∀ (y : GridIdx S → Pos d) (X : Pos d) (δ : ℝ), 0 < δ → (∀ l, δ ≤ planeRadius q hq l X) →
        2 * δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ -
            Cd * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ * anorm ρ 1 y ≤
          ‖planeRotation q hq (gridAngle γ) (X + y γ) -
            planeRotation q hq (gridAngle (γ + α)) (X + y (γ + α))‖)
    (hCdthr : Cd * thr ≤ δ / Real.pi) :
    (∀ b : Σ i, GridIdx (sd i), ‖Zc t b - phaseRotation q hq (gridAngle b.2) (Ξ t b.1)‖ ≤ E2) ∧
    (∀ b b' : Σ i, GridIdx (sd i), b.1 ≠ b'.1 →
      gridDist q hq (Ξ t b.1).1 (Ξ t b'.1).1 / 2 ≤ ‖(Zc t b).1 - (Zc t b').1‖) ∧
    (∀ (i : Fin ng) (γ α : GridIdx (sd i)),
      δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (sd i l : ℝ)‖ ≤
        ‖(Zc t ⟨i, γ⟩).1 - (Zc t ⟨i, γ + α⟩).1‖) := by
  have hb := fun i α => stabA_bounds hS (yA hq Zc Ξ) (wA hq Zc Ξ) hnR hε.le hρ i α
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, α⟩
    rw [phase_sub_eq]
    simp only [Prod.norm_def, norm_planeRotation]
    exact max_le (((hb i α).1.trans hA).trans hBE) (((hb i α).2.1.trans hA).trans hBE)
  · rintro ⟨i, α⟩ ⟨j, α'⟩ hij
    have h := cross_lower hq (gridAngle α) (gridAngle α') (Ξ t i).1 (Ξ t j).1 (yA hq Zc Ξ t i α)
      (yA hq Zc Ξ t j α')
    rw [x_eq, x_eq] at h
    have h1 := ((hb i α).1.trans hA).trans hBE
    have h2 := ((hb j α').1.trans hA).trans hBE
    have h3 := hsep i j hij
    dsimp only
    linarith
  · intro i γ α
    have h := hCd (sd i) (hS i) α γ _ hρ (yA hq Zc Ξ t i) (Ξ t i).1 δ hδ (hrad i)
    rw [x_eq, x_eq] at h
    have han : anorm (1 - C₀ * ε * t) 1 (yA hq Zc Ξ t i) ≤ thr := by
      have := ((hb i γ).2.2.trans hA).trans hBthr
      exact le_of_mul_le_mul_left this hε
    set r := ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (sd i l : ℝ)‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h1 : Cd * anorm (1 - C₀ * ε * t) 1 (yA hq Zc Ξ t i) ≤ δ / Real.pi :=
      (mul_le_mul_of_nonneg_left han hCd0).trans hCdthr
    have h2 : Cd * r * anorm (1 - C₀ * ε * t) 1 (yA hq Zc Ξ t i) ≤ δ / Real.pi * r := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h1 hr0
    have h3 : 2 * δ / Real.pi * r = 2 * (δ / Real.pi * r) := by ring
    linarith

/-- The uniform separation set: proximity, cross-grid and within-grid bounds put the array in `sepSet`. -/
theorem mem_sepSet_of (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (hS : ∀ i l, 0 < sd i l)
    (Z : (Σ i, GridIdx (sd i)) → Phase d) (X : Fin ng → Phase d) {E2 nA δ RΞ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ b : Σ i, GridIdx (sd i), ‖Z b - phaseRotation q hq (gridAngle b.2) (X b.1)‖ ≤ E2)
    (h2 : ∀ b b' : Σ i, GridIdx (sd i), b.1 ≠ b'.1 →
      gridDist q hq (X b.1).1 (X b'.1).1 / 2 ≤ ‖(Z b).1 - (Z b').1‖)
    (h3 : ∀ (i : Fin ng) (γ α : GridIdx (sd i)), (∃ l, (α l).val ≠ 0) →
      δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (sd i l : ℝ)‖ ≤
        ‖(Z ⟨i, γ⟩).1 - (Z ⟨i, γ + α⟩).1‖)
    (hsep : ∀ i j, i ≠ j → nA < gridDist q hq (X i).1 (X j).1) (hR : ∀ i, ‖X i‖ ≤ RΞ) :
    Z ∈ sepSet (Σ i, GridIdx (sd i)) d (min (nA / 2) (2 * δ / (1 + ∑ i, ∑ l, (sd i l : ℝ)))) (RΞ + E2) := by
  refine ⟨fun b => ?_, ?_⟩
  · have := norm_sub_norm_le (Z b) (phaseRotation q hq (gridAngle b.2) (X b.1))
    rw [norm_phaseRotation] at this
    linarith [h1 b, hR b.1]
  · rintro ⟨i, γ⟩ ⟨j, γ'⟩ hne
    by_cases hij : i = j
    · subst hij
      have hγ : γ ≠ γ' := fun h => hne (by rw [h])
      have hex : ∃ l, ((γ' - γ) l).val ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hγ
        funext l
        have : NeZero (sd i l) := ⟨(hS i l).ne'⟩
        have h0 : (γ' - γ) l = 0 := Fin.ext (hcon l)
        rw [Pi.sub_apply, sub_eq_zero] at h0
        exact h0.symm
      obtain ⟨l, hl⟩ := hex
      have hw := h3 i γ (γ' - γ) ⟨l, hl⟩
      rw [idx_add_sub (hS i)] at hw
      have hn := norm_le_pi_norm (fun l => 2 * Real.pi * (shortRep ((γ' - γ) l) : ℝ) / (sd i l : ℝ)) l
      have hsh := one_le_abs_shortRep ((γ' - γ) l) hl
      have hpos : (0 : ℝ) < sd i l := by exact_mod_cast hS i l
      have hle : (sd i l : ℝ) ≤ 1 + ∑ i, ∑ l, (sd i l : ℝ) := by
        have a1 : (sd i l : ℝ) ≤ ∑ l, (sd i l : ℝ) :=
          Finset.single_le_sum (f := fun l => (sd i l : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ l)
        have a2 : ∑ l, (sd i l : ℝ) ≤ ∑ i, ∑ l, (sd i l : ℝ) :=
          Finset.single_le_sum (f := fun i => ∑ l, (sd i l : ℝ))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
        linarith
      have hcomp : ‖2 * Real.pi * (shortRep ((γ' - γ) l) : ℝ) / (sd i l : ℝ)‖ =
          2 * Real.pi * |(shortRep ((γ' - γ) l) : ℝ)| / (sd i l : ℝ) := by
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hpos]
      rw [hcomp] at hn
      have hpi := Real.pi_pos
      have k1 : 2 * δ / (1 + ∑ i, ∑ l, (sd i l : ℝ)) ≤ 2 * δ / (sd i l : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hpos hle
      have e : δ / Real.pi * (2 * Real.pi * |(shortRep ((γ' - γ) l) : ℝ)| / (sd i l : ℝ)) =
          2 * δ * |(shortRep ((γ' - γ) l) : ℝ)| / (sd i l : ℝ) := by
        field_simp
      have k2 : 2 * δ / (sd i l : ℝ) ≤
          δ / Real.pi * (2 * Real.pi * |(shortRep ((γ' - γ) l) : ℝ)| / (sd i l : ℝ)) := by
        rw [e]
        exact div_le_div_of_nonneg_right (by nlinarith) hpos.le
      have k3 := mul_le_mul_of_nonneg_left hn (show 0 ≤ δ / Real.pi by positivity)
      exact (min_le_right _ _).trans (k1.trans (k2.trans (k3.trans hw)))
    · have e1 := h2 ⟨i, γ⟩ ⟨j, γ'⟩ hij
      have e2 := hsep i j hij
      refine (min_le_left _ _).trans ?_
      dsimp only at e1
      linarith

end KineticRiesz.Impl.LaneA.ThClassStab
