module

public import KineticRiesz.Impl.LaneD.PairUnique

/-!
# th:failure (i), I1-pos step L3 (Fi1): the closest-approach section of the pair flow

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (L3); route PRD-55, binding
notes N6 (constants from the compact parameter box only, never from `Ψ`).

Source l.5837-5866 (relative equation `y'' = κ |y|^{-s-2} y`, energy, closest approach at
`t = τ` with `y(τ) = r₀ A ⊥ y'(τ) = v₀ B`), l.6012-6013.

For one isolated pair orbit (member `0`, phase `(y, y')`):
* `energy_eq`: `|y'|²/2 + κ g_s(y) = p²/2`;
* `hasDerivAt_sigma`, `sigma_deriv_ge`: `σ = ⟪y, y'⟫` has `σ' = |y'|² + κ|y|^{-s} ≥ min(2,s) p²/2`;
* `sigma_tau`, `mul_abs_le_abs_sigma`: `σ(τ) = 0` and `c₀ |t - τ| ≤ |σ(t)|`;
* `norm_y_ge`: `|y(t)| ≥ r₀` (closest approach), `norm_v_le`: `|y'(t)| ≤ p`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairSection

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG

/-- The relative (member-`0`) vector field on the phase space. -/
@[expose] def relField {d : ℕ} (κ s : ℝ) (Y : Phase d) : Phase d := (Y.2, κ • rieszForce s Y.1)

variable {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}

theorem hasDerivAt_phase (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    HasDerivAt (fun t => w t 0) (relField (pairKappa s lam N) s (w t 0)) t := by
  have h1 := (pair_hasDerivAt hw.1 0 1 (by decide) t).1
  have h2 := pair_y_ddot hw t
  have e : relField (pairKappa s lam N) s (w t 0) =
      ((w t 0).2, (pairKappa s lam N * (‖(w t 0).1‖ ^ (s + 2))⁻¹) • (w t 0).1) := by
    simp [relField, rieszForce, smul_smul]
  rw [e]
  exact h1.prodMk h2

theorem rpow_neg_eq {x s : ℝ} (hx : 0 < x) : (x ^ (s + 2))⁻¹ * x ^ 2 = x ^ (-s) := by
  rw [Real.rpow_add hx, Real.rpow_two, Real.rpow_neg hx.le]
  have h1 : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  field_simp

theorem hasDerivAt_energy (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    HasDerivAt (fun t => ‖(w t 0).2‖ ^ 2 / 2 +
      pairKappa s lam N * KineticRiesz.rieszPotential s (w t 0).1) 0 t := by
  have h1 := (pair_hasDerivAt hw.1 0 1 (by decide) t).1
  have h2 := pair_y_ddot hw t
  have hP := (h2.norm_sq).div_const 2
  have hV := (HasDerivWithinAt.rieszPotential (S := univ) s h1.hasDerivWithinAt
    (pair_y_ne hw t)).hasDerivAt univ_mem
  convert hP.add (hV.const_mul (pairKappa s lam N)) using 1
  simp only [rieszForce, real_inner_smul_right, real_inner_comm]
  ring

theorem ite_s {α : Type*} (hs : 0 < s) (a b : α) : (if s = 0 then a else b) = b := by
  simp [hs.ne']

theorem pairR0_rpow_neg (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) {p e : ℝ} (hp : 0 < p)
    (he : 0 < e) :
    pairR0 s lam N p e ^ (-s) = s * p ^ 2 * e / (2 * pairKappa s lam N) := by
  have hk := pairKappa_pos (s := s) hlam hN
  have hX : 0 < 2 * pairKappa s lam N / (s * p ^ 2 * e) := by positivity
  rw [pairR0, ite_s hs, ← Real.rpow_mul hX.le,
    show 1 / s * -s = -1 by field_simp, Real.rpow_neg_one, inv_div]

/-- Energy conservation: `|y'|²/2 + κ g_s(y) = p²/2` (`s > 0`). -/
theorem energy_eq (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    ‖(w t 0).2‖ ^ 2 / 2 + pairKappa s lam N * KineticRiesz.rieszPotential s (w t 0).1 =
      k.1 ^ 2 / 2 := by
  rw [is_const_of_deriv_eq_zero (fun t => (hasDerivAt_energy hw t).differentiableAt)
    (fun t => (hasDerivAt_energy hw t).deriv) t (pairTau s lam N k.1 k.2.1 k.2.2.2.2),
    (pair_tau_eq hw).1]
  obtain ⟨hp, he, -, hA, hB, -⟩ := hk
  obtain ⟨he0, he1⟩ := he hs
  have hr := pairR0_pos (s := s) hlam hN hp (fun _ => he0) hs.le
  have hkap := pairKappa_pos (s := s) hlam hN
  simp only [KineticRiesz.rieszPotential, ite_s hs, norm_smul, hA, hB, mul_one,
    Real.norm_eq_abs, abs_of_pos hr]
  rw [pairR0_rpow_neg hs hlam hN hp he0, pairV0, ite_s hs, abs_mul, abs_of_pos hp,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by linarith)]
  field_simp
  ring

theorem norm_v_le (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t : ℝ) : ‖(w t 0).2‖ ≤ k.1 := by
  have hE := energy_eq hs hlam hN hk hw t
  have hP := mul_nonneg (pairKappa_pos (s := s) hlam hN).le
    (rieszPotential_nonneg_of_pos hs (w t 0).1)
  have hp := hk.1
  nlinarith [norm_nonneg (w t 0).2]

theorem hasDerivAt_sigma (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    HasDerivAt (fun t => inner ℝ (w t 0).1 (w t 0).2)
      (‖(w t 0).2‖ ^ 2 + pairKappa s lam N * ‖(w t 0).1‖ ^ (-s)) t := by
  have h1 := (pair_hasDerivAt hw.1 0 1 (by decide) t).1
  have h2 := pair_y_ddot hw t
  have hn := norm_pos_iff.2 (pair_y_ne hw t)
  convert h1.inner ℝ h2 using 1
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_assoc, rpow_neg_eq hn]
  ring

/-- `σ' ≥ min(2, s) p²/2` (B, PRD-55 review §2). -/
theorem sigma_deriv_ge (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    min 2 s * (k.1 ^ 2 / 2) ≤ ‖(w t 0).2‖ ^ 2 + pairKappa s lam N * ‖(w t 0).1‖ ^ (-s) := by
  have hE := energy_eq hs hlam hN hk hw t
  simp only [KineticRiesz.rieszPotential, ite_s hs] at hE
  set P := ‖(w t 0).2‖ ^ 2
  set Q := pairKappa s lam N * ‖(w t 0).1‖ ^ (-s)
  have hQ : 0 ≤ Q := mul_nonneg (pairKappa_pos (s := s) hlam hN).le
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hE' : P / 2 + Q / s = k.1 ^ 2 / 2 := by rw [← hE]; simp only [Q]; ring
  rw [← hE']
  have h2 : min 2 s ≤ 2 := min_le_left _ _
  have h3 : min 2 s ≤ s := min_le_right _ _
  have hP : 0 ≤ P := sq_nonneg _
  have hQs : 0 ≤ Q / s := div_nonneg hQ hs.le
  have e1 : min 2 s * (P / 2) ≤ P := by nlinarith
  have e2 : min 2 s * (Q / s) ≤ Q := by
    have : s * (Q / s) = Q := by field_simp
    nlinarith
  nlinarith

theorem sigma_tau (hk : IsPairParamDomain s k) (hw : IsPairOrbit s lam N k w) :
    inner ℝ (w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 0).1
      (w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 0).2 = (0 : ℝ) := by
  rw [(pair_tau_eq hw).1]
  simp [real_inner_smul_left, real_inner_smul_right, hk.2.2.2.2.2]

theorem sigma_mono (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    min 2 s * (k.1 ^ 2 / 2) * (t₂ - t₁) ≤
      inner ℝ (w t₂ 0).1 (w t₂ 0).2 - inner ℝ (w t₁ 0).1 (w t₁ 0).2 := by
  have hd : Differentiable ℝ (fun t => inner ℝ (w t 0).1 (w t 0).2) :=
    fun t => (hasDerivAt_sigma hw t).differentiableAt
  have hge : ∀ t, min 2 s * (k.1 ^ 2 / 2) ≤ deriv (fun t => inner ℝ (w t 0).1 (w t 0).2) t :=
    fun t => by rw [(hasDerivAt_sigma hw t).deriv]; exact sigma_deriv_ge hs hlam hN hk hw t
  exact mul_sub_le_image_sub_of_le_deriv hd hge h

/-- `c₀ |t - τ| ≤ |σ(t)|` with `c₀ = min(2,s) p²/2`. -/
theorem sigma_abs (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    min 2 s * (k.1 ^ 2 / 2) * |t - pairTau s lam N k.1 k.2.1 k.2.2.2.2| ≤
      |inner ℝ (w t 0).1 (w t 0).2| := by
  have h0 := sigma_tau hk hw
  rcases le_total (pairTau s lam N k.1 k.2.1 k.2.2.2.2) t with h | h
  · have := sigma_mono hs hlam hN hk hw h
    rw [h0, sub_zero] at this
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact this.trans (le_abs_self _)
  · have := sigma_mono hs hlam hN hk hw h
    rw [h0, zero_sub] at this
    rw [abs_of_nonpos (sub_nonpos.2 h), mul_neg, ← mul_neg, neg_sub]
    exact this.trans (neg_le_abs _)

theorem hasDerivAt_normSq (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    HasDerivAt (fun t => ‖(w t 0).1‖ ^ 2) (2 * inner ℝ (w t 0).1 (w t 0).2) t :=
  (pair_hasDerivAt hw.1 0 1 (by decide) t).1.norm_sq

/-- The closest approach is the global minimum of `|y|`: `|y(t)| ≥ r₀`. -/
theorem norm_y_ge (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t : ℝ) : pairR0 s lam N k.1 k.2.1 ≤ ‖(w t 0).1‖ := by
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2
  have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
  have hτ : ‖(w τ 0).1‖ = pairR0 s lam N k.1 k.2.1 := by
    rw [(pair_tau_eq hw).1, norm_smul, hk.2.2.2.1, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have h0 := sigma_tau hk hw
  have hd : Differentiable ℝ (fun t => ‖(w t 0).1‖ ^ 2) :=
    fun t => (hasDerivAt_normSq hw t).differentiableAt
  have hsq : ‖(w τ 0).1‖ ^ 2 ≤ ‖(w t 0).1‖ ^ 2 := by
    rcases le_total τ t with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Ici τ) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => ?_) (mem_Ici.2 le_rfl) h h
      rw [interior_Ici] at hx
      rw [(hasDerivAt_normSq hw x).deriv]
      have := sigma_mono hs hlam hN hk hw (le_of_lt hx)
      rw [h0, sub_zero] at this
      have hc : 0 ≤ min 2 s * (k.1 ^ 2 / 2) * (x - τ) :=
        mul_nonneg (mul_nonneg (le_min (by norm_num) hs.le) (by positivity))
          (sub_nonneg.2 (le_of_lt hx))
      linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Iic τ) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => ?_) h (mem_Iic.2 le_rfl) h
      rw [interior_Iic] at hx
      rw [(hasDerivAt_normSq hw x).deriv]
      have := sigma_mono hs hlam hN hk hw (le_of_lt hx)
      rw [h0, zero_sub] at this
      have hc : 0 ≤ min 2 s * (k.1 ^ 2 / 2) * (τ - x) :=
        mul_nonneg (mul_nonneg (le_min (by norm_num) hs.le) (by positivity))
          (sub_nonneg.2 (le_of_lt hx))
      linarith
  rw [hτ] at hsq
  nlinarith [norm_nonneg (w t 0).1]

theorem norm_rieszForce_eq {x : Pos d} (hx : x ≠ 0) :
    ‖rieszForce s x‖ = ‖x‖ ^ (-(s + 1)) := by
  have hn := norm_pos_iff.2 hx
  rw [rieszForce, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hn _), Real.rpow_neg hn.le,
    show s + 2 = (s + 1) + 1 by ring, Real.rpow_add_one hn.ne']
  have := Real.rpow_pos_of_pos hn (s + 1)
  field_simp

/-- Speed bound of the phase curve: `|(y', y'')| ≤ p + κ r₀^{-(s+1)}`. -/
theorem norm_relField_le (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    ‖relField (pairKappa s lam N) s (w t 0)‖ ≤
      k.1 + pairKappa s lam N * pairR0 s lam N k.1 k.2.1 ^ (-(s + 1)) := by
  have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
  have hkap := pairKappa_pos (s := s) hlam hN
  have hv := norm_v_le hs hlam hN hk hw t
  have hy := norm_y_ge hs hlam hN hk hw t
  have hF : ‖pairKappa s lam N • rieszForce s (w t 0).1‖ ≤
      pairKappa s lam N * pairR0 s lam N k.1 k.2.1 ^ (-(s + 1)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hkap, norm_rieszForce_eq (pair_y_ne hw t)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hy (by linarith)) hkap.le
  have hpos : 0 ≤ pairKappa s lam N * pairR0 s lam N k.1 k.2.1 ^ (-(s + 1)) :=
    mul_nonneg hkap.le (Real.rpow_nonneg hr.le _)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact hv.trans (le_add_of_nonneg_right hpos)
  · exact hF.trans (le_add_of_nonneg_left hk.1.le)

theorem norm_phase_sub_le (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t t' : ℝ) :
    ‖w t 0 - w t' 0‖ ≤ (k.1 + pairKappa s lam N * pairR0 s lam N k.1 k.2.1 ^ (-(s + 1))) *
      |t - t'| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => w t 0)
    (fun x _ => (hasDerivAt_phase hw x).hasDerivWithinAt)
    (fun x _ => norm_relField_le hs hlam hN hk hw x) convex_univ (mem_univ t') (mem_univ t)
  rwa [Real.norm_eq_abs] at this

theorem norm_y_le (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    ‖(w t 0).1‖ ≤ pairR0 s lam N k.1 k.2.1 + k.1 * |t - pairTau s lam N k.1 k.2.1 k.2.2.2.2| := by
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2
  have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
  have hτ : ‖(w τ 0).1‖ = pairR0 s lam N k.1 k.2.1 := by
    rw [(pair_tau_eq hw).1, norm_smul, hk.2.2.2.1, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (w t 0).1)
    (fun x _ => (pair_hasDerivAt hw.1 0 1 (by decide) x).1.hasDerivWithinAt)
    (fun x _ => norm_v_le hs hlam hN hk hw x) convex_univ (mem_univ τ) (mem_univ t)
  rw [Real.norm_eq_abs] at this
  calc ‖(w t 0).1‖ ≤ ‖(w τ 0).1‖ + ‖(w t 0).1 - (w τ 0).1‖ := norm_le_insert' _ _
    _ ≤ _ := by rw [hτ]; linarith

/-! ### Two orbits: Gronwall comparison of the phase curves -/

/-- Time reversal `(y, v) ↦ (y(-t), -v(-t))` preserves the relative field. -/
@[expose] def revPhase {d : ℕ} (γ : ℝ → Phase d) (t : ℝ) : Phase d := ((γ (-t)).1, -(γ (-t)).2)

theorem hasDerivAt_revPhase {κ : ℝ} {γ : ℝ → Phase d}
    (hγ : ∀ t, HasDerivAt γ (relField κ s (γ t)) t) (t : ℝ) :
    HasDerivAt (revPhase γ) (relField κ s (revPhase γ t)) t := by
  have hc : HasDerivAt (fun t => γ (-t)) ((-1 : ℝ) • relField κ s (γ (-t))) t :=
    HasDerivAt.scomp t (hγ (-t)) (hasDerivAt_neg t)
  have h1 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t hc
  have h2 := ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t hc).neg
  convert h1.prodMk h2 using 1
  · funext x; rfl
  · ext <;> simp [relField, revPhase]

theorem dist_revPhase (γ γ' : ℝ → Phase d) (t : ℝ) :
    dist (revPhase γ t) (revPhase γ' t) = dist (γ (-t)) (γ' (-t)) := by
  simp [revPhase, Prod.dist_eq, dist_neg_neg]

theorem norm_revPhase (γ : ℝ → Phase d) (t : ℝ) : ‖revPhase γ t‖ = ‖γ (-t)‖ := by
  simp [revPhase, Prod.norm_def, norm_neg]

theorem gronwall_fwd {κ : ℝ} {C : Set (Phase d)} {L : NNReal}
    (hL : LipschitzOnWith L (relField κ s) C) {γ γ' : ℝ → Phase d}
    (hγ : ∀ t, HasDerivAt γ (relField κ s (γ t)) t)
    (hγ' : ∀ t, HasDerivAt γ' (relField κ s (γ' t)) t) {T : ℝ}
    (hC : ∀ t ∈ Icc 0 T, γ t ∈ C) (hC' : ∀ t ∈ Icc 0 T, γ' t ∈ C) :
    ∀ t ∈ Icc 0 T, dist (γ t) (γ' t) ≤ dist (γ 0) (γ' 0) * Real.exp (L * t) := by
  intro t ht
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => relField κ s) (s := fun _ => C)
    (K := L) (fun _ _ => hL) (fun t _ => (hγ t).continuousAt.continuousWithinAt)
    (fun t _ => (hγ t).hasDerivWithinAt) (fun t ht => hC t (Ico_subset_Icc_self ht))
    (fun t _ => (hγ' t).continuousAt.continuousWithinAt)
    (fun t _ => (hγ' t).hasDerivWithinAt) (fun t ht => hC' t (Ico_subset_Icc_self ht))
    le_rfl t ht
  simpa using this

/-- Two-sided comparison on `[-T, T]` for a reversal-invariant set `C`. -/
theorem gronwall_two {κ : ℝ} {C : Set (Phase d)} {L : NNReal}
    (hL : LipschitzOnWith L (relField κ s) C) (hCr : ∀ Y ∈ C, (Y.1, -Y.2) ∈ C)
    {γ γ' : ℝ → Phase d}
    (hγ : ∀ t, HasDerivAt γ (relField κ s (γ t)) t)
    (hγ' : ∀ t, HasDerivAt γ' (relField κ s (γ' t)) t) {T : ℝ}
    (hC : ∀ t ∈ Icc (-T) T, γ t ∈ C) (hC' : ∀ t ∈ Icc (-T) T, γ' t ∈ C) :
    ∀ t ∈ Icc (-T) T, dist (γ t) (γ' t) ≤ dist (γ 0) (γ' 0) * Real.exp (L * T) := by
  intro t ht
  have hδ := dist_nonneg (x := γ 0) (y := γ' 0)
  rcases le_total 0 t with h | h
  · refine (gronwall_fwd hL hγ hγ' (T := T) (fun u hu => hC u ⟨by linarith [hu.1, ht.1, ht.2, h], hu.2⟩)
      (fun u hu => hC' u ⟨by linarith [hu.1, ht.1, ht.2, h], hu.2⟩) t ⟨h, ht.2⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ht.2 L.2)) hδ
  · have := gronwall_fwd hL (hasDerivAt_revPhase hγ) (hasDerivAt_revPhase hγ') (T := T)
      (fun u hu => hCr _ (hC (-u) ⟨by linarith [hu.2], by linarith [hu.1, ht.1]⟩))
      (fun u hu => hCr _ (hC' (-u) ⟨by linarith [hu.2], by linarith [hu.1, ht.1]⟩))
      (-t) ⟨by linarith, by linarith [ht.1]⟩
    rw [dist_revPhase, dist_revPhase, neg_neg, neg_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) L.2)) hδ)

/-- The compact comparison set `{r ≤ |y|, |(y,v)| ≤ R}` and a Lipschitz constant there. -/
theorem relField_lipschitz (κ s : ℝ) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ L, LipschitzOnWith L (relField (d := d) κ s) {Y : Phase d | r ≤ ‖Y.1‖ ∧ ‖Y‖ ≤ R} := by
  refine KineticRiesz.Impl.LaneG.Failure.exists_lipschitzOnWith_of_open (U := {Y : Phase d | Y.1 ≠ 0})
    (isOpen_ne_fun continuous_fst continuous_const) ?_ ?_ ?_
  · intro Y hY
    refine ContDiffAt.contDiffWithinAt ?_
    unfold relField
    exact contDiffAt_snd.prodMk (((contDiffAt_rieszForce s hY).comp Y contDiffAt_fst).const_smul κ)
  · refine isCompact_of_isClosed_isBounded ((isClosed_le continuous_const
      (continuous_norm.comp continuous_fst)).inter (isClosed_le continuous_norm continuous_const))
      (isBounded_closedBall (x := (0 : Phase d)) (r := R) |>.subset fun Y hY => ?_)
    exact mem_closedBall_zero_iff.2 hY.2
  · intro Y hY h0
    have := hY.1
    rw [h0, norm_zero] at this
    linarith

theorem inner_sub_le (Y Y' : Phase d) :
    |inner ℝ Y.1 Y.2 - inner ℝ Y'.1 Y'.2| ≤ (‖Y.2‖ + ‖Y'.1‖) * dist Y Y' := by
  have e : inner ℝ Y.1 Y.2 - inner ℝ Y'.1 Y'.2 =
      inner ℝ (Y.1 - Y'.1) Y.2 + inner ℝ Y'.1 (Y.2 - Y'.2) := by
    rw [inner_sub_left, inner_sub_right]; ring
  have h1 : ‖Y.1 - Y'.1‖ ≤ dist Y Y' := by rw [← dist_eq_norm]; rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : ‖Y.2 - Y'.2‖ ≤ dist Y Y' := by rw [← dist_eq_norm]; rw [Prod.dist_eq]; exact le_max_right _ _
  rw [e]
  calc _ ≤ |inner ℝ (Y.1 - Y'.1) Y.2| + |inner ℝ Y'.1 (Y.2 - Y'.2)| := abs_add_le _ _
    _ ≤ ‖Y.1 - Y'.1‖ * ‖Y.2‖ + ‖Y'.1‖ * ‖Y.2 - Y'.2‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ dist Y Y' * ‖Y.2‖ + ‖Y'.1‖ * dist Y Y' :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = _ := by ring

/-! ### Constants from the parameter box (N6) -/

theorem box_bounds (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) {pmin pmax a b : ℝ} (hpmin : 0 < pmin)
    (ha : 0 < a) (hb : b < 1) :
    ∃ rmin rmax vmin : ℝ, 0 < rmin ∧ 0 < vmin ∧ ∀ p e, p ∈ Icc pmin pmax → e ∈ Icc a b →
      rmin ≤ pairR0 s lam N p e ∧ pairR0 s lam N p e ≤ rmax ∧ vmin ≤ pairV0 s lam N p e := by
  have hk := pairKappa_pos (s := s) hlam hN
  set P := max pmax pmin
  set B := max b a
  have hP : 0 < P := hpmin.trans_le (le_max_right _ _)
  have hB : 0 < B := ha.trans_le (le_max_right _ _)
  refine ⟨(2 * pairKappa s lam N / (s * P ^ 2 * B)) ^ (1 / s),
    (2 * pairKappa s lam N / (s * pmin ^ 2 * a)) ^ (1 / s), pmin * Real.sqrt (1 - b),
    by positivity, mul_pos hpmin (Real.sqrt_pos.2 (by linarith)), fun p e hp he => ?_⟩
  have hp0 : 0 < p := hpmin.trans_le hp.1
  have he0 : 0 < e := ha.trans_le he.1
  have hpP : p ≤ P := hp.2.trans (le_max_left _ _)
  have heB : e ≤ B := he.2.trans (le_max_left _ _)
  have hs1 : 0 ≤ 1 / s := by positivity
  simp only [pairR0, pairV0, ite_s hs]
  refine ⟨Real.rpow_le_rpow (by positivity) ?_ hs1, Real.rpow_le_rpow (by positivity) ?_ hs1, ?_⟩
  · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : p ^ 2 * e ≤ P ^ 2 * B :=
      mul_le_mul (pow_le_pow_left₀ hp0.le hpP 2) heB he0.le (by positivity)
    nlinarith
  · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : pmin ^ 2 * a ≤ p ^ 2 * e :=
      mul_le_mul (pow_le_pow_left₀ hpmin.le hp.1 2) he.1 ha.le (by positivity)
    nlinarith
  · exact mul_le_mul hp.1 (Real.sqrt_le_sqrt (by linarith [he.2])) (Real.sqrt_nonneg _) hp0.le

theorem abs_pairTau_le (hs : 0 < s) {lam : ℝ} {N : ℕ} {p e u₀ rmax pmin U : ℝ} (hpmin : 0 < pmin)
    (hp : pmin ≤ p) (hr0 : 0 ≤ pairR0 s lam N p e) (hr : pairR0 s lam N p e ≤ rmax)
    (hu : |u₀| ≤ U) : |pairTau s lam N p e u₀| ≤ rmax * U / pmin := by
  have hp0 : 0 < p := hpmin.trans_le hp
  have hU : 0 ≤ U := (abs_nonneg _).trans hu
  simp only [pairTau, ite_s hs, abs_neg, abs_div, abs_mul, abs_of_nonneg hr0, abs_of_pos hp0]
  calc pairR0 s lam N p e * |u₀| / p ≤ rmax * U / p :=
        div_le_div_of_nonneg_right (mul_le_mul hr hu (abs_nonneg _) (hr0.trans hr)) hp0.le
    _ ≤ rmax * U / pmin :=
        div_le_div_of_nonneg_left (mul_nonneg (hr0.trans hr) hU) hpmin hp

/-! ### L3 headline: the closest-approach section depends Lipschitz on the time-`0` phase -/

/-- For two isolated pair orbits with parameters in the box `p ∈ [pmin,pmax]`, `η ∈ [a,b]`,
`|u₀| ≤ U`, the closest-approach times and phases differ by at most `C · |Φ - Φ'|`, where
`Φ = w 0 0` is the time-`0` member-`0` phase; `C` depends on the box only. -/
theorem section_dist (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) {pmin pmax a b U : ℝ}
    (hpmin : 0 < pmin) (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, ∀ (k k' : PairParam d) (w w' : ℝ → Config d 2),
      IsPairParamDomain s k → IsPairParamDomain s k' →
      IsPairOrbit s lam N k w → IsPairOrbit s lam N k' w' →
      k.1 ∈ Icc pmin pmax → k.2.1 ∈ Icc a b → |k.2.2.2.2| ≤ U →
      k'.1 ∈ Icc pmin pmax → k'.2.1 ∈ Icc a b → |k'.2.2.2.2| ≤ U →
      |pairTau s lam N k.1 k.2.1 k.2.2.2.2 - pairTau s lam N k'.1 k'.2.1 k'.2.2.2.2| ≤
          C * dist (w 0 0) (w' 0 0) ∧
        dist (w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 0)
            (w' (pairTau s lam N k'.1 k'.2.1 k'.2.2.2.2) 0) ≤ C * dist (w 0 0) (w' 0 0) := by
  obtain ⟨rmin, rmax, vmin, hrmin, -, hbox⟩ := box_bounds hs hlam hN hpmin ha hb
  have hkap := pairKappa_pos (s := s) hlam hN
  set κ := pairKappa s lam N
  set T := rmax * U / pmin
  set R := rmax + pmax * (2 * T) + pmax
  set Cs : Set (Phase d) := {Y | rmin ≤ ‖Y.1‖ ∧ ‖Y‖ ≤ R}
  obtain ⟨L, hL⟩ := relField_lipschitz (d := d) κ s hrmin R
  have hCr : ∀ Y ∈ Cs, (Y.1, -Y.2) ∈ Cs := fun Y hY => by
    refine ⟨hY.1, ?_⟩
    have : ‖((Y.1, -Y.2) : Phase d)‖ = ‖Y‖ := by simp [Prod.norm_def, norm_neg]
    rw [this]; exact hY.2
  set G := Real.exp (L * T)
  set c₀ := min 2 s * (pmin ^ 2 / 2)
  have hc₀ : 0 < c₀ := mul_pos (lt_min (by norm_num) hs) (by positivity)
  set M := pmax + κ * rmin ^ (-(s + 1))
  -- per-orbit facts in the box
  have hin : ∀ (k : PairParam d) (w : ℝ → Config d 2), IsPairParamDomain s k →
      IsPairOrbit s lam N k w → k.1 ∈ Icc pmin pmax → k.2.1 ∈ Icc a b → |k.2.2.2.2| ≤ U →
      |pairTau s lam N k.1 k.2.1 k.2.2.2.2| ≤ T ∧ (∀ t ∈ Icc (-T) T, w t 0 ∈ Cs) ∧
        c₀ ≤ min 2 s * (k.1 ^ 2 / 2) ∧ (∀ t, ‖(w t 0).2‖ ≤ pmax) ∧
        (∀ t t', ‖w t 0 - w t' 0‖ ≤ M * |t - t'|) := by
    intro k w hk hw hp he hu
    obtain ⟨h1, h2, -⟩ := hbox k.1 k.2.1 hp he
    have hr0 := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
    have hτ := abs_pairTau_le hs hpmin hp.1 hr0.le h2 hu
    have hpm : 0 ≤ pmax := hk.1.le.trans hp.2
    have hT : 0 ≤ T := (abs_nonneg _).trans hτ
    refine ⟨hτ, fun t ht => ⟨(h1.trans (norm_y_ge hs hlam hN hk hw t)), ?_⟩, ?_,
      fun t => (norm_v_le hs hlam hN hk hw t).trans hp.2, fun t t' => ?_⟩
    · have hy := norm_y_le hs hlam hN hk hw t
      have htτ : |t - pairTau s lam N k.1 k.2.1 k.2.2.2.2| ≤ 2 * T := by
        have := abs_sub (t) (pairTau s lam N k.1 k.2.1 k.2.2.2.2)
        have : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
        linarith [abs_sub t (pairTau s lam N k.1 k.2.1 k.2.2.2.2)]
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · calc ‖(w t 0).1‖ ≤ pairR0 s lam N k.1 k.2.1 + k.1 * |t - pairTau s lam N k.1 k.2.1 k.2.2.2.2| := hy
          _ ≤ rmax + pmax * (2 * T) := add_le_add h2 (mul_le_mul hp.2 htτ (abs_nonneg _) hpm)
          _ ≤ R := le_add_of_nonneg_right hpm
      · have := (norm_v_le hs hlam hN hk hw t).trans hp.2
        have : 0 ≤ rmax + pmax * (2 * T) := add_nonneg (hr0.le.trans h2) (by positivity)
        linarith
    · exact mul_le_mul_of_nonneg_left (by nlinarith [hp.1]) (le_min (by norm_num) hs.le)
    · refine (norm_phase_sub_le hs hlam hN hk hw t t').trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      exact add_le_add hp.2 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hrmin (h1.trans (by rfl)) (by linarith)) hkap.le)
  refine ⟨max ((pmax + R) * G / c₀) (M * ((pmax + R) * G / c₀) + G), ?_⟩
  intro k k' w w' hk hk' hw hw' hp he hu hp' he' hu'
  obtain ⟨hτ, hC, hc, hv, hM⟩ := hin k w hk hw hp he hu
  obtain ⟨hτ', hC', -, -, -⟩ := hin k' w' hk' hw' hp' he' hu'
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2
  set τ' := pairTau s lam N k'.1 k'.2.1 k'.2.2.2.2
  set δ := dist (w 0 0) (w' 0 0)
  have hδ : 0 ≤ δ := dist_nonneg
  have hgr := gronwall_two hL hCr (hasDerivAt_phase hw) (hasDerivAt_phase hw') hC hC'
  have hG : 0 < G := Real.exp_pos _
  have hτ'I : τ' ∈ Icc (-T) T := abs_le.1 hτ'
  have hpR : 0 ≤ pmax + R := by
    have h1 := hv 0
    have h2 := (hC 0 ⟨by linarith [abs_nonneg τ, hτ], by linarith [abs_nonneg τ, hτ]⟩).2
    linarith [norm_nonneg (w 0 0).2, norm_nonneg (w 0 0)]
  -- hitting-time comparison
  have hσ : c₀ * |τ' - τ| ≤ (pmax + R) * (δ * G) := by
    have h1 := (mul_le_mul_of_nonneg_right hc (abs_nonneg (τ' - τ))).trans
      (sigma_abs hs hlam hN hk hw τ')
    have h0 := sigma_tau hk' hw'
    have h2 := inner_sub_le (w τ' 0) (w' τ' 0)
    rw [h0, sub_zero] at h2
    have h3 : ‖(w τ' 0).2‖ + ‖(w' τ' 0).1‖ ≤ pmax + R := by
      have := (hC' τ' hτ'I).2
      have : ‖(w' τ' 0).1‖ ≤ ‖w' τ' 0‖ := norm_fst_le _
      linarith [hv τ']
    calc c₀ * |τ' - τ| ≤ |inner ℝ (w τ' 0).1 (w τ' 0).2| := h1
      _ ≤ (‖(w τ' 0).2‖ + ‖(w' τ' 0).1‖) * dist (w τ' 0) (w' τ' 0) := h2
      _ ≤ (pmax + R) * (δ * G) := mul_le_mul h3 (hgr τ' hτ'I) dist_nonneg hpR
  have hτd : |τ - τ'| ≤ (pmax + R) * G / c₀ * δ := by
    rw [abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith
  have hCnn : 0 ≤ (pmax + R) * G / c₀ := by positivity
  have hMnn : 0 ≤ M := add_nonneg (hk.1.le.trans hp.2) (mul_nonneg hkap.le (Real.rpow_nonneg hrmin.le _))
  refine ⟨hτd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ), ?_⟩
  calc dist (w τ 0) (w' τ' 0) ≤ dist (w τ 0) (w τ' 0) + dist (w τ' 0) (w' τ' 0) :=
        dist_triangle _ _ _
    _ ≤ M * |τ - τ'| + δ * G := add_le_add (by rw [dist_eq_norm]; exact hM τ τ') (hgr τ' hτ'I)
    _ ≤ M * ((pmax + R) * G / c₀ * δ) + δ * G := by gcongr
    _ = (M * ((pmax + R) * G / c₀) + G) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

end KineticRiesz.Impl.LaneD.PairSection
