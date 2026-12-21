module

public import KineticRiesz.Impl.LaneD.PairI1M

/-!
# th:failure (i), I1-M: branch `s = 0`, and the I1-M export

Author: worker-D. Reviewer: worker-B. Interface: Workers/G/shared/I1M.lean.txt (4ee5efad, accepted by B;
R-M2: byte-identical statement, `2 ≤ d`, both `0 < s < d` and `s = 0`).

Branch `s = 0` (log interaction, `y'' = κ y/|y|²`): `σ' = |y'|² + κ ≥ κ`, so the closest approach
`r₀ = e^{-p²/2κ}` is the minimum of `|y|`; `|y''| ≤ κ/r₀` bounds the velocity on finite windows;
the closest-approach data `(r₀ A, √κ η B, τ)` are smooth in `k`; Gronwall (PairSection) gives the
forward Lipschitz bound; continuity of `θ = thetaLog` gives continuity of `k ↦ q`; the closed
embedding argument (as in PairI1M) and the a.e. support give a.e. measurability.

* `i1m_zero`: the `s = 0` branch; `i1m`: the I1-M text (export).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairI1M0

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.PairSection
open KineticRiesz.Impl.LaneD.PairInverse KineticRiesz.Impl.LaneD.PairMeas

variable {d : ℕ} {lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}

theorem domain0 {Kp Ku : Set ℝ} (hKp0 : Kp ⊆ Ioi 0) {a b : ℝ} (ha : 0 < a) {k : PairParam d}
    (hk : k ∈ kSet d Kp Ku a b) : IsPairParamDomain 0 k := by
  obtain ⟨hp, he, hA, hB, -, hAB⟩ := mem_kSet.1 hk
  exact ⟨hKp0 hp, fun h => absurd h (lt_irrefl 0), fun _ => ha.trans_le he.1, hA, hB, hAB⟩

/-! ### One orbit, `s = 0` -/

theorem sigma_mono0 (hw : IsPairOrbit 0 lam N k w) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) :
    pairKappa 0 lam N * (t₂ - t₁) ≤
      inner ℝ (w t₂ 0).1 (w t₂ 0).2 - inner ℝ (w t₁ 0).1 (w t₁ 0).2 := by
  have hd : Differentiable ℝ (fun t => inner ℝ (w t 0).1 (w t 0).2) :=
    fun t => (hasDerivAt_sigma hw t).differentiableAt
  have hge : ∀ t, pairKappa 0 lam N ≤ deriv (fun t => inner ℝ (w t 0).1 (w t 0).2) t := fun t => by
    rw [(hasDerivAt_sigma hw t).deriv, neg_zero, Real.rpow_zero, mul_one]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact mul_sub_le_image_sub_of_le_deriv hd hge h

theorem norm_y_ge0 (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain 0 k)
    (hw : IsPairOrbit 0 lam N k w) (t : ℝ) : pairR0 0 lam N k.1 k.2.1 ≤ ‖(w t 0).1‖ := by
  set τ := pairTau 0 lam N k.1 k.2.1 k.2.2.2.2
  have hr := pairR0_pos (s := 0) hlam hN (e := k.2.1) hk.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hkap := pairKappa_pos (s := 0) hlam hN
  have hτ : ‖(w τ 0).1‖ = pairR0 0 lam N k.1 k.2.1 := by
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
      have := sigma_mono0 hw (le_of_lt hx)
      rw [h0, sub_zero] at this
      nlinarith [mul_pos hkap (sub_pos.2 hx)]
    · refine antitoneOn_of_deriv_nonpos (convex_Iic τ) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => ?_) h (mem_Iic.2 le_rfl) h
      rw [interior_Iic] at hx
      rw [(hasDerivAt_normSq hw x).deriv]
      have := sigma_mono0 hw (le_of_lt hx)
      rw [h0, zero_sub] at this
      nlinarith [mul_pos hkap (sub_pos.2 hx)]
  rw [hτ] at hsq
  nlinarith [norm_nonneg (w t 0).1]

theorem norm_force_le0 (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain 0 k)
    (hw : IsPairOrbit 0 lam N k w) (t : ℝ) :
    ‖pairKappa 0 lam N • rieszForce 0 (w t 0).1‖ ≤
      pairKappa 0 lam N / pairR0 0 lam N k.1 k.2.1 := by
  have hr := pairR0_pos (s := 0) hlam hN (e := k.2.1) hk.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hkap := pairKappa_pos (s := 0) hlam hN
  have hy := norm_y_ge0 hlam hN hk hw t
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hkap, norm_rieszForce_eq (pair_y_ne hw t), zero_add,
    Real.rpow_neg_one, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hr hy) hkap.le

theorem hasDerivAt_v (hw : IsPairOrbit 0 lam N k w) (t : ℝ) :
    HasDerivAt (fun t => (w t 0).2) (pairKappa 0 lam N • rieszForce 0 (w t 0).1) t :=
  (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_phase hw t)

theorem norm_v_le0 (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain 0 k)
    (hw : IsPairOrbit 0 lam N k w) (t : ℝ) :
    ‖(w t 0).2‖ ≤ pairV0 0 lam N k.1 k.2.1 + pairKappa 0 lam N / pairR0 0 lam N k.1 k.2.1 *
      |t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| := by
  set τ := pairTau 0 lam N k.1 k.2.1 k.2.2.2.2
  have hv0 : 0 ≤ pairV0 0 lam N k.1 k.2.1 := by
    simp only [pairV0, ↓reduceIte]
    exact mul_nonneg (Real.sqrt_nonneg _) (hk.2.2.1 rfl).le
  have hτ : ‖(w τ 0).2‖ = pairV0 0 lam N k.1 k.2.1 := by
    rw [(pair_tau_eq hw).1, norm_smul, hk.2.2.2.2.1, mul_one, Real.norm_eq_abs, abs_of_nonneg hv0]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (w t 0).2)
    (fun x _ => (hasDerivAt_v hw x).hasDerivWithinAt)
    (fun x _ => norm_force_le0 hlam hN hk hw x) convex_univ (mem_univ τ) (mem_univ t)
  rw [Real.norm_eq_abs] at this
  calc ‖(w t 0).2‖ ≤ ‖(w τ 0).2‖ + ‖(w t 0).2 - (w τ 0).2‖ := norm_le_insert' _ _
    _ ≤ _ := by rw [hτ]; linarith

/-! ### Closest-approach data, `s = 0` -/

/-- `k ↦ ((r₀ A, v₀ B), τ)` at `s = 0`, explicit. -/
@[expose] def secPoint0 (κ : ℝ) (k : PairParam d) : Phase d × ℝ :=
  ((Real.exp (-(k.1 ^ 2) / (2 * κ)) • k.2.2.1, (Real.sqrt κ * k.2.1) • k.2.2.2.1),
    -(k.2.2.2.2 * Real.exp (-(k.1 ^ 2) / (2 * κ)) / Real.sqrt κ))

theorem secPoint0_eq (k : PairParam d) :
    secPoint0 (pairKappa 0 lam N) k =
      ((pairR0 0 lam N k.1 k.2.1 • k.2.2.1, pairV0 0 lam N k.1 k.2.1 • k.2.2.2.1),
        pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) := by
  simp only [secPoint0, pairR0, pairV0, pairTau, ↓reduceIte]

theorem contDiff_secPoint0 (κ : ℝ) : ContDiff ℝ 1 (secPoint0 (d := d) κ) := by
  unfold secPoint0
  fun_prop

/-- **F1 at `s = 0`.** On the box, `|w 0 0 - w' 0 0| ≤ Lf |k - k'|`. -/
theorem central_fwd_lip0 (hlam : 0 < lam) (hN : 0 < N) {Kp Ku : Set ℝ} (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    ∃ Lf : ℝ, ∀ k ∈ kSet d Kp Ku a b, ∀ k' ∈ kSet d Kp Ku a b, ∀ w w' : ℝ → Config d 2,
      IsPairOrbit 0 lam N k w → IsPairOrbit 0 lam N k' w' →
      dist (w 0 0) (w' 0 0) ≤ Lf * dist k k' := by
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hKp0 hKu
  have hkap := pairKappa_pos (s := 0) hlam hN
  set κ := pairKappa 0 lam N
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hkap
  obtain ⟨Ls, hLs⟩ := KineticRiesz.Impl.LaneG.Failure.exists_lipschitzOnWith_of_open isOpen_univ
    (contDiff_secPoint0 (d := d) κ).contDiffOn (isCompact_kSet hKp hKu a b) (subset_univ _)
  set rmin := Real.exp (-(pmax ^ 2) / (2 * κ))
  have hrmin : 0 < rmin := Real.exp_pos _
  set T := U / Real.sqrt κ
  set V := Real.sqrt κ * b + κ / rmin * (4 * T)
  set R := 1 + V * (4 * T) + V
  set Cs : Set (Phase d) := {Y | rmin ≤ ‖Y.1‖ ∧ ‖Y‖ ≤ R}
  obtain ⟨L, hL⟩ := relField_lipschitz (d := d) κ 0 hrmin R
  have hCr : ∀ Y ∈ Cs, (Y.1, -Y.2) ∈ Cs := fun Y hY => by
    refine ⟨hY.1, ?_⟩
    have : ‖((Y.1, -Y.2) : Phase d)‖ = ‖Y‖ := by simp [Prod.norm_def, norm_neg]
    rw [this]; exact hY.2
  set G := Real.exp (L * (2 * T))
  set M := V + κ / rmin
  -- per-orbit facts on the box
  have hfacts : ∀ k ∈ kSet d Kp Ku a b, ∀ w : ℝ → Config d 2, IsPairOrbit 0 lam N k w →
      |pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ T ∧ rmin ≤ pairR0 0 lam N k.1 k.2.1 ∧
      (∀ t, |t| ≤ 3 * T → ‖(w t 0).2‖ ≤ V) ∧ (∀ t, |t| ≤ 3 * T → w t 0 ∈ Cs) ∧
      (∀ t ∈ Icc (-(3 * T)) (3 * T), ‖relField κ 0 (w t 0)‖ ≤ M) := by
    intro k hkK w hw
    have hk := domain0 hKp0 ha hkK
    obtain ⟨hp, he, -, -, hu, -⟩ := mem_kSet.1 hkK
    have hpI := hKpI hp
    have hU := hKuU _ hu
    have hp0 : 0 < k.1 := hKp0 hp
    have hr0 : 0 < pairR0 0 lam N k.1 k.2.1 :=
      pairR0_pos (s := 0) hlam hN (e := k.2.1) hp0 (fun h => (lt_irrefl _ h).elim) le_rfl
    have hr1 : pairR0 0 lam N k.1 k.2.1 ≤ 1 := by
      simp only [pairR0, ↓reduceIte]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hrm : rmin ≤ pairR0 0 lam N k.1 k.2.1 := by
      simp only [pairR0, ↓reduceIte, rmin]
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
      nlinarith [hpI.2]
    have hτ : |pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ T := by
      simp only [pairTau, ↓reduceIte, abs_neg, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos hr0]
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hr1).trans hU)
        hsk.le
    have hT : 0 ≤ T := (abs_nonneg _).trans hτ
    have hv0 : pairV0 0 lam N k.1 k.2.1 ≤ Real.sqrt κ * b := by
      simp only [pairV0, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left he.2 hsk.le
    have hκr : κ / pairR0 0 lam N k.1 k.2.1 ≤ κ / rmin :=
      div_le_div_of_nonneg_left hkap.le hrmin hrm
    have hvel : ∀ t, |t| ≤ 3 * T → ‖(w t 0).2‖ ≤ V := fun t ht => by
      have h1 := norm_v_le0 hlam hN hk hw t
      have h2 : |t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ 4 * T := by
        linarith [abs_sub t (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)]
      calc ‖(w t 0).2‖ ≤ _ := h1
        _ ≤ Real.sqrt κ * b + κ / rmin * (4 * T) :=
            add_le_add hv0 (mul_le_mul hκr h2 (abs_nonneg _) (by positivity))
    have hV : 0 ≤ V := (norm_nonneg _).trans (hvel 0 (by simp; positivity))
    refine ⟨hτ, hrm, hvel, fun t ht => ⟨hrm.trans (norm_y_ge0 hlam hN hk hw t),
      norm_prod_le_iff.2 ⟨?_, ?_⟩⟩, fun t ht => ?_⟩
    · -- position bound on the window through `τ`
      set τ := pairTau 0 lam N k.1 k.2.1 k.2.2.2.2
      have hτS : τ ∈ Icc (-(3 * T)) (3 * T) := by
        constructor <;> linarith [abs_le.1 hτ]
      have htS : t ∈ Icc (-(3 * T)) (3 * T) := abs_le.1 ht
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (w t 0).1)
        (s := Icc (-(3 * T)) (3 * T))
        (fun x _ => (pair_hasDerivAt hw.1 0 1 (by decide) x).1.hasDerivWithinAt)
        (fun x hx => hvel x (abs_le.2 hx)) (convex_Icc _ _) hτS htS
      have hyτ : ‖(w τ 0).1‖ = pairR0 0 lam N k.1 k.2.1 := by
        rw [(pair_tau_eq hw).1, norm_smul, hk.2.2.2.1, mul_one, Real.norm_eq_abs,
          abs_of_pos hr0]
      have h2 : ‖t - τ‖ ≤ 4 * T := by
        rw [Real.norm_eq_abs]; linarith [abs_sub t τ]
      calc ‖(w t 0).1‖ ≤ ‖(w τ 0).1‖ + ‖(w t 0).1 - (w τ 0).1‖ := norm_le_insert' _ _
        _ ≤ 1 + V * (4 * T) := by
            rw [hyτ]; nlinarith [mul_le_mul_of_nonneg_left h2 hV]
        _ ≤ R := le_add_of_nonneg_right hV
    · have := hvel t ht
      have : 0 ≤ 1 + V * (4 * T) := by positivity
      linarith
    · refine norm_prod_le_iff.2 ⟨(hvel t (abs_le.2 ht)).trans (le_add_of_nonneg_right
        (div_nonneg hkap.le hrmin.le)), ?_⟩
      exact (norm_force_le0 hlam hN hk hw t).trans (hκr.trans (le_add_of_nonneg_left hV))
  refine ⟨(M + 1) * Ls * G, fun k hkK k' hkK' w w' hw hw' => ?_⟩
  obtain ⟨hτ, -, -, hC, hspd⟩ := hfacts k hkK w hw
  obtain ⟨hτ', -, -, hC', -⟩ := hfacts k' hkK' w' hw'
  set τ := pairTau 0 lam N k.1 k.2.1 k.2.2.2.2
  set τ' := pairTau 0 lam N k'.1 k'.2.1 k'.2.2.2.2
  have hT : 0 ≤ T := (abs_nonneg _).trans hτ
  have hsec := hLs.dist_le_mul k hkK k' hkK'
  rw [secPoint0_eq (lam := lam) (N := N), secPoint0_eq (lam := lam) (N := N),
    ← (pair_tau_eq hw).1, ← (pair_tau_eq hw').1] at hsec
  have hc : dist (w τ 0) (w' τ' 0) ≤ Ls * dist k k' := (dist_fst_le' _ _).trans hsec
  have hτd : |τ - τ'| ≤ Ls * dist k k' := by
    rw [← Real.dist_eq]; exact (dist_snd_le' _ _).trans hsec
  have hγ : ∀ t, HasDerivAt (fun t => w (t + τ') 0) (relField κ 0 (w (t + τ') 0)) t :=
    fun t => (hasDerivAt_phase hw (t + τ')).comp_add_const t τ'
  have hγ' : ∀ t, HasDerivAt (fun t => w' (t + τ') 0) (relField κ 0 (w' (t + τ') 0)) t :=
    fun t => (hasDerivAt_phase hw' (t + τ')).comp_add_const t τ'
  have hwin : ∀ t ∈ Icc (-(2 * T)) (2 * T), |t + τ'| ≤ 3 * T := fun t ht => by
    have := abs_add_le t τ'
    have : |t| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    linarith
  have hgr := gronwall_two hL hCr hγ hγ' (T := 2 * T)
    (fun t ht => hC _ (hwin t ht)) (fun t ht => hC' _ (hwin t ht)) (-τ')
    ⟨by linarith [le_abs_self τ', hτ'], by linarith [neg_le_abs τ', hτ']⟩
  simp only [neg_add_cancel, zero_add] at hgr
  have hM : ‖w τ' 0 - w τ 0‖ ≤ M * ‖τ' - τ‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => w t 0)
      (s := Icc (-(3 * T)) (3 * T)) (fun x _ => (hasDerivAt_phase hw x).hasDerivWithinAt)
      hspd (convex_Icc _ _) ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩
      ⟨by linarith [neg_abs_le τ'], by linarith [le_abs_self τ']⟩
  rw [Real.norm_eq_abs] at hM
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hspd 0 ⟨by linarith, by linarith⟩)
  have hLs0 : 0 ≤ (Ls : ℝ) := Ls.2
  have hstart : dist (w τ' 0) (w' τ' 0) ≤ (M + 1) * Ls * dist k k' := by
    calc dist (w τ' 0) (w' τ' 0) ≤ dist (w τ' 0) (w τ 0) + dist (w τ 0) (w' τ' 0) :=
          dist_triangle _ _ _
      _ ≤ M * |τ' - τ| + Ls * dist k k' := add_le_add (by rw [dist_eq_norm]; exact hM) hc
      _ ≤ M * (Ls * dist k k') + Ls * dist k k' := by
          rw [abs_sub_comm]; gcongr
      _ = (M + 1) * Ls * dist k k' := by ring
  calc dist (w 0 0) (w' 0 0) ≤ dist (w τ' 0) (w' τ' 0) * G := hgr
    _ ≤ (M + 1) * Ls * dist k k' * G := mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le
    _ = (M + 1) * Ls * G * dist k k' := by ring

/-! ### `k ↦ q` at `s = 0`, continuity on `Q'`, a.e. support -/

theorem continuousOn_qParam0 {Kp Ku : Set ℝ} {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (qParam (d := d) 0) (kSet d Kp Ku a b) := by
  have hθ : ContinuousOn (fun k : PairParam d => PairAngle.thetaLog k.2.1) (kSet d Kp Ku a b) :=
    PairThetaRange.continuousOn_thetaLog.comp (by fun_prop : Continuous fun k : PairParam d =>
      k.2.1).continuousOn fun k hk => mem_Ici.2 (ha.le.trans (mem_kSet.1 hk).2.1.1)
  have hc : ContinuousOn (fun k : PairParam d => Real.cos (pairTheta 0 k.2.1)) (kSet d Kp Ku a b) := by
    simp only [pairTheta, ↓reduceIte]; exact Real.continuous_cos.comp_continuousOn hθ
  have hsn : ContinuousOn (fun k : PairParam d => Real.sin (pairTheta 0 k.2.1)) (kSet d Kp Ku a b) := by
    simp only [pairTheta, ↓reduceIte]; exact Real.continuous_sin.comp_continuousOn hθ
  have hA : Continuous (fun k : PairParam d => k.2.2.1) := by fun_prop
  have hB : Continuous (fun k : PairParam d => k.2.2.2.1) := by fun_prop
  have hu : Continuous (fun k : PairParam d => k.2.2.2.2) := by fun_prop
  unfold qParam pairNMinus pairNPlus
  exact continuous_fst.continuousOn.prodMk (((hc.neg.smul hA.continuousOn).add
    (hsn.smul hB.continuousOn)).prodMk (((hc.smul hA.continuousOn).add
      (hsn.smul hB.continuousOn)).prodMk hu.continuousOn))

theorem continuousOn_of_qParam0 {Z : Type*} [PseudoMetricSpace Z] {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a)
    {F : ℝ × Pos d × Pos d × ℝ → Z} {L : ℝ}
    (hF : ∀ k ∈ kSet d Kp Ku a b, ∀ k' ∈ kSet d Kp Ku a b,
      dist (F (qParam 0 k)) (F (qParam 0 k')) ≤ L * dist k k') :
    ContinuousOn F (qParam 0 '' kSet d Kp Ku a b) := by
  set K := kSet d Kp Ku a b
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_kSet hKp hKu a b)
  set e : K → ℝ × Pos d × Pos d × ℝ := fun k => qParam 0 k.1
  have he : Continuous e :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_qParam0 (Kp := Kp) (Ku := Ku) ha)
  have hinj : Function.Injective e := fun k k' h => by
    have hk := domain0 hKp0 ha k.2
    have hk' := domain0 hKp0 ha k'.2
    simp only [e, qParam, Prod.mk.injEq] at h
    exact Subtype.ext (PairUnique.pairParam_eq le_rfl hk hk' h.1 h.2.1 h.2.2.1 h.2.2.2)
  have hemb := (he.isClosedEmbedding hinj).isInducing
  have himg : e '' univ = qParam 0 '' K := by ext q; simp [e]
  rw [← himg, hemb.continuousOn_image_iff, continuousOn_univ]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun k k' => ?_).continuous
  exact (hF k.1 k.2 k'.1 k'.2).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)

theorem pairCentral_qParam0 (hlam : 0 < lam) (hN : 1 ≤ N) (hk : IsPairParamDomain 0 k) :
    ∃ w, IsPairOrbit 0 lam N k w ∧ pairCentral 0 lam N (qParam 0 k) = w 0 := by
  obtain ⟨w, hw⟩ := exists_isPairOrbit (N := N) le_rfl hlam (by omega) k hk
  have hex : ∃ z : Config d 2, ∃ k' : PairParam d, IsPairParamDomain 0 k' ∧
      k'.1 = (qParam 0 k).1 ∧ pairNMinus 0 k' = (qParam 0 k).2.1 ∧
      pairNPlus 0 k' = (qParam 0 k).2.2.1 ∧ k'.2.2.2.2 = (qParam 0 k).2.2.2 ∧
      ∃ w, IsPairOrbit 0 lam N k' w ∧ w 0 = z :=
    ⟨w 0, k, hk, rfl, rfl, rfl, rfl, w, hw, rfl⟩
  obtain ⟨k', hk', h1, hm, hp, hu, w', hw', hz⟩ := Classical.choose_spec hex
  have hkk : k' = k := PairUnique.pairParam_eq le_rfl hk' hk h1 hm hp hu
  subst hkk
  refine ⟨w', hw', ?_⟩
  have heq : pairCentral 0 lam N (qParam 0 k') = Classical.choose hex := by
    unfold pairCentral
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq, ← hz]

/-- F3 at `s = 0`. -/
theorem ae_mem_Q0 {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {ε : ℝ} {Kp Ku : Set ℝ}
    (hπ : Measurable π) (hϑ : Measurable ϑ) (hKp0 : Kp ⊆ Ioi 0)
    (hπK : ∀ x, π x ≠ 0 → x ∈ Kp) (hϑK : ∀ x, ϑ x ≠ 0 → x ∈ Ku) (hg : Measurable g)
    (hε : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 →
      |inner ℝ a (srcS d b)| ≤ 2 * ε)
    {a b : ℝ} (hab : ∀ e, 0 < e → |Real.cos (2 * pairTheta 0 e)| ≤ 2 * ε → e ∈ Icc a b) :
    ∀ᵐ q ∂(pairParamLaw π ϑ g), q ∈ qParam 0 '' kSet d Kp Ku a b := by
  have h1 : ∀ᵐ q ∂(pairParamLaw π ϑ g), q.1 ∈ Kp := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_fst.ae (PairLaw.ae_mem_of_ne hπ hπK)
  have h2 : ∀ᵐ q ∂(pairParamLaw π ϑ g), ‖q.2.1‖ = 1 ∧ g q.2.1 ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (PairLaw.ae_capLawm hg))
  have h3 : ∀ᵐ q ∂(pairParamLaw π ϑ g),
      ‖(srcS d).symm q.2.2.1‖ = 1 ∧ g ((srcS d).symm q.2.2.1) ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (PairLaw.ae_capLawm_srcS hg)))
  have h4 : ∀ᵐ q ∂(pairParamLaw π ϑ g), q.2.2.2 ∈ Ku := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (PairLaw.ae_mem_of_ne hϑ hϑK)))
  filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
  obtain ⟨hm, hgm⟩ := hq2
  obtain ⟨hn', hgn'⟩ := hq3
  have hS : srcS d ((srcS d).symm q.2.2.1) = q.2.2.1 := (srcS d).apply_symm_apply _
  have hpl : ‖q.2.2.1‖ = 1 := by rw [← hS, LinearIsometryEquiv.norm_map, hn']
  have hcq : |inner ℝ q.2.1 q.2.2.1| ≤ 2 * ε := by
    have := hcap q.2.1 ((srcS d).symm q.2.2.1) hm hn' hgm hgn'
    rwa [hS] at this
  obtain ⟨k, hk, hk1, hk2, hk3, hk4⟩ := PairCentralSpec.exists_pairParam (u₀ := q.2.2.2) le_rfl
    (hKp0 hq1) hm hpl (hcq.trans_lt hε)
  have hcos : |Real.cos (2 * pairTheta 0 k.2.1)| ≤ 2 * ε := by
    have := PairCompact.inner_pairNMinus_pairNPlus 0 k hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2
    rw [hk2, hk3] at this
    rw [← abs_neg, ← this]
    exact hcq
  have he := hab k.2.1 (hk.2.2.1 rfl) hcos
  refine ⟨k, mem_kSet.2 ⟨hk1 ▸ hq1, he, hk.2.2.2.1, hk.2.2.2.2.1, hk4 ▸ hq4, hk.2.2.2.2.2⟩, ?_⟩
  simp only [qParam, hk1, hk2, hk3, hk4]

/-- **I1-M, branch `s = 0`.** -/
theorem i1m_zero (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ) (hlam : 0 < lam)
    (N : ℕ) (hN : 1 ≤ N) :
    AEMeasurable (pairCentral 0 lam N) (pairParamLaw δ.π δ.ϑ δ.g) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, -, -, hπc, hπI, hϑs, -, -, hϑc, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd
  have hKp := hπc.isCompact
  have hKu := hϑc.isCompact
  have hπK : ∀ x, δ.π x ≠ 0 → x ∈ tsupport δ.π := fun x hx => subset_tsupport _ hx
  have hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ tsupport δ.ϑ := fun x hx => subset_tsupport _ hx
  obtain ⟨a, b, ha, hab⟩ := PairCompact.exists_Icc_zero hε₂
  have hae := ae_mem_Q0 (d := d) hπs.continuous.measurable hϑs.continuous.measurable
    hπI hπK hϑK hgs.continuous.measurable hε₂
    (fun a' b' ha' hb' hga hgb => hcap a' b' ha' hb' (hgU _ hga) (hgU _ hgb)) hab
  obtain ⟨Lf, hLf⟩ := central_fwd_lip0 (d := d) (lam := lam) (N := N) hlam (by omega) hKp hπI hKu
    (b := b) ha
  have hcont : ContinuousOn (pairCentral 0 lam N)
      (qParam 0 '' kSet d (tsupport δ.π) (tsupport δ.ϑ) a b) := by
    refine continuousOn_of_qParam0 hKp hπI hKu ha (L := Lf) fun k hkK k' hkK' => ?_
    obtain ⟨w, hw, hcw⟩ := pairCentral_qParam0 hlam hN (domain0 hπI ha hkK)
    obtain ⟨w', hw', hcw'⟩ := pairCentral_qParam0 hlam hN (domain0 hπI ha hkK')
    rw [hcw, hcw']
    exact (PairI1M.dist_config_le hw hw' 0).trans (hLf k hkK k' hkK' w w' hw hw')
  have hQc : IsCompact (qParam 0 '' kSet d (tsupport δ.π) (tsupport δ.ϑ) a b) :=
    (isCompact_kSet hKp hKu a b).image_of_continuousOn (continuousOn_qParam0 ha)
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hcont.aemeasurable hQc.isClosed.measurableSet

/-- **I1-M** (statement byte-identical to Workers/G/shared/I1M.lean.txt, 4ee5efad). -/
theorem i1m :
  ∀ (d : ℕ) (s : ℝ) (δ : FailData d), 2 ≤ d → ((0 < s ∧ s < d) ∨ s = 0) → IsFailData d s δ →
    ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
      AEMeasurable (pairCentral s lam N) (pairParamLaw δ.π δ.ϑ δ.g) := by
  intro d s δ hd hs hδ lam hlam N hN
  rcases hs with ⟨hs, -⟩ | rfl
  · exact PairI1M.i1m_pos δ hd hs hδ hlam N hN
  · exact i1m_zero δ hd hδ hlam N hN

end KineticRiesz.Impl.LaneD.PairI1M0
