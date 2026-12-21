module

public import KineticRiesz.Impl.LaneD.PairInverse

/-!
# th:failure (i), I1-pos step F1 (part of Fi3b): forward Lipschitz dependence on the parameters

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (session 13, F1); route PRD-55.
Needed because the law `μ.map Φ` of the central phase `Φ = centralOne` is only meaningful when `Φ`
is a.e. measurable; F1 + the homeomorphism `k ↔ q` (F2) give continuity of `Φ` on an a.e.-full
compact set.

Source l.5841-5866 (closest approach `(r₀ A, v₀ B)` at `t = τ`).

* `secPoint`: `k ↦ ((r₀ A, v₀ B), τ)`, `C¹` on `{p > 0, 0 < η < 1}` (`s > 0`);
* `central_fwd_lip`: on the parameter box, `|w 0 0 - w' 0 0| ≤ Lf |k - k'|`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairForward

open Set Metric KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneD.PairSection
open KineticRiesz.Impl.LaneD.PairInverse

/-- The closest-approach phase and time of the parameters `k`, explicit form for `s > 0`. -/
@[expose] def secPoint {d : ℕ} (s κ : ℝ) (k : PairParam d) : Phase d × ℝ :=
  (((2 * κ / (s * k.1 ^ 2 * k.2.1)) ^ (1 / s) • k.2.2.1,
      (k.1 * Real.sqrt (1 - k.2.1)) • k.2.2.2.1),
    -((2 * κ / (s * k.1 ^ 2 * k.2.1)) ^ (1 / s) * k.2.2.2.2 / k.1))

variable {d : ℕ} {s lam : ℝ} {N : ℕ}

theorem secPoint_eq (hs : 0 < s) (k : PairParam d) :
    secPoint s (pairKappa s lam N) k =
      ((pairR0 s lam N k.1 k.2.1 • k.2.2.1, pairV0 s lam N k.1 k.2.1 • k.2.2.2.1),
        pairTau s lam N k.1 k.2.1 k.2.2.2.2) := by
  simp only [secPoint, pairR0, pairV0, pairTau, ite_s hs]

theorem contDiffOn_secPoint (hs : 0 < s) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (secPoint (d := d) s κ) {k : PairParam d | 0 < k.1 ∧ 0 < k.2.1 ∧ k.2.1 < 1} := by
  intro k hk
  refine ContDiffAt.contDiffWithinAt ?_
  have hp : ContDiffAt ℝ 1 (fun k : PairParam d => k.1) k := by fun_prop
  have he : ContDiffAt ℝ 1 (fun k : PairParam d => k.2.1) k := by fun_prop
  have hA : ContDiffAt ℝ 1 (fun k : PairParam d => k.2.2.1) k := by fun_prop
  have hB : ContDiffAt ℝ 1 (fun k : PairParam d => k.2.2.2.1) k := by fun_prop
  have hu : ContDiffAt ℝ 1 (fun k : PairParam d => k.2.2.2.2) k := by fun_prop
  have hden : s * k.1 ^ 2 * k.2.1 ≠ 0 := by have := hk.1; have := hk.2.1; positivity
  have hX : ContDiffAt ℝ 1 (fun k : PairParam d => 2 * κ / (s * k.1 ^ 2 * k.2.1)) k :=
    contDiffAt_const.div ((contDiffAt_const.mul (hp.pow 2)).mul he) hden
  have hXpos : 0 < 2 * κ / (s * k.1 ^ 2 * k.2.1) := by have := hk.1; have := hk.2.1; positivity
  have hr : ContDiffAt ℝ 1 (fun k : PairParam d => (2 * κ / (s * k.1 ^ 2 * k.2.1)) ^ (1 / s)) k :=
    hX.rpow_const_of_ne hXpos.ne'
  have hv : ContDiffAt ℝ 1 (fun k : PairParam d => k.1 * Real.sqrt (1 - k.2.1)) k :=
    hp.mul ((contDiffAt_const.sub he).sqrt (by linarith [hk.2.2]))
  unfold secPoint
  exact ((hr.smul hA).prodMk (hv.smul hB)).prodMk ((hr.mul hu).div hp hk.1.ne').neg

/-- The parameter box (closed and bounded, inside `{p > 0, 0 < η < 1}`). -/
@[expose] def kBox (d : ℕ) (pmin pmax a b U : ℝ) : Set (PairParam d) :=
  {k | k.1 ∈ Icc pmin pmax ∧ k.2.1 ∈ Icc a b ∧ ‖k.2.2.1‖ ≤ 1 ∧ ‖k.2.2.2.1‖ ≤ 1 ∧ |k.2.2.2.2| ≤ U}

theorem isCompact_kBox (pmin pmax a b U : ℝ) : IsCompact (kBox d pmin pmax a b U) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · have f1 : Continuous (fun k : PairParam d => k.1) := by fun_prop
    have f2 : Continuous (fun k : PairParam d => k.2.1) := by fun_prop
    have f3 : Continuous (fun k : PairParam d => ‖k.2.2.1‖) := by fun_prop
    have f4 : Continuous (fun k : PairParam d => ‖k.2.2.2.1‖) := by fun_prop
    have f5 : Continuous (fun k : PairParam d => |k.2.2.2.2|) := by fun_prop
    exact ((isClosed_le continuous_const f1).inter (isClosed_le f1 continuous_const)).inter
      (((isClosed_le continuous_const f2).inter (isClosed_le f2 continuous_const)).inter
        ((isClosed_le f3 continuous_const).inter ((isClosed_le f4 continuous_const).inter
          (isClosed_le f5 continuous_const))))
  · refine (isBounded_closedBall (x := (0 : PairParam d))
      (r := max (max |pmin| |pmax|) (max (max |a| |b|) (max 1 U)))).subset fun k hk => ?_
    rw [mem_closedBall_zero_iff]
    obtain ⟨hp, he, hA, hB, hu⟩ := hk
    have h1 : ‖k.1‖ ≤ max |pmin| |pmax| := by
      rw [Real.norm_eq_abs, abs_le']
      constructor
      · exact hp.2.trans ((le_abs_self _).trans (le_max_right _ _))
      · exact (neg_le_neg hp.1).trans ((neg_le_abs _).trans (le_max_left _ _))
    have h2 : ‖k.2.1‖ ≤ max |a| |b| := by
      rw [Real.norm_eq_abs, abs_le']
      constructor
      · exact he.2.trans ((le_abs_self _).trans (le_max_right _ _))
      · exact (neg_le_neg he.1).trans ((neg_le_abs _).trans (le_max_left _ _))
    refine norm_prod_le_iff.2 ⟨h1.trans (le_max_left _ _), norm_prod_le_iff.2
      ⟨h2.trans ((le_max_left _ _).trans (le_max_right _ _)), norm_prod_le_iff.2
        ⟨hA.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
          norm_prod_le_iff.2 ⟨hB.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
            (le_max_right _ _))), ?_⟩⟩⟩⟩
    rw [Real.norm_eq_abs]
    exact hu.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- **F1.** On the parameter box, the time-`0` member-`0` phase is Lipschitz in `k`. -/
theorem central_fwd_lip (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) {pmin pmax a b U : ℝ}
    (hpmin : 0 < pmin) (ha : 0 < a) (hb : b < 1) :
    ∃ Lf : ℝ, ∀ (k k' : PairParam d) (w w' : ℝ → Config d 2),
      IsPairParamDomain s k → IsPairParamDomain s k' →
      IsPairOrbit s lam N k w → IsPairOrbit s lam N k' w' →
      k.1 ∈ Icc pmin pmax → k.2.1 ∈ Icc a b → |k.2.2.2.2| ≤ U →
      k'.1 ∈ Icc pmin pmax → k'.2.1 ∈ Icc a b → |k'.2.2.2.2| ≤ U →
      dist (w 0 0) (w' 0 0) ≤ Lf * dist k k' := by
  obtain ⟨rmin, rmax, vmin, hrmin, -, hbox⟩ := box_bounds hs hlam hN (pmax := pmax) hpmin ha hb
  have hkap := pairKappa_pos (s := s) hlam hN
  set κ := pairKappa s lam N
  have hKU : kBox d pmin pmax a b U ⊆ {k : PairParam d | 0 < k.1 ∧ 0 < k.2.1 ∧ k.2.1 < 1} :=
    fun k hk => ⟨hpmin.trans_le hk.1.1, ha.trans_le hk.2.1.1, hk.2.1.2.trans_lt hb⟩
  have hUo : IsOpen {k : PairParam d | 0 < k.1 ∧ 0 < k.2.1 ∧ k.2.1 < 1} := by
    have f1 : Continuous (fun k : PairParam d => k.1) := by fun_prop
    have f2 : Continuous (fun k : PairParam d => k.2.1) := by fun_prop
    exact (isOpen_lt continuous_const f1).inter ((isOpen_lt continuous_const f2).inter
      (isOpen_lt f2 continuous_const))
  obtain ⟨Ls, hLs⟩ := KineticRiesz.Impl.LaneG.Failure.exists_lipschitzOnWith_of_open hUo
    (contDiffOn_secPoint (d := d) hs hkap) (isCompact_kBox pmin pmax a b U) hKU
  set T := rmax * U / pmin
  set R := rmax + pmax * (4 * T) + pmax
  set Cs : Set (Phase d) := {Y | rmin ≤ ‖Y.1‖ ∧ ‖Y‖ ≤ R}
  obtain ⟨L, hL⟩ := relField_lipschitz (d := d) κ s hrmin R
  have hCr : ∀ Y ∈ Cs, (Y.1, -Y.2) ∈ Cs := fun Y hY => by
    refine ⟨hY.1, ?_⟩
    have : ‖((Y.1, -Y.2) : Phase d)‖ = ‖Y‖ := by simp [Prod.norm_def, norm_neg]
    rw [this]; exact hY.2
  set G := Real.exp (L * (2 * T))
  set M := pmax + κ * rmin ^ (-(s + 1))
  refine ⟨(M + 1) * Ls * G, ?_⟩
  intro k k' w w' hk hk' hw hw' hp he hu hp' he' hu'
  obtain ⟨h1, h2, -⟩ := hbox k.1 k.2.1 hp he
  obtain ⟨h1', h2', -⟩ := hbox k'.1 k'.2.1 hp' he'
  have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
  have hr' := pairR0_pos (s := s) hlam hN hk'.1 (fun h => (hk'.2.1 h).1) hs.le
  have hτ := abs_pairTau_le hs hpmin hp.1 hr.le h2 hu
  have hτ' := abs_pairTau_le hs hpmin hp'.1 hr'.le h2' hu'
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2
  set τ' := pairTau s lam N k'.1 k'.2.1 k'.2.2.2.2
  have hpm : 0 ≤ pmax := hk.1.le.trans hp.2
  have hT : 0 ≤ T := (abs_nonneg _).trans hτ
  have hδ : 0 ≤ dist k k' := dist_nonneg
  -- the closest-approach data are Lipschitz in `k`
  have hmemk : k ∈ kBox d pmin pmax a b U := ⟨hp, he, hk.2.2.2.1.le, hk.2.2.2.2.1.le, hu⟩
  have hmemk' : k' ∈ kBox d pmin pmax a b U := ⟨hp', he', hk'.2.2.2.1.le, hk'.2.2.2.2.1.le, hu'⟩
  have hsec := hLs.dist_le_mul k hmemk k' hmemk'
  rw [secPoint_eq (lam := lam) (N := N) hs, secPoint_eq (lam := lam) (N := N) hs,
    ← (pair_tau_eq hw).1, ← (pair_tau_eq hw').1] at hsec
  have hc : dist (w τ 0) (w' τ' 0) ≤ Ls * dist k k' := (dist_fst_le' _ _).trans hsec
  have hτd : |τ - τ'| ≤ Ls * dist k k' := by
    rw [← Real.dist_eq]; exact (dist_snd_le' _ _).trans hsec
  -- orbits stay in `Cs` on `|t| ≤ 3T`
  have hin : ∀ (k : PairParam d) (w : ℝ → Config d 2), IsPairParamDomain s k →
      IsPairOrbit s lam N k w → k.1 ∈ Icc pmin pmax → k.2.1 ∈ Icc a b → |k.2.2.2.2| ≤ U →
      ∀ t, |t| ≤ 3 * T → w t 0 ∈ Cs := by
    intro k w hk hw hp he hu t ht
    obtain ⟨h1, h2, -⟩ := hbox k.1 k.2.1 hp he
    have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
    have hτ := abs_pairTau_le hs hpmin hp.1 hr.le h2 hu
    refine ⟨h1.trans (norm_y_ge hs hlam hN hk hw t), norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · have hy := norm_y_le hs hlam hN hk hw t
      have htτ : |t - pairTau s lam N k.1 k.2.1 k.2.2.2.2| ≤ 4 * T := by
        linarith [abs_sub t (pairTau s lam N k.1 k.2.1 k.2.2.2.2)]
      calc ‖(w t 0).1‖ ≤ _ := hy
        _ ≤ rmax + pmax * (4 * T) := add_le_add h2 (mul_le_mul hp.2 htτ (abs_nonneg _) hpm)
        _ ≤ R := le_add_of_nonneg_right hpm
    · have := (norm_v_le hs hlam hN hk hw t).trans hp.2
      have : 0 ≤ rmax + pmax * (4 * T) := add_nonneg (hr.le.trans h2) (by positivity)
      linarith
  -- Gronwall from `τ'` to `0` on the time-shifted curves
  have hγ : ∀ t, HasDerivAt (fun t => w (t + τ') 0) (relField κ s (w (t + τ') 0)) t :=
    fun t => (hasDerivAt_phase hw (t + τ')).comp_add_const t τ'
  have hγ' : ∀ t, HasDerivAt (fun t => w' (t + τ') 0) (relField κ s (w' (t + τ') 0)) t :=
    fun t => (hasDerivAt_phase hw' (t + τ')).comp_add_const t τ'
  have hwin : ∀ t ∈ Icc (-(2 * T)) (2 * T), |t + τ'| ≤ 3 * T := fun t ht => by
    have := abs_add_le t τ'
    have : |t| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    linarith
  have hgr := gronwall_two hL hCr hγ hγ' (T := 2 * T)
    (fun t ht => hin k w hk hw hp he hu _ (hwin t ht))
    (fun t ht => hin k' w' hk' hw' hp' he' hu' _ (hwin t ht)) (-τ')
    ⟨by linarith [le_abs_self τ', (hτ' : |τ'| ≤ T)], by linarith [neg_le_abs τ', (hτ' : |τ'| ≤ T)]⟩
  simp only [neg_add_cancel, zero_add] at hgr
  have hM : ‖w τ' 0 - w τ 0‖ ≤ M * |τ' - τ| := by
    refine (norm_phase_sub_le hs hlam hN hk hw τ' τ).trans (mul_le_mul_of_nonneg_right ?_
      (abs_nonneg _))
    exact add_le_add hp.2 (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hrmin h1 (by linarith)) hkap.le)
  have hMnn : 0 ≤ M := add_nonneg hpm (mul_nonneg hkap.le (Real.rpow_nonneg hrmin.le _))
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

end KineticRiesz.Impl.LaneD.PairForward
