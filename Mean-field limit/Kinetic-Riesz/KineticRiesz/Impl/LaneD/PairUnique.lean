module

public import KineticRiesz.LaneG.FailureFlow
public import KineticRiesz.Impl.LaneD.PairCompact

/-!
# th:failure (i), I1-pos step L1 (part of Fi4): a.e. uniqueness of the central pair phase

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (L1); route PRD-55 (L1 is
route-independent). Consumer: the I1-pos assembly (Fi4, L6) and I1-log (Fi5): the a.e. premise of
I1-pos/I1-log determines `Ψ q` uniquely, so the law of the central phase does not depend on `Ψ`.

Source l.5841-5853 (parameters `(p, η, A, B, u₀)`, `n± = ±cos θ A + sin θ B`), eq:angle l.5858-5860
and l.5896-5898 (`θ` strictly monotone in `η` resp. `b`), l.6017-6020.

* `isGroupOrbit_eq`: two collision-free group orbits that agree at one time agree everywhere
  (the pair field is `C¹` off collisions, hence Lipschitz on compact collision-free sets; reuse of
  G's staged `exists_lipschitzOnWith_of_open`, FailureFlow);
* `isPairOrbit_eq`: the isolated pair orbit with parameters `k` is unique;
* `pairTheta_mem`, `pairTheta_inj`: `θ ∈ (0, π/2)` on the parameter domain, and `θ` is injective there;
* `pairParam_eq`: `k` is determined by `(p, n₋, n₊, u₀)`;
* `spec_eq`: the central-phase spec (shared text of I1-pos/I1-log) determines the phase.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairUnique

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneD.PairThetaRange

/-- Two collision-free group orbits (same coupling) that agree at one time are equal. -/
theorem isGroupOrbit_eq {d m : ℕ} {s c : ℝ} {w w' : ℝ → Config d m} (hw : IsGroupOrbit s c w)
    (hw' : IsGroupOrbit s c w') {t₀ : ℝ} (h0 : w t₀ = w' t₀) : w = w' := by
  funext t
  obtain ⟨A, B, ht, ht₀⟩ : ∃ A B : ℝ, t ∈ Ioo A B ∧ t₀ ∈ Ioo A B :=
    ⟨min t t₀ - 1, max t t₀ + 1, ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩,
      ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩⟩
  have hc : Continuous w := continuous_iff_continuousAt.2 fun u => (hw.2 u).continuousAt
  have hc' : Continuous w' := continuous_iff_continuousAt.2 fun u => (hw'.2 u).continuousAt
  have hK : IsCompact (w '' Icc A B ∪ w' '' Icc A B) :=
    (isCompact_Icc.image hc).union (isCompact_Icc.image hc')
  have hKU : w '' Icc A B ∪ w' '' Icc A B ⊆ {Z | NoCollision Z} := by
    rintro _ (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩)
    exacts [hw.1 u, hw'.1 u]
  obtain ⟨L, hL⟩ := KineticRiesz.Impl.LaneG.Failure.exists_lipschitzOnWith_of_open
    (isOpen_noCollision d m) (contDiffOn_pairField_riesz c s) hK hKU
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => pairField c (rieszForce s))
    (s := fun _ => w '' Icc A B ∪ w' '' Icc A B) (fun _ _ => hL) ht₀
    (fun u hu => ⟨hw.2 u, Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩)
    (fun u hu => ⟨hw'.2 u, Or.inr ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩) h0 ht

/-- The isolated pair orbit with parameters `k` is unique. -/
theorem isPairOrbit_eq {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w w' : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (hw' : IsPairOrbit s lam N k w') : w = w' :=
  isGroupOrbit_eq hw.1 hw'.1 (hw.2.trans hw'.2.symm)

/-- `s > 0`: `θ(η) ∈ (0, π/2)` for `η ∈ (0, 1)`. -/
theorem thetaPos_mem {s η : ℝ} (hs : 0 < s) (hη : η ∈ Ioo (0 : ℝ) 1) :
    PairAngle.thetaPos s η ∈ Ioo 0 (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · have h := integral_lt_of_lt (f := fun _ => (0 : ℝ)) intervalIntegrable_const
      (intervalIntegrable_thetaPos hs ⟨hη.1.le, hη.2⟩) fun u hu =>
        Real.rpow_pos_of_pos ((one_sub_sq_pos hu).trans_le (basePos_ge hs ⟨hη.1.le, hη.2⟩ hu)) _
    simpa [PairAngle.thetaPos] using h
  · rw [← thetaPos_zero s]
    exact strictAntiOn_thetaPos hs ⟨le_rfl, one_pos⟩ ⟨hη.1.le, hη.2⟩ hη.1

/-- `s = 0`: `θ(b) ∈ (0, π/2)` for `b > 0`. -/
theorem thetaLog_mem {b : ℝ} (hb : 0 < b) : PairAngle.thetaLog b ∈ Ioo 0 (Real.pi / 2) := by
  have hI : IntervalIntegrable
      (fun u : ℝ => b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u)) volume 0 1 :=
    intervalIntegrable_of_dom (measurable_thetaLog_integrand b)
      fun _ hu => norm_thetaLog_integrand_le hb.le hu
  refine ⟨?_, ?_⟩
  · have h := integral_lt_of_lt (f := fun _ => (0 : ℝ)) intervalIntegrable_const hI fun u hu => by
      rw [thetaLog_integrand_eq hb hu]
      have hL : 0 < -2 * Real.log u := by linarith [Real.log_neg hu.1 hu.2]
      exact Real.rpow_pos_of_pos (add_pos (one_sub_sq_pos hu) (div_pos hL (pow_pos hb 2))) _
    simpa [PairAngle.thetaLog] using h
  · rw [← integral_dom]
    exact integral_lt_of_lt hI domInt fun u hu => by
      rw [thetaLog_integrand_eq hb hu]
      have hL : 0 < -2 * Real.log u := by linarith [Real.log_neg hu.1 hu.2]
      exact Real.rpow_lt_rpow_of_neg (one_sub_sq_pos hu)
        (lt_add_of_pos_right _ (div_pos hL (pow_pos hb 2))) (by norm_num)

/-- `θ ∈ (0, π/2)` on the parameter domain (`0 ≤ s`). -/
theorem pairTheta_mem {s e : ℝ} (hs : 0 ≤ s) (he1 : 0 < s → 0 < e ∧ e < 1) (he2 : s = 0 → 0 < e) :
    pairTheta s e ∈ Ioo 0 (Real.pi / 2) := by
  rcases hs.lt_or_eq with hs | hs
  · simpa [pairTheta, hs.ne'] using thetaPos_mem hs (he1 hs)
  · simpa [pairTheta, ← hs] using thetaLog_mem (he2 hs.symm)

/-- `θ` is injective on the parameter domain (`0 ≤ s`). -/
theorem pairTheta_inj {s e e' : ℝ} (hs : 0 ≤ s) (he1 : 0 < s → 0 < e ∧ e < 1)
    (he2 : s = 0 → 0 < e) (he1' : 0 < s → 0 < e' ∧ e' < 1) (he2' : s = 0 → 0 < e')
    (h : pairTheta s e = pairTheta s e') : e = e' := by
  rcases hs.lt_or_eq with hs | hs
  · simp only [pairTheta, hs.ne', ite_false] at h
    exact (strictAntiOn_thetaPos hs).injOn ⟨(he1 hs).1.le, (he1 hs).2⟩
      ⟨(he1' hs).1.le, (he1' hs).2⟩ h
  · subst hs
    simp only [pairTheta, ite_true] at h
    exact strictMonoOn_thetaLog.injOn (he2 rfl) (he2' rfl) h

/-- The pair parameters `k` are determined by `(p, n₋, n₊, u₀)` on the parameter domain. -/
theorem pairParam_eq {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {k k' : PairParam d}
    (hk : IsPairParamDomain s k) (hk' : IsPairParamDomain s k') (h1 : k.1 = k'.1)
    (hm : pairNMinus s k = pairNMinus s k') (hp : pairNPlus s k = pairNPlus s k')
    (hu : k.2.2.2.2 = k'.2.2.2.2) : k = k' := by
  obtain ⟨p, e, A, B, u⟩ := k
  obtain ⟨p', e', A', B', u'⟩ := k'
  simp only at h1 hu
  subst h1 hu
  obtain ⟨-, he1, he2, hA, hB, hAB⟩ := hk
  obtain ⟨-, he1', he2', hA', hB', hAB'⟩ := hk'
  simp only at he1 he2 hA hB hAB he1' he2' hA' hB' hAB'
  have hθ := pairTheta_mem hs he1 he2
  have hθ' := pairTheta_mem hs he1' he2'
  have hcos : Real.cos (2 * pairTheta s e) = Real.cos (2 * pairTheta s e') := by
    have h := PairCompact.inner_pairNMinus_pairNPlus s (p, e, A, B, u) hA hB hAB
    have h' := PairCompact.inner_pairNMinus_pairNPlus s (p, e', A', B', u) hA' hB' hAB'
    rw [hm, hp] at h
    linarith
  have hθeq : pairTheta s e = pairTheta s e' := by
    have := Real.injOn_cos ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩ hcos
    linarith
  obtain rfl : e = e' := pairTheta_inj hs he1 he2 he1' he2' hθeq
  have hc : Real.cos (pairTheta s e) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
  have hsn : Real.sin (pairTheta s e) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).ne'
  simp only [pairNMinus, pairNPlus] at hm hp
  set c := Real.cos (pairTheta s e)
  set sn := Real.sin (pairTheta s e)
  have hAeq : ((2 : ℝ) * c) • A = ((2 : ℝ) * c) • A' := by
    calc ((2 : ℝ) * c) • A = (c • A + sn • B) - ((-c) • A + sn • B) := by module
      _ = (c • A' + sn • B') - ((-c) • A' + sn • B') := by rw [hp, hm]
      _ = ((2 : ℝ) * c) • A' := by module
  have hBeq : ((2 : ℝ) * sn) • B = ((2 : ℝ) * sn) • B' := by
    calc ((2 : ℝ) * sn) • B = (c • A + sn • B) + ((-c) • A + sn • B) := by module
      _ = (c • A' + sn • B') + ((-c) • A' + sn • B') := by rw [hp, hm]
      _ = ((2 : ℝ) * sn) • B' := by module
  obtain rfl := smul_right_injective (Pos d) (mul_ne_zero two_ne_zero hc) hAeq
  obtain rfl := smul_right_injective (Pos d) (mul_ne_zero two_ne_zero hsn) hBeq
  rfl

/-- The central-phase spec (the shared text of I1-pos / I1-log, with `z = Ψ q`) determines the
phase: two phases satisfying it for the same `q` are equal (`0 ≤ s`). -/
theorem spec_eq {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 ≤ s) {q : ℝ × Pos d × Pos d × ℝ}
    {z z' : Config d 2}
    (h : ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
      pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = z)
    (h' : ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
      pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = z') :
    z = z' := by
  obtain ⟨k, hk, h1, hm, hp, hu, w, hw, rfl⟩ := h
  obtain ⟨k', hk', h1', hm', hp', hu', w', hw', rfl⟩ := h'
  obtain rfl := pairParam_eq hs hk hk' (h1.trans h1'.symm) (hm.trans hm'.symm)
    (hp.trans hp'.symm) (hu.trans hu'.symm)
  rw [isPairOrbit_eq hw hw']

end KineticRiesz.Impl.LaneD.PairUnique
