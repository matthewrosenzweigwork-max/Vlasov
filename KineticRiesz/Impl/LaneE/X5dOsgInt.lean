module

public import KineticRiesz.Impl.LaneA.RieszUniqOsgood

/-!
# th:main approximation chain, X5d.4: Osgood integration with positive data (source l.9255-9268)

"Let `H` denote the right side of eq:osgood, increasing the first term by `η > 0`. Since `ω` is
nondecreasing, `H' ≤ C_T ω(H)`. Up to `H = 1` we get ... `D(t) ≤ H(t) ≤ e^{1-e^{-C_T t}} H(0)^{e^{-C_T t}}`.
For `H(0)` sufficiently small this precludes `H = 1` through time `T`."

Here `ω = LaneA.omegaLog` (`ω(r) = r (1 - log r)`), and the comparison function is
`osgB C c t = exp (1 - (1 - log c) e^{-C t}) = e^{1-e^{-Ct}} c^{e^{-Ct}}`, which solves `b' = C ω(b)`,
`b(0) = c`. The integral inequality is only assumed while `D ≤ 1/6` on `[0, t]` (where the field
inequality X5d.3 holds); the first-exit argument keeps `D` below `osgB C c ≤ osgB C c T < 1/6`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology

/-- The Osgood comparison function `e^{1-e^{-Ct}} c^{e^{-Ct}}`. -/
noncomputable def osgB (C c t : ℝ) : ℝ := Real.exp (1 - (1 - Real.log c) * Real.exp (-(C * t)))

theorem osgB_pos (C c t : ℝ) : 0 < osgB C c t := Real.exp_pos _

theorem continuous_osgB (C c : ℝ) : Continuous (osgB C c) := by
  unfold osgB; fun_prop

theorem hasDerivAt_osgB (C c t : ℝ) :
    HasDerivAt (osgB C c) (C * LaneA.omegaLog (osgB C c t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(C * t)) (-(C * 1)) t :=
    ((hasDerivAt_id t).const_mul C).neg
  have h2 := ((h1.exp).const_mul (1 - Real.log c)).const_sub 1
  refine h2.exp.congr_deriv ?_
  unfold LaneA.omegaLog osgB
  rw [Real.log_exp]
  ring

theorem osgB_zero {C c : ℝ} (hc : 0 < c) : osgB C c 0 = c := by
  unfold osgB
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, sub_sub_cancel, Real.exp_log hc]

theorem monotone_osgB {C c : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ 1 - Real.log c) : Monotone (osgB C c) := by
  intro t t' htt
  unfold osgB
  refine Real.exp_le_exp.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hk) 1)
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left htt hC))

theorem one_sub_log_pos_of_osgB_lt {C c T : ℝ} (h : osgB C c T < 1 / 6) : 0 < 1 - Real.log c := by
  by_contra hk'
  have hk : 1 - Real.log c ≤ 0 := not_lt.1 hk'
  have h1 : (1 - Real.log c) * Real.exp (-(C * T)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hk (Real.exp_pos _).le
  have h2 : 1 ≤ osgB C c T := Real.one_le_exp (by linarith)
  linarith

/-- First-exit step: for continuous `b` with `D 0 < b 0`, if `b ≤ D` somewhere on `[0, T]`, the
first such time `t₁` is positive, and `D ≤ b` on all of `[0, t₁]`. -/
theorem exists_first_touch {T : ℝ} {D b : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 T))
    (hb' : Continuous b) (h0 : D 0 < b 0) {t : ℝ} (ht : t ∈ Icc 0 T) (htD : b t ≤ D t) :
    ∃ t₁ ∈ Icc 0 T, 0 < t₁ ∧ b t₁ ≤ D t₁ ∧ ∀ u ∈ Icc 0 t₁, D u ≤ b u := by
  have hb := hb'.continuousOn (s := Icc 0 T)
  set S := Icc 0 T ∩ (fun u => D u - b u) ⁻¹' Ici 0 with hSdef
  have hSc : IsClosed S := (hD.sub hb).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSk : IsCompact S := isCompact_Icc.of_isClosed_subset hSc inter_subset_left
  have htS : t ∈ S := ⟨ht, by simp only [mem_preimage, mem_Ici, sub_nonneg]; exact htD⟩
  have hne : S.Nonempty := ⟨t, htS⟩
  have hmem := hSk.sInf_mem hne
  set t₁ := sInf S with ht₁
  have hbdd : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
  have hlt : ∀ u ∈ Icc 0 T, u < t₁ → D u ≤ b u := by
    intro u hu hut
    by_contra hcon'
    have hcon : b u < D u := not_le.1 hcon'
    have huS : u ∈ S := ⟨hu, by simp only [mem_preimage, mem_Ici, sub_nonneg]; exact hcon.le⟩
    exact absurd (csInf_le hbdd huS) (not_le.2 hut)
  have h1 : b t₁ ≤ D t₁ := by
    have := hmem.2; simpa only [mem_preimage, mem_Ici, sub_nonneg] using this
  have ht₁T := hmem.1
  have hpos : 0 < t₁ := by
    rcases ht₁T.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h1
      linarith
  refine ⟨t₁, ht₁T, hpos, h1, ?_⟩
  set Q := Icc 0 T ∩ (fun u => b u - D u) ⁻¹' Ici 0 with hQdef
  have hQc : IsClosed Q := (hb.sub hD).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : Ico 0 t₁ ⊆ Q := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.le.trans ht₁T.2⟩
    exact ⟨huT, by simp only [mem_preimage, mem_Ici, sub_nonneg]; exact hlt u huT hu.2⟩
  have hcl : Icc 0 t₁ ⊆ Q := by
    rw [← closure_Ico hpos.ne]; exact closure_minimal hsub hQc
  intro u hu
  have := (hcl hu).2
  simpa only [mem_preimage, mem_Ici, sub_nonneg] using this

/-- X5d.4 (comparison form). If `D` is continuous and nonnegative on `[0, T]`, `D 0 ≤ a < c`,
`osgB C c T < 1/6`, and `D t ≤ a + ∫_0^t C ω(D)` whenever `D ≤ 1/6` on `[0, t]`, then
`D < osgB C c` on `[0, T]`. -/
theorem lt_osgB {C T a c : ℝ} (hC : 0 ≤ C) (hac : a < c) (hcT : osgB C c T < 1 / 6)
    {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 T)) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ D u) (h0 : D 0 ≤ a)
    (hineq : ∀ t ∈ Icc 0 T, (∀ u ∈ Icc 0 t, D u ≤ 1 / 6) →
      D t ≤ a + ∫ u in (0 : ℝ)..t, C * LaneA.omegaLog (D u)) :
    ∀ t ∈ Icc 0 T, D t < osgB C c t := by
  intro t ht
  by_contra hcon'
  have hcon : osgB C c t ≤ D t := not_lt.1 hcon'
  have hc : 0 < c := lt_of_le_of_lt ((hnn 0 ⟨le_rfl, ht.1.trans ht.2⟩).trans h0) hac
  have hk := one_sub_log_pos_of_osgB_lt hcT
  have hmono := monotone_osgB hC hk.le
  obtain ⟨t₁, ht₁T, hpos, htouch, hbelow⟩ :=
    exists_first_touch hD (continuous_osgB C c) (by rw [osgB_zero hc]; linarith) ht hcon
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁T.2
  have hsmall : ∀ u ∈ Icc 0 t₁, D u ≤ 1 / 6 := fun u hu =>
    ((hbelow u hu).trans (hmono (hu.2.trans ht₁T.2))).trans hcT.le
  have hI := hineq t₁ ht₁T hsmall
  have hDi : IntervalIntegrable (fun u => C * LaneA.omegaLog (D u)) volume 0 t₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hpos.le]
    exact continuousOn_const.mul (LaneA.continuous_omegaLog.comp_continuousOn (hD.mono hsub))
  have hbc : Continuous fun u => C * LaneA.omegaLog (osgB C c u) :=
    continuous_const.mul (LaneA.continuous_omegaLog.comp (continuous_osgB C c))
  have hbi : IntervalIntegrable (fun u => C * LaneA.omegaLog (osgB C c u)) volume 0 t₁ :=
    hbc.intervalIntegrable _ _
  have hmon : ∫ u in (0 : ℝ)..t₁, C * LaneA.omegaLog (D u) ≤
      ∫ u in (0 : ℝ)..t₁, C * LaneA.omegaLog (osgB C c u) := by
    refine intervalIntegral.integral_mono_on hpos.le hDi hbi (fun u hu => ?_)
    have hb1 : osgB C c u ≤ 1 := (hmono (hu.2.trans ht₁T.2)).trans (by linarith)
    exact mul_le_mul_of_nonneg_left (LaneA.omegaLog_monotoneOn ⟨hnn u (hsub hu), (hbelow u hu).trans hb1⟩
      ⟨(osgB_pos C c u).le, hb1⟩ (hbelow u hu)) hC
  have hftc : ∫ u in (0 : ℝ)..t₁, C * LaneA.omegaLog (osgB C c u) = osgB C c t₁ - osgB C c 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_osgB C c u) hbi
  rw [hftc, osgB_zero hc] at hmon
  linarith

/-- X5d.4 (smallness form, l.9266-9268): for every `ε > 0` there is `a₀ > 0`, depending only on
`C, T, ε`, such that the integral inequality with initial term `a ≤ a₀` forces `D ≤ ε` on `[0, T]`. -/
theorem osgood_small {C T : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a ≤ a₀ → ∀ D : ℝ → ℝ, ContinuousOn D (Icc 0 T) →
      (∀ u ∈ Icc 0 T, 0 ≤ D u) → D 0 ≤ a →
      (∀ t ∈ Icc 0 T, (∀ u ∈ Icc 0 t, D u ≤ 1 / 6) →
        D t ≤ a + ∫ u in (0 : ℝ)..t, C * LaneA.omegaLog (D u)) →
      ∀ t ∈ Icc 0 T, D t ≤ ε := by
  set ε' := min ε (1 / 7) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  set c := Real.exp (1 - (1 - Real.log ε') * Real.exp (C * T)) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have hcT : osgB C c T = ε' := by
    unfold osgB
    rw [hcdef, Real.log_exp, sub_sub_cancel, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one, sub_sub_cancel, Real.exp_log hε'0]
  have hcT' : osgB C c T < 1 / 6 := by
    rw [hcT]
    have : ε' ≤ 1 / 7 := min_le_right _ _
    linarith
  refine ⟨c / 2, by positivity, fun a ha D hD hnn h0 hineq t ht => ?_⟩
  have hlt := lt_osgB hC (show a < c by linarith) hcT' hD hnn h0 hineq t ht
  have hk : 0 ≤ 1 - Real.log c := (one_sub_log_pos_of_osgB_lt hcT').le
  have hmono := monotone_osgB hC hk
  calc D t ≤ osgB C c t := hlt.le
    _ ≤ osgB C c T := hmono ht.2
    _ = ε' := hcT
    _ ≤ ε := min_le_left _ _

/-- Gronwall comparison (used for eq:super, l.9318-9319): if `D` is continuous on `[0, T]`,
`D 0 ≤ a < c` and `D t ≤ a + ∫_0^t K D` on `[0, T]` with `K ≥ 0`, then `D < c e^{K t}` on `[0, T]`. -/
theorem lt_gronwall {K T a c : ℝ} (hK : 0 ≤ K) (hac : a < c) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 T)) (h0 : D 0 ≤ a)
    (hineq : ∀ t ∈ Icc 0 T, D t ≤ a + ∫ u in (0 : ℝ)..t, K * D u) :
    ∀ t ∈ Icc 0 T, D t < c * Real.exp (K * t) := by
  intro t ht
  by_contra hcon'
  have hcon : c * Real.exp (K * t) ≤ D t := not_lt.1 hcon'
  have hbc : Continuous fun u => c * Real.exp (K * u) := by fun_prop
  obtain ⟨t₁, ht₁T, hpos, htouch, hbelow⟩ :=
    exists_first_touch hD hbc (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith) ht hcon
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁T.2
  have hI := hineq t₁ ht₁T
  have hDi : IntervalIntegrable (fun u => K * D u) volume 0 t₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hpos.le]
    exact continuousOn_const.mul (hD.mono hsub)
  have hbi : IntervalIntegrable (fun u => K * (c * Real.exp (K * u))) volume 0 t₁ :=
    (continuous_const.mul hbc).intervalIntegrable _ _
  have hmon : ∫ u in (0 : ℝ)..t₁, K * D u ≤ ∫ u in (0 : ℝ)..t₁, K * (c * Real.exp (K * u)) :=
    intervalIntegral.integral_mono_on hpos.le hDi hbi (fun u hu =>
      mul_le_mul_of_nonneg_left (hbelow u hu) hK)
  have hderiv : ∀ u, HasDerivAt (fun u => c * Real.exp (K * u)) (K * (c * Real.exp (K * u))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => K * u) (K * 1) u := (hasDerivAt_id u).const_mul K
    refine (h1.exp.const_mul c).congr_deriv ?_
    ring
  have hftc : ∫ u in (0 : ℝ)..t₁, K * (c * Real.exp (K * u)) =
      c * Real.exp (K * t₁) - c * Real.exp (K * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hbi
  rw [hftc, mul_zero, Real.exp_zero, mul_one] at hmon
  linarith

end KineticRiesz.Impl.LaneE.X5d
