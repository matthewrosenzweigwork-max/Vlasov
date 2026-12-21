module

public import KineticRiesz.Impl.LaneE.X5dStab

/-!
# th:main approximation chain, X5c.2 input: uniform-horizon stability below Coulomb

The bootstrap of X5c.2 compares the rough flow on `[0, T]` with approximant flows living on `[0, T']`
for arbitrary `T' ≤ T`, with thresholds independent of `T'`. This file makes X5d.4/X5d.8 (below)
uniform in the horizon:

* `osgood_small_unif`: the threshold of `osgood_small` at horizon `T` serves every `T' ≤ T`
  (clamp `D` at `T'`; the Osgood integrand is nonnegative).
* `stab_le_unif`: `x5d_stab_le` with `δ₀` depending on `d, s, T, R, M, ε` only and valid for all horizons
  `T' ≤ T` (same proof, with the uniform threshold).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- The clamped Osgood inequality on `[0, T]` from the one on `[0, T']`. -/
theorem osgood_clamp_ineq {C a T T' : ℝ} (hC : 0 ≤ C) (hT' : 0 ≤ T') {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 T'))
    (hineq : ∀ t ∈ Icc 0 T', (∀ u ∈ Icc 0 t, D u ≤ 1 / 6) →
      D t ≤ a + ∫ u in (0 : ℝ)..t, C * LaneA.omegaLog (D u))
    (hnn : ∀ u ∈ Icc 0 T', 0 ≤ D u) :
    ∀ t ∈ Icc 0 T, (∀ u ∈ Icc 0 t, D (min u T') ≤ 1 / 6) →
      D (min t T') ≤ a + ∫ u in (0 : ℝ)..t, C * LaneA.omegaLog (D (min u T')) := by
  intro τ hτ hsmall
  have hmaps : ∀ u ∈ Icc (0 : ℝ) τ, min u T' ∈ Icc (0 : ℝ) T' := fun u hu =>
    ⟨le_min hu.1 hT', min_le_right _ _⟩
  have hc : ContinuousOn (fun u => C * LaneA.omegaLog (D (min u T'))) (Icc 0 τ) :=
    continuousOn_const.mul (LaneA.continuous_omegaLog.comp_continuousOn
      (hD.comp (continuous_id.min continuous_const).continuousOn (fun u hu => hmaps u hu)))
  rcases le_total τ T' with hτT | hτT
  · have hEq : ∀ u ∈ Icc (0 : ℝ) τ, min u T' = u := fun u hu => min_eq_left (hu.2.trans hτT)
    rw [hEq τ ⟨hτ.1, le_rfl⟩]
    have hs' : ∀ u ∈ Icc (0 : ℝ) τ, D u ≤ 1 / 6 := fun u hu => by
      have := hsmall u hu; rwa [hEq u hu] at this
    refine (hineq τ ⟨hτ.1, hτT⟩ hs').trans (le_of_eq ?_)
    congr 1
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le hτ.1] at hu
    simp only [hEq u hu]
  · rw [min_eq_right hτT]
    have hEq : ∀ u ∈ Icc (0 : ℝ) T', min u T' = u := fun u hu => min_eq_left hu.2
    have hs' : ∀ u ∈ Icc (0 : ℝ) T', D u ≤ 1 / 6 := fun u hu => by
      have := hsmall u ⟨hu.1, hu.2.trans hτT⟩; rwa [hEq u hu] at this
    have h1 := hineq T' ⟨hT', le_rfl⟩ hs'
    have hi : IntervalIntegrable (fun u => C * LaneA.omegaLog (D (min u T'))) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact hc
    have hi1 : IntervalIntegrable (fun u => C * LaneA.omegaLog (D (min u T'))) volume 0 T' :=
      hi.mono_set (by rw [uIcc_of_le hT', uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτT)
    have hi2 : IntervalIntegrable (fun u => C * LaneA.omegaLog (D (min u T'))) volume T' τ :=
      hi.mono_set (by rw [uIcc_of_le hτT, uIcc_of_le hτ.1]; exact Icc_subset_Icc_left hT')
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hcongr : ∫ u in (0 : ℝ)..T', C * LaneA.omegaLog (D u) =
        ∫ u in (0 : ℝ)..T', C * LaneA.omegaLog (D (min u T')) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hT'] at hu
      simp only [hEq u hu]
    have hpos : 0 ≤ ∫ u in T'..τ, C * LaneA.omegaLog (D (min u T')) := by
      refine intervalIntegral.integral_nonneg hτT (fun u hu => ?_)
      have hm := hmaps u ⟨hT'.trans hu.1, hu.2⟩
      have hsm : D (min u T') ≤ 1 / 6 := hsmall u ⟨hT'.trans hu.1, hu.2⟩
      exact mul_nonneg hC (LaneA.omegaLog_nonneg (hnn _ hm) (hsm.trans (by norm_num)))
    linarith

/-- `osgood_small` with a threshold valid for every horizon `T' ≤ T`. -/
theorem osgood_small_unif {C T : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ T' : ℝ, T' ≤ T → ∀ a : ℝ, a ≤ a₀ → ∀ D : ℝ → ℝ,
      ContinuousOn D (Icc 0 T') → (∀ u ∈ Icc 0 T', 0 ≤ D u) → D 0 ≤ a →
      (∀ t ∈ Icc 0 T', (∀ u ∈ Icc 0 t, D u ≤ 1 / 6) →
        D t ≤ a + ∫ u in (0 : ℝ)..t, C * LaneA.omegaLog (D u)) →
      ∀ t ∈ Icc 0 T', D t ≤ ε := by
  obtain ⟨a₀, ha₀, hosg⟩ := osgood_small (C := C) (T := T) hC hε
  refine ⟨a₀, ha₀, fun T' hT'T a ha D hD hnn h0 hineq t ht => ?_⟩
  have hT' : 0 ≤ T' := ht.1.trans ht.2
  have hmaps : ∀ u ∈ Icc (0 : ℝ) T, min u T' ∈ Icc (0 : ℝ) T' := fun u hu =>
    ⟨le_min hu.1 hT', min_le_right _ _⟩
  have hfin := hosg a ha (fun u => D (min u T'))
    (hD.comp (continuous_id.min continuous_const).continuousOn (fun u hu => hmaps u hu))
    (fun u hu => hnn _ (hmaps u hu)) (by simpa [min_eq_left hT'] using h0)
    (osgood_clamp_ineq hC hT' hD hineq hnn) t ⟨ht.1, ht.2.trans hT'T⟩
  simpa [min_eq_left ht.2] using hfin

/-- X5d.8 below Coulomb, uniform in the horizon `T' ≤ T`. -/
theorem stab_le_unif (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (T : ℝ)
    (R M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ T' : ℝ, T' ≤ T → ∀ (f₀ F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ f₀ z) → (∀ z, 0 ≤ F₀ z) →
      IsRieszCharSol s f₀ T' Φ → IsRieszCharSol s F₀ T' Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖Φ t z - Φ' t z‖ ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set β := 1 - (s + 1) / d with hβdef
  have hβ : 0 < β := by
    rw [hβdef, sub_pos, div_lt_one hdpos]; exact hs1
  set G := LaneA.gapConst d s R M with hGdef
  have hG0 : 0 ≤ G := LaneA.gapConst_nonneg hs0 hs1 R M
  set m := massConst d s R with hmdef
  have hm0 : 0 ≤ m := massConst_nonneg hs1 R
  set C := 1 + G with hCdef
  obtain ⟨a₀, ha₀, hosg⟩ := osgood_small_unif (C := C) (T := T) (by positivity) hε
  set k := a₀ / (2 * (|T| * m + 1)) with hkdef
  have hk : 0 < k := by positivity
  refine ⟨k ^ β⁻¹, Real.rpow_pos_of_pos hk _, ?_⟩
  intro T' hT'T f₀ F₀ Φ Φ' hf₀ hF₀ hf₀0 hF₀0 h h' hMf hMF hρ hρ' hρF δ hδ hδ₀ hfF t ht z
  have hT : 0 ≤ T' := ht.1.trans ht.2
  have hBf := field_bound_sol hd1 hs0 hs1 h hMf hρ
  have hBF := field_bound_sol hd1 hs0 hs1 h' hMF hρF
  obtain ⟨hle, hcont, hD0, hDnn⟩ :=
    dispSup_props h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq hBf hBF hT
  set η := a₀ / 2 with hηdef
  have hη : 0 < η := by positivity
  have hδβ : δ ^ β ≤ k := by
    calc δ ^ β ≤ (k ^ β⁻¹) ^ β := Real.rpow_le_rpow hδ.le hδ₀ hβ.le
      _ = k := Real.rpow_inv_rpow hk.le hβ.ne'
  have hTm : T' * m * δ ^ β ≤ a₀ / 2 := by
    have h1 : T' * m * δ ^ β ≤ (|T| * m + 1) * k := by
      have : T' * m ≤ |T| * m + 1 := by nlinarith [le_abs_self T]
      have hδβ0 : 0 ≤ δ ^ β := Real.rpow_nonneg hδ.le _
      calc T' * m * δ ^ β ≤ (|T| * m + 1) * δ ^ β := mul_le_mul_of_nonneg_right this hδβ0
        _ ≤ (|T| * m + 1) * k := mul_le_mul_of_nonneg_left hδβ (by positivity)
    have h2 : (|T| * m + 1) * k = a₀ / 2 := by
      rw [hkdef]; field_simp
    linarith
  set a := η + T' * m * δ ^ β with hadef
  have ha : a ≤ a₀ := by rw [hadef, hηdef]; linarith
  set Dη : ℝ → ℝ := fun u => dispSup Φ Φ' u + η with hDηdef
  have hDηc : ContinuousOn Dη (Icc 0 T') := hcont.add continuousOn_const
  have hDηnn : ∀ u ∈ Icc (0 : ℝ) T', 0 ≤ Dη u := fun u hu => by
    have := hDnn u hu; simp only [hDηdef]; linarith
  have hDη0 : Dη 0 ≤ a := by
    simp only [hDηdef, hD0, zero_add, hadef]
    have : 0 ≤ T' * m * δ ^ β := by have := Real.rpow_nonneg hδ.le β; positivity
    linarith
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T', (∀ u ∈ Icc (0 : ℝ) τ, Dη u ≤ 1 / 6) →
      Dη τ ≤ a + ∫ u in (0 : ℝ)..τ, C * LaneA.omegaLog (Dη u) := by
    intro τ hτ hsmall
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T' := Icc_subset_Icc_right hτ.2
    have hωc : ContinuousOn (fun u => LaneA.omegaLog (Dη u)) (Icc 0 τ) :=
      LaneA.continuous_omegaLog.comp_continuousOn (hDηc.mono hsub)
    have hgi : IntervalIntegrable (fun u => G * LaneA.omegaLog (Dη u) + m * δ ^ β) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact (continuousOn_const.mul hωc).add continuousOn_const
    have hDi : IntervalIntegrable (fun u => dispSup Φ Φ' u + (G * LaneA.omegaLog (Dη u) +
        m * δ ^ β)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]
      exact (hcont.mono hsub).add ((continuousOn_const.mul hωc).add continuousOn_const)
    have hCi : IntervalIntegrable (fun u => C * LaneA.omegaLog (Dη u) + m * δ ^ β) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact (continuousOn_const.mul hωc).add continuousOn_const
    have hstep := dispSup_le_integral h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq
      hBf hBF hτ hgi (fun u hu w => by
        have hu' := hsub hu
        have hpos : 0 < Dη u := by simp only [hDηdef]; linarith [hDnn u hu']
        exact field_diff_le_below hd hs0 hsd hf₀ hF₀ hf₀0 hF₀0 h h' hMf hρ hρ' hρF hδ hfF hu'
          hpos (hsmall u hu) (fun w' => (hle u hu' w').trans (by simp only [hDηdef]; linarith)) w)
    have hmono : ∫ u in (0 : ℝ)..τ, (dispSup Φ Φ' u + (G * LaneA.omegaLog (Dη u) + m * δ ^ β)) ≤
        ∫ u in (0 : ℝ)..τ, (C * LaneA.omegaLog (Dη u) + m * δ ^ β) := by
      refine intervalIntegral.integral_mono_on hτ.1 hDi hCi (fun u hu => ?_)
      have hu' := hsub hu
      have h1 : Dη u ≤ LaneA.omegaLog (Dη u) :=
        LaneA.self_le_omegaLog (hDηnn u hu') ((hsmall u hu).trans (by norm_num))
      have h2 : dispSup Φ Φ' u ≤ Dη u := by simp only [hDηdef]; linarith
      rw [hCdef]; linarith
    have hsplit : ∫ u in (0 : ℝ)..τ, (C * LaneA.omegaLog (Dη u) + m * δ ^ β) =
        (∫ u in (0 : ℝ)..τ, C * LaneA.omegaLog (Dη u)) + τ * (m * δ ^ β) := by
      rw [intervalIntegral.integral_add
        (by refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hτ.1]
            exact continuousOn_const.mul hωc) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hτm : τ * (m * δ ^ β) ≤ T' * m * δ ^ β := by
      have : 0 ≤ m * δ ^ β := mul_nonneg hm0 (Real.rpow_nonneg hδ.le _)
      nlinarith [hτ.2]
    show dispSup Φ Φ' τ + η ≤ a + _
    rw [hadef]; linarith
  have hfin := hosg T' hT'T a ha Dη hDηc hDηnn hDη0 hineq t ht
  have : dispSup Φ Φ' t ≤ ε := by simp only [hDηdef] at hfin; linarith
  exact (hle t ht z).trans this

end KineticRiesz.Impl.LaneE.X5c
