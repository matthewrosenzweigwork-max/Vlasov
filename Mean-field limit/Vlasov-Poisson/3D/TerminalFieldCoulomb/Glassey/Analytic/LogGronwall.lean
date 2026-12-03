import Mathlib

/-!
# Logarithmic (Osgood-type) Gronwall inequality

Glassey §4.2.6, the step after (4.34): from
`φ(t) ≤ c [1 + ∫₀ᵗ (1 + ln* φ(s)) φ(s) ds]` on `[0,T]` conclude `φ ≤ c_T` on `[0,T]`
(supporting estimate `g_density_derivative`, SOURCE_GAP "application of the Gronwall inequality").

`lnStar` is Glassey's `ln*`: `ln* s = s` for `s ≤ 1`, `ln* s = 1 + ln s` for `s > 1`
(only values `s ≥ 0` matter).  The explicit bound is a double exponential,
`φ(t) ≤ exp((2 + ln C) e^{C t} - 2)` with `C = max c 1`.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Filter Topology intervalIntegral

/-- Glassey's `ln*`: `s` on `s ≤ 1`, `1 + ln s` on `s > 1`. -/
noncomputable def lnStar (s : ℝ) : ℝ := if s ≤ 1 then s else 1 + Real.log s

theorem lnStar_of_le_one {s : ℝ} (h : s ≤ 1) : lnStar s = s := by simp [lnStar, h]

theorem lnStar_of_one_le {s : ℝ} (h : 1 ≤ s) : lnStar s = 1 + Real.log s := by
  by_cases h1 : s ≤ 1
  · have : s = 1 := le_antisymm h1 h
    subst this; simp [lnStar]
  · simp [lnStar, h1]

theorem lnStar_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lnStar s := by
  by_cases h : s ≤ 1
  · rw [lnStar_of_le_one h]; exact hs
  · rw [lnStar_of_one_le (not_le.mp h).le]
    have := Real.log_nonneg (not_le.mp h).le
    linarith

theorem lnStar_mono : Monotone lnStar := by
  intro s t hst
  by_cases ht : t ≤ 1
  · rw [lnStar_of_le_one ht, lnStar_of_le_one (hst.trans ht)]; exact hst
  · have ht1 : 1 ≤ t := (not_le.mp ht).le
    rw [lnStar_of_one_le ht1]
    by_cases hs : s ≤ 1
    · rw [lnStar_of_le_one hs]
      have := Real.log_nonneg ht1
      linarith
    · rw [lnStar_of_one_le (not_le.mp hs).le]
      have := Real.log_le_log (by linarith [not_le.mp hs]) hst
      linarith

/-- The weight `(1 + ln* z) z` is monotone on `[0, ∞)`. -/
theorem lnStarWeight_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 + lnStar a) * a ≤ (1 + lnStar b) * b := by
  have h1 := lnStar_nonneg ha
  have h2 := lnStar_mono hab
  have : 0 ≤ b := ha.trans hab
  nlinarith

/-- Explicit comparison function `Y(t) = exp(m e^{C t} - 2)`. -/
noncomputable def gronwallComp (C m t : ℝ) : ℝ := Real.exp (m * Real.exp (C * t) - 2)

theorem hasDerivAt_gronwallComp (C m t : ℝ) :
    HasDerivAt (gronwallComp C m) (gronwallComp C m t * (m * (C * Real.exp (C * t)))) t := by
  unfold gronwallComp
  have h1 : HasDerivAt (fun t : ℝ => C * t) C t := by simpa using (hasDerivAt_id t).const_mul C
  have h2 := h1.exp
  have h3 := (h2.const_mul m).sub_const 2
  have h4 := h3.exp
  convert h4 using 1
  ring

theorem continuous_gronwallComp (C m : ℝ) : Continuous (gronwallComp C m) := by
  unfold gronwallComp; fun_prop

theorem gronwallComp_ge_one {C m t : ℝ} (hm : 2 ≤ m) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    1 ≤ gronwallComp C m t := by
  unfold gronwallComp
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have : 1 ≤ Real.exp (C * t) := Real.one_le_exp (mul_nonneg hC ht)
  nlinarith

/-- On `[0, ∞)`, the comparison function solves `Y' = C (1 + ln* Y) Y`. -/
theorem gronwallComp_deriv_eq {C m t : ℝ} (hm : 2 ≤ m) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    gronwallComp C m t * (m * (C * Real.exp (C * t))) =
      C * ((1 + lnStar (gronwallComp C m t)) * gronwallComp C m t) := by
  have h1 := gronwallComp_ge_one hm hC ht
  rw [lnStar_of_one_le h1]
  have : Real.log (gronwallComp C m t) = m * Real.exp (C * t) - 2 := by
    unfold gronwallComp; rw [Real.log_exp]
  rw [this]; ring

/-- First-crossing comparison: with the strict initial gap `δ > 0`, the primitive
`u(t) = C (1 + ∫₀ᵗ w)` stays strictly below the explicit comparison function. -/
theorem log_gronwall_strict {φ : ℝ → ℝ} {T C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ)
    (hφ0 : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hint : IntervalIntegrable (fun s => (1 + lnStar (φ s)) * φ s) volume 0 T)
    (hineq : ∀ t ∈ Icc 0 T, φ t ≤ C * (1 + ∫ s in (0 : ℝ)..t, (1 + lnStar (φ s)) * φ s)) :
    ∀ t ∈ Icc 0 T, C * (1 + ∫ s in (0 : ℝ)..t, (1 + lnStar (φ s)) * φ s) <
      gronwallComp C (2 + Real.log (C * (1 + δ))) t := by
  intro t₁ ht₁
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  set w : ℝ → ℝ := fun s => (1 + lnStar (φ s)) * φ s with hw
  set m : ℝ := 2 + Real.log (C * (1 + δ)) with hm
  set Y : ℝ → ℝ := gronwallComp C m with hY
  set u : ℝ → ℝ := fun t => C * (1 + ∫ s in (0 : ℝ)..t, w s) with hu
  have hC0 : 0 ≤ C := by linarith
  have hCδ : 1 ≤ C * (1 + δ) := by nlinarith
  have hm2 : 2 ≤ m := by
    have := Real.log_nonneg hCδ
    rw [hm]; linarith
  have hY0 : Y 0 = C * (1 + δ) := by
    simp only [hY, gronwallComp, mul_zero, Real.exp_zero, mul_one]
    rw [hm]
    rw [show 2 + Real.log (C * (1 + δ)) - 2 = Real.log (C * (1 + δ)) by ring,
      Real.exp_log (by linarith)]
  have hu0 : u 0 = C := by simp [hu]
  have hIcc : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hcontW : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, w s) (Icc 0 T) := by
    rw [← hIcc]
    exact continuousOn_primitive_interval' hint left_mem_uIcc
  have hcontu : ContinuousOn u (Icc 0 T) := (continuousOn_const.mul (continuousOn_const.add hcontW))
  have hcontD : ContinuousOn (fun t => u t - Y t) (Icc 0 T) :=
    hcontu.sub (continuous_gronwallComp C m).continuousOn
  by_contra hcon
  have hmemS : t₁ ∈ Icc 0 T ∩ (fun t => u t - Y t) ⁻¹' Ici 0 := by
    refine ⟨ht₁, ?_⟩
    simp only [mem_preimage, mem_Ici]
    linarith [not_lt.mp hcon]
  set S : Set ℝ := Icc 0 T ∩ (fun t => u t - Y t) ⁻¹' Ici 0 with hS
  have hSc : IsClosed S := hcontD.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t₁, hmemS⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set ts : ℝ := sInf S with hts
  have htsS : ts ∈ S := hSc.csInf_mem hSne hSbdd
  have hts0 : 0 ≤ ts := htsS.1.1
  have htsT : ts ≤ T := htsS.1.2
  have hlt : ∀ s ∈ Ico 0 ts, u s < Y s := by
    intro s hs
    by_contra hh
    have hsS : s ∈ S := by
      refine ⟨⟨hs.1, hs.2.le.trans htsT⟩, ?_⟩
      simp only [mem_preimage, mem_Ici]
      linarith [not_lt.mp hh]
    exact absurd (csInf_le hSbdd hsS) (not_le.mpr hs.2)
  have hts_pos : 0 < ts := by
    rcases hts0.eq_or_lt with h0 | h0
    · exfalso
      have := htsS.2
      simp only [mem_preimage, mem_Ici] at this
      rw [← h0, hu0, hY0] at this
      nlinarith
    · exact h0
  have hle : ∀ s ∈ Icc 0 ts, u s ≤ Y s := by
    intro s hs
    rcases hs.2.eq_or_lt with h | h
    · -- at the crossing point: closedness
      have hcl : IsClosed {r | r ∈ Icc 0 T ∧ u r ≤ Y r} := by
        have := hcontD.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
        convert this using 1
        ext r; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      have hmem : ts ∈ closure (Ico 0 ts) := by
        rw [closure_Ico hts_pos.ne]; exact right_mem_Icc.mpr hts_pos.le
      have hsub : Ico 0 ts ⊆ {r | r ∈ Icc 0 T ∧ u r ≤ Y r} := fun r hr =>
        ⟨⟨hr.1, hr.2.le.trans htsT⟩, (hlt r hr).le⟩
      have := (hcl.closure_subset_iff.mpr hsub) hmem
      rw [h]; exact this.2
    · exact (hlt s ⟨hs.1, h⟩).le
  -- the integral inequality
  have hwnn : ∀ s ∈ Icc 0 T, 0 ≤ w s := fun s hs =>
    mul_nonneg (by have := lnStar_nonneg (hφ0 s hs); linarith) (hφ0 s hs)
  have hwY : ∀ s ∈ Icc 0 ts, w s ≤ (1 / C) * (Y s * (m * (C * Real.exp (C * s)))) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htsT⟩
    have hφu : φ s ≤ u s := hineq s hsT
    have hφY : φ s ≤ Y s := hφu.trans (hle s hs)
    have h1 : w s ≤ (1 + lnStar (Y s)) * Y s := lnStarWeight_mono (hφ0 s hsT) hφY
    have h2 := gronwallComp_deriv_eq (C := C) (m := m) (t := s) hm2 hC0 hs.1
    have : (1 / C) * (Y s * (m * (C * Real.exp (C * s)))) = (1 + lnStar (Y s)) * Y s := by
      rw [show Y s = gronwallComp C m s from rfl, h2]
      field_simp
    rw [this]; exact h1
  have hint' : IntervalIntegrable w volume 0 ts :=
    hint.mono_set (by
      rw [uIcc_of_le hts_pos.le, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl htsT)
  have hf'c : Continuous (fun s => Y s * (m * (C * Real.exp (C * s)))) := by
    have := continuous_gronwallComp C m
    simp only [hY] at *
    fun_prop
  have hcont' : Continuous (fun s => (1 / C) * (Y s * (m * (C * Real.exp (C * s))))) :=
    continuous_const.mul hf'c
  have hftc : ∫ s in (0 : ℝ)..ts, (1 / C) * (Y s * (m * (C * Real.exp (C * s)))) =
      (1 / C) * (Y ts - Y 0) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_gronwallComp C m x) (hf'c.intervalIntegrable 0 ts)
  have hWle : ∫ s in (0 : ℝ)..ts, w s ≤ (1 / C) * (Y ts - Y 0) := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hts_pos.le hint'
      (hcont'.intervalIntegrable 0 ts) (fun s hs => hwY s ⟨hs.1.le, hs.2.le⟩)
  have hfinal : u ts < Y ts := by
    have : u ts = C * (1 + ∫ s in (0 : ℝ)..ts, w s) := rfl
    rw [this]
    have h1 : C * (∫ s in (0 : ℝ)..ts, w s) ≤ Y ts - Y 0 := by
      calc C * (∫ s in (0 : ℝ)..ts, w s) ≤ C * ((1 / C) * (Y ts - Y 0)) :=
            mul_le_mul_of_nonneg_left hWle hC0
        _ = Y ts - Y 0 := by field_simp
    rw [hY0] at h1
    nlinarith
  have := htsS.2
  simp only [mem_preimage, mem_Ici] at this
  linarith

/-- **Logarithmic Gronwall inequality (general form).**  If `φ ≥ 0` on `[0,T]`,
`s ↦ (1 + ln* φ(s)) φ(s)` is integrable on `[0,T]`, and
`φ(t) ≤ c (1 + ∫₀ᵗ (1 + ln* φ(s)) φ(s) ds)` for `t ∈ [0,T]`, then for `C = max c 1`
`φ(t) ≤ exp((2 + ln C) e^{C t} - 2)` on `[0,T]`. -/
theorem log_gronwall {φ : ℝ → ℝ} {T c : ℝ}
    (hφ0 : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hint : IntervalIntegrable (fun s => (1 + lnStar (φ s)) * φ s) volume 0 T)
    (hineq : ∀ t ∈ Icc 0 T, φ t ≤ c * (1 + ∫ s in (0 : ℝ)..t, (1 + lnStar (φ s)) * φ s)) :
    ∀ t ∈ Icc 0 T, φ t ≤
      Real.exp ((2 + Real.log (max c 1)) * Real.exp (max c 1 * t) - 2) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set w : ℝ → ℝ := fun s => (1 + lnStar (φ s)) * φ s with hw
  set C : ℝ := max c 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  have hwnn : ∀ s ∈ Icc 0 T, 0 ≤ w s := fun s hs =>
    mul_nonneg (by have := lnStar_nonneg (hφ0 s hs); linarith) (hφ0 s hs)
  have hineqC : ∀ t ∈ Icc 0 T, φ t ≤ C * (1 + ∫ s in (0 : ℝ)..t, w s) := by
    intro t ht
    have hW : 0 ≤ ∫ s in (0 : ℝ)..t, w s := by
      refine intervalIntegral.integral_nonneg ht.1 (fun s hs => hwnn s ⟨hs.1, hs.2.trans ht.2⟩)
    calc φ t ≤ c * (1 + ∫ s in (0 : ℝ)..t, w s) := hineq t ht
      _ ≤ C * (1 + ∫ s in (0 : ℝ)..t, w s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hlim : Tendsto (fun δ : ℝ => gronwallComp C (2 + Real.log (C * (1 + δ))) t)
      (𝓝[>] 0) (𝓝 (gronwallComp C (2 + Real.log (C * (1 + 0))) t)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : ContinuousAt (fun δ : ℝ => gronwallComp C (2 + Real.log (C * (1 + δ))) t) 0 := by
      unfold gronwallComp
      have hne : C * (1 + (0 : ℝ)) ≠ 0 := by simp; linarith
      have : ContinuousAt (fun δ : ℝ => Real.log (C * (1 + δ))) 0 :=
        ContinuousAt.log (by fun_prop) hne
      fun_prop
    exact hc.tendsto
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ t ≤ gronwallComp C (2 + Real.log (C * (1 + δ))) t := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have := log_gronwall_strict hC1 (mem_Ioi.mp hδ) hφ0 hint hineqC t ht
    exact (hineqC t ht).trans this.le
  have := ge_of_tendsto hlim hev
  simpa [gronwallComp] using this

theorem lnStar_eq (s : ℝ) : lnStar s = min s 1 + Real.log (max s 1) := by
  by_cases h : s ≤ 1
  · simp [lnStar_of_le_one h, min_eq_left h, max_eq_right h]
  · have h' : 1 ≤ s := (not_le.mp h).le
    rw [lnStar_of_one_le h', min_eq_right h', max_eq_left h']

theorem continuous_lnStar : Continuous lnStar := by
  have : lnStar = fun s => min s 1 + Real.log (max s 1) := funext lnStar_eq
  rw [this]
  refine Continuous.add (by fun_prop) (Continuous.log (by fun_prop) (fun s => ?_))
  exact (lt_of_lt_of_le one_pos (le_max_right s 1)).ne'

/-- **(4.34), exact consumed form** (Glassey's `ln*`, `lnstar s = if s ≤ 1 then s else 1 + log s`):
for `c, T ≥ 0` there is `C` (depending only on `c, T`) such that every continuous `y ≥ 0` on `[0,T]`
with `y(t) ≤ c (1 + ∫₀ᵗ (1 + ln* y) y)` satisfies `y ≤ C` on `[0,T]`.
Explicitly `C = exp((2 + ln max(c,1)) e^{max(c,1) T} - 2)`. -/
theorem log_gronwall_bound (c T : ℝ) (_hc : 0 ≤ c) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 ≤ y t) →
      (∀ t ∈ Icc 0 T, y t ≤ c * (1 + ∫ s in (0 : ℝ)..t,
        (1 + (if y s ≤ 1 then y s else 1 + Real.log (y s))) * y s)) →
      ∀ t ∈ Icc 0 T, y t ≤ C := by
  refine ⟨Real.exp ((2 + Real.log (max c 1)) * Real.exp (max c 1 * T) - 2), ?_⟩
  intro y hy hy0 hineq t ht
  have hint : IntervalIntegrable (fun s => (1 + lnStar (y s)) * y s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    have : ContinuousOn (fun s => (1 + lnStar (y s)) * y s) (Icc 0 T) :=
      (continuousOn_const.add (continuous_lnStar.comp_continuousOn hy)).mul hy
    exact this.integrableOn_Icc
  have h := log_gronwall hy0 hint hineq t ht
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hC : 1 ≤ max c 1 := le_max_right _ _
  have hlog : 0 ≤ Real.log (max c 1) := Real.log_nonneg hC
  have : Real.exp (max c 1 * t) ≤ Real.exp (max c 1 * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))
  nlinarith

end TerminalFieldCoulomb.Glassey.Analytic
