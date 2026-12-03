import Mathlib
import TerminalFieldCoulomb.Glassey.Analytic.LogGronwall

/-!
# From the Duhamel inequality (4.33) and the field estimate (4.25) to `|f(t)|₁, |E(t)|₁ ≤ c_T`
(supporting estimate `g_density_derivative`, (4.34) and the Gronwall conclusion).

`φ(s) = |f(s)|₁`, `e(s) = |E(s)|₁`.  The differentiation of the equation along characteristics,
(4.29)–(4.33), is *not* proved here: it is the hypothesis `h433` of the conditional helper
`density_derivative_bound_of_duhamel` (a result of the classical characteristics lane).
Everything after it ((4.34) and the Gronwall step) is proved.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Filter Topology intervalIntegral

/-- **Conditional helper (`g_density_derivative`).**  Hypotheses (verbatim):
* `h433` : `φ(t) ≤ c₀ + ∫₀ᵗ (1 + e(s)) φ(s) ds` on `[0,T]` — Glassey's (4.33), obtained along
  characteristics (classical lane);
* `h425` : `e(s) ≤ c_T (1 + ln* φ(s))` on `[0,T]` — Glassey's (4.25) (proved: `field_derivative_log_bound`);
* `φ ≥ 0` continuous and `(1 + e) φ` interval integrable on `[0,T]`.
Conclusion: `φ ≤ C` and `e ≤ c_T (1 + ln* C)` on `[0,T]`, `C` depending only on `c₀, c_T, T`. -/
theorem density_derivative_bound_of_duhamel (c₀ cT T : ℝ) (hc₀ : 0 ≤ c₀) (hcT : 0 ≤ cT) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ φ e : ℝ → ℝ, ContinuousOn φ (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 ≤ φ t) →
      (∀ t ∈ Icc 0 T, 0 ≤ e t) →
      IntervalIntegrable (fun s => (1 + e s) * φ s) volume 0 T →
      (∀ t ∈ Icc 0 T, φ t ≤ c₀ + ∫ s in (0 : ℝ)..t, (1 + e s) * φ s) →
      (∀ t ∈ Icc 0 T, e t ≤ cT * (1 + lnStar (φ t))) →
      (∀ t ∈ Icc 0 T, φ t ≤ C) ∧ (∀ t ∈ Icc 0 T, e t ≤ cT * (1 + lnStar C)) := by
  set c : ℝ := max c₀ (1 + cT) with hc
  have hc0 : 0 ≤ c := (le_max_left _ _).trans' hc₀
  obtain ⟨C, hC⟩ := log_gronwall_bound c T hc0 hT
  refine ⟨C, fun φ e hφc hφ0 he0 hint h433 h425 => ?_⟩
  have hw : ContinuousOn (fun s => (1 + lnStar (φ s)) * φ s) (Icc 0 T) :=
    (continuousOn_const.add (continuous_lnStar.comp_continuousOn hφc)).mul hφc
  have hwint : IntervalIntegrable (fun s => (1 + lnStar (φ s)) * φ s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]; exact hw.integrableOn_Icc
  have h434 : ∀ t ∈ Icc 0 T, φ t ≤ c * (1 + ∫ s in (0 : ℝ)..t, (1 + lnStar (φ s)) * φ s) := by
    intro t ht
    have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hle : ∫ s in (0 : ℝ)..t, (1 + e s) * φ s ≤
        ∫ s in (0 : ℝ)..t, (1 + cT) * ((1 + lnStar (φ s)) * φ s) := by
      refine intervalIntegral.integral_mono_on ht.1 (hint.mono_set ?_)
        ((hwint.mono_set ?_).const_mul _) (fun s hs => ?_)
      · rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2
      · rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2
      · have hs' := hsub s hs
        have h1 : 1 + e s ≤ (1 + cT) * (1 + lnStar (φ s)) := by
          have := h425 s hs'
          have hl := lnStar_nonneg (hφ0 s hs')
          nlinarith
        calc (1 + e s) * φ s ≤ ((1 + cT) * (1 + lnStar (φ s))) * φ s :=
              mul_le_mul_of_nonneg_right h1 (hφ0 s hs')
          _ = _ := by ring
    have hI0 : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + lnStar (φ s)) * φ s :=
      intervalIntegral.integral_nonneg ht.1 (fun s hs => mul_nonneg
        (by have := lnStar_nonneg (hφ0 s (hsub s hs)); linarith) (hφ0 s (hsub s hs)))
    rw [intervalIntegral.integral_const_mul] at hle
    have := h433 t ht
    have hm1 : c₀ ≤ c := le_max_left _ _
    have hm2 : 1 + cT ≤ c := le_max_right _ _
    nlinarith
  have hφC : ∀ t ∈ Icc 0 T, φ t ≤ C := fun t ht => hC φ hφc hφ0 (by
    intro t ht
    exact h434 t ht) t ht
  refine ⟨hφC, fun t ht => (h425 t ht).trans ?_⟩
  have := lnStar_mono (hφC t ht)
  nlinarith

end TerminalFieldCoulomb.Glassey.Analytic
