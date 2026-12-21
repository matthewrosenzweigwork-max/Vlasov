module

public import KineticRiesz.Impl.LaneH.RemStab.WinConv

/-! # Lane H checked helper: rem:stability contdep node D2 (window induction with an initial data difference)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability).
Source: rem:stability l.9886-9888 (continuous dependence on the data, "the same ... argument"); design
Workers/H/notes/RS_contdep_plan.txt.
* `conv_forward_data`: F5d-3 `conv_forward` for members with arbitrary data `g₀`: the base window uses the premise
  `|g₀ - f₀| ≤ δ0 ⟨z⟩^{-2(d+1)}` instead of equal data; the steps are `window_step` (data-generic).
* `conv_window_data`: the same on all of `[a', b']`, backward by time reversal.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory
open KineticRiesz KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- D2a. Forward window induction with an initial data difference. -/
theorem conv_forward_data {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) (A CXf : ℕ → ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ δ0 : ℝ, 0 < δ0 ∧
    ∀ {a' b' : ℝ}, a ≤ a' → a' ≤ 0 → 0 ≤ b' → b' ≤ b →
    ∀ {X : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {g : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X g₀ a' b' g →
      (∀ t ∈ Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a' b' ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc a' b', ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) →
      (∀ t ∈ Icc a' b', ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g t) y‖ ≤
        A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ t ∈ Icc a' b', ∀ x, ‖X t x‖ ≤ δ0) →
      (∀ z, |g₀ z - f₀ z| ≤ δ0 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) →
      ∀ t ∈ Icc 0 b', ∀ z, |g t z - f t z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := by
  have hf1 : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  obtain ⟨h, hh, hstep⟩ := window_step hs hf A CXf
  have key : ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∃ δ0 : ℝ, 0 < δ0 ∧
      ∀ {a' b' : ℝ}, a ≤ a' → a' ≤ 0 → 0 ≤ b' → b' ≤ b →
      ∀ {X : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {g : ℝ → Phase d → ℝ},
        IsPerturbedRieszSol s κ X g₀ a' b' g →
        (∀ t ∈ Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
        (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a' b' ×ˢ univ)) →
        (∀ j : ℕ, ∀ t ∈ Icc a' b', ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) →
        (∀ t ∈ Icc a' b', ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g t) y‖ ≤
          A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
        (∀ t ∈ Icc a' b', ∀ x, ‖X t x‖ ≤ δ0) →
        (∀ z, |g₀ z - f₀ z| ≤ δ0 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) →
        ∀ t ∈ Icc 0 b', t ≤ n * h → ∀ z, |g t z - f t z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := by
    intro n
    induction n with
    | zero =>
      intro δ hδ
      refine ⟨δ, hδ, fun {a' b'} _ _ _ _ {X g₀ g} hg _ _ _ _ _ h0d t ht htn z => ?_⟩
      have h0 : t = 0 := by simp at htn; linarith [ht.1]
      rw [h0, hg.initial, hf1.initial]
      exact h0d z
    | succ n ih =>
      intro δ hδ
      obtain ⟨δ1, hδ1, hs1⟩ := hstep δ hδ
      obtain ⟨δ2, hδ2, hP⟩ := ih (min δ δ1) (lt_min hδ hδ1)
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2,
        fun {a' b'} ha' ha'0 hb'0 hb' {X g₀ g} hg hXs hXc hXb hA hXδ h0d t ht htn z => ?_⟩
      have hw : 0 ≤ ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := by positivity
      have hX2 : ∀ t ∈ Icc a' b', ∀ x, ‖X t x‖ ≤ δ2 := fun t ht x => (hXδ t ht x).trans (min_le_right _ _)
      have h02 : ∀ z, |g₀ z - f₀ z| ≤ δ2 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := fun z =>
        (h0d z).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      by_cases hle : t ≤ n * h
      · exact (hP ha' ha'0 hb'0 hb' hg hXs hXc hXb hA hX2 h02 t ht hle z).trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hw)
      · replace hle : (n : ℝ) * h < t := not_le.1 hle
        have hc0 : 0 ≤ (n : ℝ) * h := by positivity
        have hcb : (n : ℝ) * h ≤ b' := hle.le.trans ht.2
        have hab' : a' < b' := by linarith [ht.2]
        have hW0 : ∀ z, |g (n * h) z - f (n * h) z| ≤ δ1 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := fun z =>
          (hP ha' ha'0 hb'0 hb' hg hXs hXc hXb hA hX2 h02 (n * h) ⟨hc0, hcb⟩ le_rfl z).trans
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        refine hs1 hab' ha' hb' hg hXs hXc hXb hA (fun t ht x => (hXδ t ht x).trans (min_le_left _ _))
          (n * h) t ⟨ha'0.trans hc0, hcb⟩ ⟨ha'0.trans ht.1, ht.2⟩ hle.le ?_ hW0 z
        push_cast at htn
        linarith
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_ge (b / h)
  obtain ⟨δ0, hδ0, hk⟩ := key n δ hδ
  refine ⟨δ0, hδ0, fun {a' b'} ha' ha'0 hb'0 hb' {X g₀ g} hg hXs hXc hXb hA hXδ h0d t ht z =>
    hk ha' ha'0 hb'0 hb' hg hXs hXc hXb hA hXδ h0d t ht ?_ z⟩
  have := (div_le_iff₀ hh).1 hn
  linarith [ht.2]

/-- D2b. The window induction with an initial data difference on all of `[a', b']`. -/
theorem conv_window_data {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) (A CXf : ℕ → ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ δ0 : ℝ, 0 < δ0 ∧
    ∀ {a' b' : ℝ}, a ≤ a' → a' ≤ 0 → 0 ≤ b' → b' ≤ b →
    ∀ {X : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {g : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X g₀ a' b' g →
      (∀ t ∈ Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a' b' ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc a' b', ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) →
      (∀ t ∈ Icc a' b', ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g t) y‖ ≤
        A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ t ∈ Icc a' b', ∀ x, ‖X t x‖ ≤ δ0) →
      (∀ z, |g₀ z - f₀ z| ≤ δ0 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) →
      ∀ t ∈ Icc a' b', ∀ z, |g t z - f t z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := by
  intro δ hδ
  obtain ⟨δ1, hδ1, hF⟩ := conv_forward_data hs hf A CXf δ hδ
  obtain ⟨δ2, hδ2, hB⟩ := conv_forward_data hs (isSmoothRieszSol_rev hf) A CXf δ hδ
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2,
    fun {a' b'} ha' ha'0 hb'0 hb' {X g₀ g} hg hXs hXc hXb hA hXδ h0d t ht z => ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · exact hF ha' ha'0 hb'0 hb' hg hXs hXc hXb hA (fun u hu x => (hXδ u hu x).trans (min_le_left _ _))
      (fun z => (h0d z).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) t ⟨ht0, ht.2⟩ z
  · have hR := perturbed_reverse hg
    have hm : ∀ u ∈ Icc (-b') (-a'), -u ∈ Icc a' b' := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hc : Continuous (fun p : ℝ × Pos d => ((-p.1, p.2) : ℝ × Pos d)) :=
      continuous_fst.neg.prodMk continuous_snd
    have hAR : ∀ u ∈ Icc (-b') (-a'), ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g (-u) ∘ vflip) y‖ ≤
        A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := fun u hu i y => by
      rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
      have := hA (-u) (hm u hu) i (vflip y)
      rwa [LinearIsometryEquiv.norm_map] at this
    have h0R : ∀ z, |(g₀ ∘ vflip) z - f₀ (vflip z)| ≤ δ2 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := fun z => by
      have := (h0d (vflip z)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      rwa [LinearIsometryEquiv.norm_map] at this
    have h := hB (a' := -b') (b' := -a') (by linarith) (by linarith) (by linarith) (by linarith) hR
      (fun u hu => hXs _ (hm u hu))
      (fun j => (hXc j).comp hc.continuousOn fun p hp => ⟨hm p.1 hp.1, mem_univ _⟩)
      (fun j u hu x => hXb j _ (hm u hu) x) hAR
      (fun u hu x => (hXδ _ (hm u hu) x).trans (min_le_right _ _)) h0R (-t) ⟨by linarith, by linarith [ht.1]⟩
      (vflip z)
    simp only [Function.comp_apply, neg_neg, vflip_vflip, LinearIsometryEquiv.norm_map] at h
    exact h

end KineticRiesz.Impl.LaneH.RemStab
