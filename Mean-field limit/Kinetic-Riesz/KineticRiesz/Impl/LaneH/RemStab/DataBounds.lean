module

public import KineticRiesz.Impl.LaneH.RemStab.WinRev

/-! # Lane H checked helper: rem:stability contdep node D1 (RS4 bounds uniform over the data)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability).
Source: rem:stability l.9886-9888 ("The same continuation argument gives continuous dependence for smooth data varying in a
common compact set with convergence of all derivatives"), with the bounds of l.9841-9856; design Workers/H/notes/RS_contdep_plan.txt.
* `fwd_bounds_data`, `stab_bounds_data`: RS4 `fwd_bounds`/`stab_bounds` with the fixed data `f₀` replaced by any data `g₀`
  with weighted bounds `A0 i` of every order; the constants depend only on `(s, d, A0, Kκ, M, CXf, B, m)`. Same proof: only the
  base window uses the data (`win_step` is data-generic).
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.L4Mol
open KineticRiesz.LaneA.LocalUniq (vflip vflip_apply vflip_vflip)

variable {d : ℕ}

/-- D1a. Uniform weighted phase bounds of every order on `[0, τ]`, forward in time, uniform over the data. -/
theorem fwd_bounds_data {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {Kκ M B : ℝ} (hKκ : 0 ≤ Kκ) (hM : 0 ≤ M)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) (A0 : ℕ → ℝ) :
    ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ B →
    ∀ {κ : ℝ} {X : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {F : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X g₀ 0 τ F →
      (∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i g₀ y‖ ≤ A0 i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ t ∈ Icc 0 τ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc 0 τ ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc 0 τ, ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) → |κ| ≤ Kκ →
      (∀ t ∈ Icc 0 τ, ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F t)) ≤ M) →
      ∀ t ∈ Icc 0 τ, ∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i (F t) y‖ ≤
        A * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
  obtain ⟨K₁, hK₁0, hW⟩ := win_step (d := d) hs hKκ hM hCXf
  set T₀ : ℝ := 1 / (1 + 2 * K₁) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  have hsm : K₁ * T₀ ^ 2 ≤ 1 / 2 := window_small hK₁0
  set n : ℕ := ⌈B / T₀⌉₊ + 1 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hBn : B / n ≤ T₀ := by
    rw [div_le_iff₀ hn0]
    have h1 : B / T₀ ≤ ⌈B / T₀⌉₊ := Nat.le_ceil _
    have h2 : (⌈B / T₀⌉₊ : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    have h3 : B ≤ T₀ * n := by rw [div_le_iff₀ hT₀0] at h1; nlinarith
    linarith
  have key : ∀ i : ℕ, i ≤ n → ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ B →
      ∀ {κ : ℝ} {X : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {F : ℝ → Phase d → ℝ},
        IsPerturbedRieszSol s κ X g₀ 0 τ F →
        (∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i g₀ y‖ ≤ A0 i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
        (∀ t ∈ Icc 0 τ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
        (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc 0 τ ×ˢ univ)) →
        (∀ j : ℕ, ∀ t ∈ Icc 0 τ, ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) → |κ| ≤ Kκ →
        (∀ t ∈ Icc 0 τ, ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F t)) ≤ M) →
        ∀ t ∈ Icc 0 ((i : ℝ) * (τ / n)), ∀ ii, ii ≤ m → ∀ y, ‖iteratedFDeriv ℝ ii (F t) y‖ ≤
          A * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
    intro i
    induction i with
    | zero =>
      intro _ m
      refine ⟨∑ i ∈ Finset.range (m + 1), |A0 i|, Finset.sum_nonneg fun i _ => abs_nonneg _,
        fun τ _ _ {κ X g₀ F} hF hF0 _ _ _ _ _ t ht ii hii y => ?_⟩
      have ht0 : t = 0 := by
        have h := ht.2
        rw [Nat.cast_zero, zero_mul] at h
        exact le_antisymm h ht.1
      rw [ht0, hF.initial]
      have hwt : 0 ≤ (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by positivity
      refine (hF0 ii y).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hwt)
      exact Finset.single_le_sum (f := fun i => |A0 i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    | succ i ih =>
      intro hi m
      obtain ⟨A₀, hA₀, hP⟩ := ih (by omega) (m + 1)
      obtain ⟨A₁, hA₁, hS⟩ := hW T₀ hT₀0.le hsm A₀ hA₀ m
      refine ⟨max A₀ A₁, le_max_of_le_left hA₀,
        fun τ hτ0 hτB {κ X g₀ F} hF hF0 hXs hXc hXb hκ hlow t ht ii hii y => ?_⟩
      have hw0 : 0 ≤ τ / n := div_nonneg hτ0 hn0.le
      set w : ℝ := τ / n with hw
      have hwT : w ≤ T₀ := (div_le_div_of_nonneg_right hτB hn0.le).trans hBn
      have hnw : (n : ℝ) * w = τ := by rw [hw]; field_simp
      set ti : ℝ := (i : ℝ) * w with hti
      have hti0 : 0 ≤ ti := mul_nonneg (Nat.cast_nonneg i) hw0
      have hti1 : ti + w ≤ τ := by
        have : ((i : ℝ) + 1) * w ≤ (n : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hw0
        rw [hnw] at this; rw [hti]; linarith
      have hsucc : ((i + 1 : ℕ) : ℝ) * w = ti + w := by rw [hti]; push_cast; ring
      have hmem : ∀ u ∈ Icc 0 w, ti + u ∈ Icc 0 τ := fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hA₀le : A₀ ≤ max A₀ A₁ := le_max_left _ _
      have hwt : 0 ≤ (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by positivity
      rcases le_or_gt t ti with htl | htl
      · exact (hP τ hτ0 hτB hF hF0 hXs hXc hXb hκ hlow t ⟨ht.1, htl⟩ ii (by omega) y).trans
          (mul_le_mul_of_nonneg_right hA₀le hwt)
      · -- window `[ti, ti + w]`
        have hF' : IsPerturbedRieszSol s κ (fun u => X (ti + u)) (F ti) 0 w (fun u => F (ti + u)) :=
          perturbed_restrict (perturbed_shift hF ti) (by linarith) (by linarith)
        have hc : Continuous (fun p : ℝ × Pos d => ((ti + p.1, p.2) : ℝ × Pos d)) :=
          (continuous_const.add continuous_fst).prodMk continuous_snd
        have h := hS w hw0 hwT (κ := κ) (X := fun u => X (ti + u)) (f₀ := F ti) (F := fun u => F (ti + u)) hF'
          (fun u hu => hXs _ (hmem u hu))
          (fun j => (hXc j).comp hc.continuousOn fun p hp => ⟨hmem p.1 hp.1, mem_univ _⟩)
          (fun j u hu x => hXb j _ (hmem u hu) x) hκ
          (fun i' hi' y' => hP τ hτ0 hτB hF hF0 hXs hXc hXb hκ hlow ti ⟨hti0, le_rfl⟩ i' hi' y')
          (fun u hu j hj1 hj3 => hlow _ (hmem u hu) j hj1 hj3)
          (t - ti) ⟨by linarith, by rw [hsucc] at ht; linarith [ht.2]⟩ ii hii y
        rw [show ti + (t - ti) = t by ring] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwt)
  intro m
  obtain ⟨A, hA0, hA⟩ := key n le_rfl m
  refine ⟨A, hA0, fun τ hτ0 hτB {κ X g₀ F} hF hF0 hXs hXc hXb hκ hlow t ht ii hii y => ?_⟩
  have hnw : (n : ℝ) * (τ / n) = τ := by field_simp
  exact hA τ hτ0 hτB hF hF0 hXs hXc hXb hκ hlow t (by rw [hnw]; exact ht) ii hii y

/-- D1b. Two-sided uniform weighted phase bounds of every order, uniform over the data. -/
theorem stab_bounds_data {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {Kκ M B : ℝ} (hKκ : 0 ≤ Kκ) (hM : 0 ≤ M)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) (A0 : ℕ → ℝ) :
    ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ a' b' : ℝ, -B ≤ a' → a' ≤ 0 → 0 ≤ b' → b' ≤ B →
    ∀ {κ : ℝ} {X : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {F : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X g₀ a' b' F →
      (∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i g₀ y‖ ≤ A0 i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ t ∈ Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a' b' ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc a' b', ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) → |κ| ≤ Kκ →
      (∀ t ∈ Icc a' b', ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F t)) ≤ M) →
      ∀ t ∈ Icc a' b', ∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i (F t) y‖ ≤
        A * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
  intro m
  obtain ⟨A, hA0, hf⟩ := fwd_bounds_data (d := d) (B := B) hs hKκ hM hCXf A0 m
  refine ⟨A, hA0, fun a' b' ha'B ha'0 hb'0 hb'B {κ X g₀ F} hF hF0 hXs hXc hXb hκ hlow t ht i hi y => ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · -- forward: `[0, b']`
    have hsub : Icc 0 b' ⊆ Icc a' b' := Icc_subset_Icc ha'0 le_rfl
    exact hf b' hb'0 hb'B (perturbed_restrict hF ha'0 le_rfl) hF0 (fun u hu => hXs u (hsub hu))
      (fun j => (hXc j).mono (prod_mono hsub subset_rfl)) (fun j u hu x => hXb j u (hsub hu) x) hκ
      (fun u hu => hlow u (hsub hu)) t ⟨ht0, ht.2⟩ i hi y
  · -- backward: reverse `[a', 0]`
    have hR := perturbed_reverse (perturbed_restrict hF le_rfl hb'0)
    rw [neg_zero] at hR
    have hm : ∀ u ∈ Icc 0 (-a'), -u ∈ Icc a' b' := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hc : Continuous (fun p : ℝ × Pos d => ((-p.1, p.2) : ℝ × Pos d)) :=
      continuous_fst.neg.prodMk continuous_snd
    have hR0 : ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g₀ ∘ vflip) y‖ ≤
        A0 i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := fun i y => by
      rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
      have := hF0 i (vflip y)
      rwa [LinearIsometryEquiv.norm_map] at this
    have h := hf (-a') (by linarith) (by linarith) hR hR0 (fun u hu => hXs _ (hm u hu))
      (fun j => (hXc j).comp hc.continuousOn fun p hp => ⟨hm p.1 hp.1, mem_univ _⟩)
      (fun j u hu x => hXb j _ (hm u hu) x) hκ
      (fun u hu j hj1 hj3 => by
        show wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F (-u) ∘ vflip)) ≤ M
        rw [spatialDensity_comp_vflip]; exact hlow _ (hm u hu) j hj1 hj3)
      (-t) ⟨by linarith, by linarith [ht.1]⟩ i hi (vflip y)
    have e : F t = (F (-(-t)) ∘ vflip) ∘ vflip := by
      funext z; simp only [Function.comp_apply, neg_neg, vflip_vflip]
    rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    rw [LinearIsometryEquiv.norm_map] at h
    exact h

end KineticRiesz.Impl.LaneH.RemStab
