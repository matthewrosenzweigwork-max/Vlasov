module

public import KineticRiesz.Impl.LaneH.RemStab.WinStep

/-! # Lane H checked helper: rem:stability node RS4, part e3 (finite induction on the windows, forward in time)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability).
Source: rem:stability l.9847-9856 ("Subdivide into finitely many intervals of this length ... This is a finite induction
on the intervals and does not require an estimate of the top phase derivative by the density of the same order").
* `fwd_bounds`: for the fixed data `f₀`, every perturbed solution on `[0, τ]`, `τ ≤ B`, with `|κ| ≤ Kκ`, external-field
  bounds `CXf j` and low bounds `wq_1..3 ≤ M` on `[0, τ]` satisfies weighted phase bounds of every order `m` on `[0, τ]`,
  with a constant depending only on `(s, d, f₀, Kκ, M, CXf, B, m)`.
  Route: `n = ⌈B / T₀⌉₊ + 1` windows of length `τ / n ≤ T₀` (`K₁ T₀² ≤ 1/2`, `K₁` from `win_step`); induction on the window
  index `i` of `∀ m, ∃ A, ∀ member, bound on [0, i τ / n]`: window `i` is the shifted and restricted member, data at
  `i τ / n` from the induction hypothesis at order `m + 1`, then `win_step`.
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.L4Ind

variable {d : ℕ}

/-- `K₁ T₀² ≤ 1/2` for `T₀ = 1 / (1 + 2 K₁)`. -/
theorem window_small {K₁ : ℝ} (hK₁ : 0 ≤ K₁) : K₁ * (1 / (1 + 2 * K₁)) ^ 2 ≤ 1 / 2 := by
  have hp : 0 < 1 + 2 * K₁ := by linarith
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **RS4-e3.** Uniform weighted phase bounds of every order on `[0, τ]`, forward in time. -/
theorem fwd_bounds {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {Kκ M B : ℝ} (hKκ : 0 ≤ Kκ) (hM : 0 ≤ M)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) {f₀ : Phase d → ℝ}
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) :
    ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ B →
    ∀ {κ : ℝ} {X : ℝ → Pos d → Pos d} {F : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X f₀ 0 τ F →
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
      ∀ {κ : ℝ} {X : ℝ → Pos d → Pos d} {F : ℝ → Phase d → ℝ},
        IsPerturbedRieszSol s κ X f₀ 0 τ F →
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
      obtain ⟨A₀, hA₀, hA⟩ := weighted_of_decay hgd m (2 * d + 3)
      rw [cast_L] at hA
      refine ⟨A₀, hA₀, fun τ _ _ {κ X F} hF _ _ _ _ _ t ht ii hii y => ?_⟩
      have ht0 : t = 0 := by
        have h := ht.2
        rw [Nat.cast_zero, zero_mul] at h
        exact le_antisymm h ht.1
      rw [ht0, hF.initial]
      exact hA ii hii y
    | succ i ih =>
      intro hi m
      obtain ⟨A₀, hA₀, hP⟩ := ih (by omega) (m + 1)
      obtain ⟨A₁, hA₁, hS⟩ := hW T₀ hT₀0.le hsm A₀ hA₀ m
      refine ⟨max A₀ A₁, le_max_of_le_left hA₀, fun τ hτ0 hτB {κ X F} hF hXs hXc hXb hκ hlow t ht ii hii y => ?_⟩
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
      · exact (hP τ hτ0 hτB hF hXs hXc hXb hκ hlow t ⟨ht.1, htl⟩ ii (by omega) y).trans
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
          (fun i' hi' y' => hP τ hτ0 hτB hF hXs hXc hXb hκ hlow ti ⟨hti0, le_rfl⟩ i' hi' y')
          (fun u hu j hj1 hj3 => hlow _ (hmem u hu) j hj1 hj3)
          (t - ti) ⟨by linarith, by rw [hsucc] at ht; linarith [ht.2]⟩ ii hii y
        rw [show ti + (t - ti) = t by ring] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwt)
  intro m
  obtain ⟨A, hA0, hA⟩ := key n le_rfl m
  refine ⟨A, hA0, fun τ hτ0 hτB {κ X F} hF hXs hXc hXb hκ hlow t ht ii hii y => ?_⟩
  have hnw : (n : ℝ) * (τ / n) = τ := by field_simp
  exact hA τ hτ0 hτB hF hXs hXc hXb hκ hlow t (by rw [hnw]; exact ht) ii hii y

end KineticRiesz.Impl.LaneH.RemStab
