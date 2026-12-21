module

public import KineticRiesz.Impl.LaneH.G4b.FrameExt2
public import KineticRiesz.Impl.LaneH.G4b.FrameExtFam
public import KineticRiesz.Impl.LaneH.KernelField

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C4c (the `hG` input of `hstab`: the clamped two-sided
frame external field is `o_L(1)` with all derivatives on the frame ball while all components stay in it; l.7737-7741)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: C4 (`Exit.lean`).
Deterministic in the centres: the staged `KernelField.extField_small_allk` (CenterEvent, centres in `closedBall 0 r`,
boosts in `closedBall 0 P`) composed with `FrameExt2.frameExt2_small` and `FrameExtFam.frameFam_hyps`. The supports of
ALL frame components must lie in `‖y‖ ≤ R` on `[T₁,T₂]` (condition C2 of C's REVIEW_PRD42); the field is clamped to
`[T₁,T₂]` (condition C3), so the bound holds at every time. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz

variable {d : ℕ}

theorem natCast_mul_rpow_inv_s {s : ℝ} (hs : s ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) * ((L : ℝ) ^ (-1 / s)) ^ s = 1 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← Real.rpow_mul hLpos.le, div_mul_cancel₀ _ hs, Real.rpow_neg_one, mul_inv_cancel₀ hLpos.ne']

/-- C4c: eventually in `L`, the clamped frame external field of every component is `≤ ε` in `C^k` on
`closedBall 0 R`, at every time, provided every frame component is supported in `‖y‖ ≤ R` on `[T₁,T₂]`. -/
theorem frameExt2_small_ev (hd : 1 ≤ d) {s D C₀ R₀ r A P R : ℝ} (hs : 0 < s) (hsd : s < d)
    (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) (hC₀ : 0 ≤ C₀) (hR₀ : 0 < R₀) (hr : 2 * r ≤ R₀)
    (hR : 0 ≤ R) (k : ℕ) :
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → (∀ j, ‖(ϖ j).1‖ ≤ r) → (∀ j, ‖(ϖ j).2‖ ≤ P) →
      ∀ (T₁ T₂ a b : ℝ) (f : ℝ → Phase d → ℝ) (comp : Fin L → ℝ → Phase d → ℝ),
      T₁ ≤ T₂ → -A ≤ T₁ → T₂ ≤ A → a ≤ T₁ * (L : ℝ) ^ (-1 / s) → T₂ * (L : ℝ) ^ (-1 / s) ≤ b →
      (∀ t ∈ Icc a b, ∀ z, f t z = (1 / (L : ℝ)) * ∑ i, comp i t z) →
      (∀ i t, IsProbDensity (comp i t)) →
      (∀ i t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp i t)) →
      (∀ i, ∀ m N : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ i' ≤ m,
        ‖z‖ ^ N * ‖iteratedFDeriv ℝ i' (comp i t) z‖ ≤ C) →
      (∀ i, ∀ u ∈ Icc T₁ T₂, ∀ z,
        frameScale ((L : ℝ) ^ (-1 / s)) (ϖ i).1 (ϖ i).2 (comp i) u z ≠ 0 → ‖z.1‖ ≤ R) →
      ∀ j, ∀ t, ∀ y ∈ closedBall (0 : Pos d) R,
        ‖iteratedFDeriv ℝ k (frameExt2 s ((L : ℝ) ^ (-1 / s)) T₁ T₂ (ϖ j).1 (ϖ j).2 f (comp j) t) y‖ ≤ ε := by
  intro ε hε
  filter_upwards [KineticRiesz.Impl.LaneH.extField_small_allk (P := P) (A := A) hd hs hD hDs hC₀ hR₀ hr hR
    k 1 ε hε, eventually_ge_atTop 1] with L hL hL1
  intro ϖ hEv hc hp T₁ T₂ a b f comp hT hAT₁ hT₂A haT hTb hsum hpd hsm hdec hsupp j t y hy
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  set ℓ : ℝ := (L : ℝ) ^ (-1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hLpos _
  have hLℓ : (L : ℝ) * ℓ ^ s = 1 := natCast_mul_rpow_inv_s hs.ne' hL1
  set u : ℝ := clamp2 T₁ T₂ t with hudef
  have hu : u ∈ Icc T₁ T₂ := clamp2_mem hT t
  have huA : |u| ≤ A := abs_le.2 ⟨hAT₁.trans hu.1, hu.2.trans hT₂A⟩
  have huab : u * ℓ ∈ Icc a b :=
    ⟨haT.trans (mul_le_mul_of_nonneg_right hu.1 hℓ.le),
      (mul_le_mul_of_nonneg_right hu.2 hℓ.le).trans hTb⟩
  have hdec' : ∀ i, ∀ m N : ℕ, ∃ C : ℝ, ∀ z,
      ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (comp i (u * ℓ)) z‖ ≤ C := fun i m N => by
    obtain ⟨C, hC⟩ := hdec i m N
    exact ⟨C, fun z => hC _ huab z m le_rfl⟩
  have hfam := frameFam_hyps hℓ ϖ (comp := comp) (u := u) (R := R) (fun i => hpd i _) (fun i => hsm i _)
    hdec' (fun i z hz => hsupp i u hu z hz)
  rw [frameExt2_clamp hT]
  exact frameExt2_small hs' hs.ne' hℓ hLℓ hu (hsum _ huab) (fun i => hsm i _) hdec' j (ϖ j).1 (ϖ j).2 k
    (hL ϖ hEv hc hp u huA _ hfam.1 hfam.2.1 hfam.2.2 j) y hy

end KineticRiesz.Impl.LaneH.G4b
