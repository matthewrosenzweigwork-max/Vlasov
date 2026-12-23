module

public import KineticRiesz.Impl.LaneH.RemStab.WinPhase
public import KineticRiesz.Impl.LaneH.RemStab.StepMember

/-! # Lane H checked helper: rem:stability node RS4, part e2 (one window of a perturbed solution)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability).
Source: rem:stability l.9845-9853 (low bounds "within one of the reference norms"; the window length depends only on them;
on a window, "the higher-order convolution argument gives bounds at every fixed order starting with the smooth data").
* `perturbed_shift`, `perturbed_restrict`: time translation and restriction of `IsPerturbedRieszSol`.
* `win_step`: for a perturbed solution on `[0, w]`, `w ≤ T`, with `|κ| ≤ Kκ`, bounds `CXf j` on the external field, low
  bounds `wq_1..3 ≤ M`, and a weighted data bound `A₀` of order `≤ m + 1`, the weighted phase bound of order `≤ m` holds on
  `[0, w]` with a constant depending only on `(s, d, Kκ, M, CXf, T, A₀, m)`. The window condition is `K₁ T² ≤ 1/2`, with
  `K₁` depending only on `(s, d, Kκ, M, CXf 1)`.
  Route: `perturbed_member` (RS4-c2) → `ext_setup` (pointwise density bounds) → `K₁` from `field_le_ext` at order 1 →
  `l4_ind_ext` at order `m + 1` → `win_phase` at order `m`.
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.FieldPackage

variable {d : ℕ}

/-- Time translation of a perturbed solution. -/
theorem perturbed_shift {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) (t₀ : ℝ) :
    IsPerturbedRieszSol s κ (fun t => G (t₀ + t)) (F t₀) (a - t₀) (b - t₀) (fun t => F (t₀ + t)) := by
  have hm : ∀ t ∈ Icc (a - t₀) (b - t₀), t₀ + t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ht => hF.smooth_space _ (hm t ht), ?_, by simp only [add_zero], fun k L => ?_,
    fun t ht => hF.density_integrable _ (hm t ht), fun t ht => hF.force_integrable _ (hm t ht),
    fun t ht z => ?_⟩
  · have hc : Continuous (fun p : ℝ × Phase d => ((t₀ + p.1, p.2) : ℝ × Phase d)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    exact hF.continuous.comp hc.continuousOn fun p hp => ⟨hm p.1 hp.1, mem_univ _⟩
  · exact (hF.decay k L).imp fun C hC t ht => hC _ (hm t ht)
  · have h := hF.equation (t₀ + t) (hm t ht) z
    have hsh : HasDerivWithinAt (fun u : ℝ => t₀ + u) 1 (Icc (a - t₀) (b - t₀)) t :=
      ((hasDerivAt_id t).const_add t₀).hasDerivWithinAt
    have h2 := h.scomp t hsh fun u hu => hm u hu
    simpa only [one_smul, Function.comp_def] using h2

/-- Restriction of a perturbed solution to a sub-interval. -/
theorem perturbed_restrict {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    IsPerturbedRieszSol s κ G f₀ a' b' F := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨fun t ht => hF.smooth_space t (hsub ht),
    hF.continuous.mono (prod_mono hsub subset_rfl), hF.initial,
    fun k L => (hF.decay k L).imp fun C hC t ht => hC t (hsub ht),
    fun t ht => hF.density_integrable t (hsub ht), fun t ht => hF.force_integrable t (hsub ht),
    fun t ht z => (hF.equation t (hsub ht) z).mono hsub⟩

/-- **RS4-e2.** One window `[0, w]`, `w ≤ T`: phase bounds of order `≤ m` from the data bound of order `≤ m + 1`. -/
theorem win_step {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {Kκ M : ℝ} (hKκ : 0 ≤ Kκ) (hM : 0 ≤ M)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ T : ℝ, 0 ≤ T → K₁ * T ^ 2 ≤ 1 / 2 → ∀ A₀ : ℝ, 0 ≤ A₀ → ∀ m : ℕ,
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℝ, 0 ≤ w → w ≤ T →
    ∀ {κ : ℝ} {X : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {F : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X f₀ 0 w F →
      (∀ t ∈ Icc 0 w, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc 0 w ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc 0 w, ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) → |κ| ≤ Kκ →
      (∀ i, i ≤ m + 1 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ t ∈ Icc 0 w, ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F t)) ≤ M) →
      ∀ t ∈ Icc 0 w, ∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i (F t) y‖ ≤
        A * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
  obtain ⟨KF, hKF, hfield⟩ := field_le_ext (d := d) hs
  set K₁ : ℝ := Kκ * (KF * ((d : ℝ) ^ (1 + 1) * M)) + CXf 1 with hK₁
  have hK₁0 : 0 ≤ K₁ := add_nonneg (by positivity) (hCXf 1)
  refine ⟨K₁, hK₁0, fun T hT hsm A₀ hA₀ m => ?_⟩
  set CX : ℝ := ∑ j ∈ Finset.range (m + 2), CXf j with hCX
  have hCX0 : 0 ≤ CX := Finset.sum_nonneg fun j _ => hCXf j
  have hCXle : ∀ j, j ≤ m + 1 → CXf j ≤ CX := fun j hj =>
    Finset.single_le_sum (f := CXf) (fun i _ => hCXf i) (Finset.mem_range.2 (by omega))
  obtain ⟨C, hC⟩ := l4_ind_ext (d := d) hs hT hKκ hK₁0 hsm (M := M) hCX0 hA₀ (m + 1)
  obtain ⟨A, hA0, hA⟩ := win_phase (d := d) hs hT hKκ hCX0 (A₀ := A₀) (C := C) hA₀ m
  refine ⟨A, hA0, fun w hw0 hwT {κ X f₀ F} hF hXs hXc hXb hκ hgb hlow t ht i hi y => ?_⟩
  obtain ⟨hfes, hfed, hFJ, hXJ, hXb', Φ, Yi, hΦc, hΦ, hinv, hfe⟩ :=
    perturbed_member hs hw0 ⟨le_rfl, hw0⟩ hF hXs hXc fun j => ⟨CXf j, hXb j⟩
  have hw0' : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw0⟩
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := hF.initial ▸ hF.smooth_space 0 hw0'
  have hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C := fun k L => by
    obtain ⟨C', hC'⟩ := hF.decay k L
    exact ⟨C', fun z => by have := hC' 0 hw0' z k le_rfl; rwa [hF.initial] at this⟩
  obtain ⟨-, -, -, -, -, hwq⟩ := ext_setup hs hw0 hg hgd hfes hfed hFJ hXJ hXb' hΦc hΦ hinv hfe
  have hb : ∀ r ∈ Icc 0 w, ∀ j, 1 ≤ j → j ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F (tclamp 0 w r))) ≤ M := fun r hr j hj1 hj3 => by
    rw [tclamp_of_mem hr]; exact hlow r hr j hj1 hj3
  have hfed' : ∀ r, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (F (tclamp 0 w r)) z‖ ≤ C :=
    fun r k L => (hfed k L).imp fun C hC z => hC r z
  have hK1t : ∀ r ∈ Icc 0 w, ∀ x, ‖iteratedFDeriv ℝ 1
      (fun y => κ • rieszFieldSmooth s (F (tclamp 0 w r)) y + X (tclamp 0 w r) y) x‖ ≤ K₁ := by
    intro r hr x
    have hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszFieldSmooth s (F (tclamp 0 w r))) :=
      contDiff_rieszFieldSmooth hs hfes hfed r
    have h1 := norm_iteratedFDeriv_smul_add_le hFs (hXJ.1 r) κ 1 x
    have h2 : ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (F (tclamp 0 w r))) x‖ ≤
        KF * ((d : ℝ) ^ (1 + 1) * M) :=
      hfield (hfes r) (hfed' r) 1 M hM (fun I y => ((hwq 2).2 r hr I y).trans
        (mul_le_mul_of_nonneg_right (hb r hr 2 (by norm_num) (by norm_num)) (by positivity))) x
    have h3 : ‖iteratedFDeriv ℝ 1 (X (tclamp 0 w r)) x‖ ≤ CXf 1 := hXb 1 _ (tclamp_mem hw0 r) x
    have h4 : |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (F (tclamp 0 w r))) x‖ ≤
        Kκ * (KF * ((d : ℝ) ^ (1 + 1) * M)) := mul_le_mul hκ h2 (norm_nonneg _) hKκ
    rw [hK₁]
    linarith
  have hXk : ∀ r ∈ Icc 0 w, ∀ j, j ≤ m + 1 → ∀ y, ‖iteratedFDeriv ℝ j (X (tclamp 0 w r)) y‖ ≤ CX :=
    fun r _ j hj y => (hXb j _ (tclamp_mem hw0 r) y).trans (hCXle j hj)
  have hQ := hC hw0 hwT hg hgd hgb hfes hfed hFJ hXJ hXb' hΦc hΦ hinv hfe hκ hK1t hXk hb
  have h := hA hw0 hwT hg hgd (fun i' hi' y' => hgb i' (by omega) y') hfes hfed hFJ hXJ hXb' hΦc hΦ hinv hfe
    hκ (fun r hr j hj y' => hXk r hr j (by omega) y') hQ t ht i hi y
  rwa [tclamp_of_mem ht] at h

end KineticRiesz.Impl.LaneH.RemStab
