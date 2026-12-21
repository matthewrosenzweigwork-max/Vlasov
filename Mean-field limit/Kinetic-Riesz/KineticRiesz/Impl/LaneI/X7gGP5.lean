module

public import KineticRiesz.Impl.LaneI.X7gGP5b
public import KineticRiesz.Impl.LaneI.X7gGP5d
public import KineticRiesz.Impl.LaneK.X7gGP5a
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Impl.LaneD.SpatialDecay

/-!
# X7g node GP.5 (one-interval step), assembly (source l.8807-8817, l.8862-8868)

Statement: K's approved text `Workers/K/shared/X7gGP5_GP6_stmt_v1.txt` (sha e2141eb9), `X7gGP5_step`.
Route: H-b (`X7gGP5b.per_step`) gives the per-step bound with a constant `C₁(d, s, M₀, E₀, N₀)`; H-d
(`X7gGP5d.stopping_envelope`) turns it into the envelope on a short interval; the Lipschitz bound in time
comes from the bounded field.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gGP5

open Set MeasureTheory

variable {d : ℕ}

/-- The field of a smooth solution is bounded on `[0, b] × ℝ^d`. -/
theorem field_bound {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ)) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) b, ∀ x, ‖rieszFieldSmooth s (f u) x‖ ≤ B := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hsl : ∀ i : Icc (0 : ℝ) b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i =>
    LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  obtain ⟨B, hB⟩ := LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth hs hsl hdec 0
  refine ⟨B, fun u hu x => ?_⟩
  have := hB ⟨u, hu⟩ x
  rwa [norm_iteratedFDeriv_zero] at this

/-- The velocity of each characteristic is Lipschitz in time on `[0, b]`, uniformly in the label. -/
theorem velocity_lip {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ)) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∃ G : ℝ, ∀ z, ∀ u ∈ Icc (0 : ℝ) b, ∀ u' ∈ Icc (0 : ℝ) b,
      ‖(Φ u z).2 - (Φ u' z).2‖ ≤ G * |u - u'| := by
  obtain ⟨B, hB⟩ := field_bound hs0 hsd hb hf
  refine ⟨B, fun z u hu u' hu' => ?_⟩
  have h := (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (Φ u z).2) (f' := fun u => rieszFieldSmooth s (f u) (Φ u z).1) (C := B)
    (fun x hx => KineticRiesz.Impl.LaneK.X7gGP5a.hasDerivWithin_velocity hΦ z hx)
    (fun x hx => hB x hx _) hu' hu
  rwa [Real.norm_eq_abs] at h

/-- **GP.5 (one-interval step).** Constants `L₀, K` depend only on `d, s, M₀, E₀, N₀`. -/
theorem X7gGP5_step :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 < s → s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) →
    ∀ (M₀ E₀ N₀ : ℝ), ∃ (L₀ K : ℝ), 0 < L₀ ∧ L₀ ≤ 1 ∧
    ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ → HasCompactSupport f₀ → (∀ z, f₀ z ≤ M₀) →
      ((∫ z, ‖z.2‖ ^ 2 * f₀ z) +
        (∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) ≤ E₀) →
      ((∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal N₀) →
    ∀ (b : ℝ), 0 < b → ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s 1 f₀ 0 b f →
    ∀ (Φ : ℝ → Phase d → Phase d), IsSmoothCharFlow s 1 f 0 b Φ →
    ∀ (a b' : ℝ), 0 ≤ a → a ≤ b' → b' ≤ b → b' - a ≤ L₀ →
    ∀ (p : ℝ), (∀ z, ∀ u ∈ Icc (0 : ℝ) a, ‖(Φ u z).2 - z.2‖ ≤ p) →
    ∀ z, ∀ u ∈ Icc (0 : ℝ) b', ‖(Φ u z).2 - z.2‖ ≤ K * (1 + p) - 1 := by
  intro d s hd3 hs0 hsr M₀ E₀ N₀
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd : s + 1 < (d : ℝ) := by
    have h1 : 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) < (d : ℝ) - 1 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  obtain ⟨C₁, hC₁, hstep⟩ := X7gGP5b.per_step (d := d) hs0 hsd hsr M₀ E₀ N₀
  have hσ0 : 0 < s / ((d : ℝ) - 1) := div_pos hs0 hd1
  have hσ1 : s / ((d : ℝ) - 1) < 1 := by rw [div_lt_one hd1]; linarith
  set σ : ℝ := s / ((d : ℝ) - 1) with hσ
  set y : ℝ := 1 / (2 * (C₁ + 1)) with hy
  have hy0 : 0 < y := by positivity
  set L₀ : ℝ := min 1 (y ^ (1 / σ)) with hL₀
  have hL₀pos : 0 < L₀ := lt_min one_pos (Real.rpow_pos_of_pos hy0 _)
  have hL₀1 : L₀ ≤ 1 := min_le_left _ _
  have hCL : C₁ * L₀ ^ σ ≤ 1 / 2 := by
    have h1 : L₀ ^ σ ≤ (y ^ (1 / σ)) ^ σ :=
      Real.rpow_le_rpow hL₀pos.le (min_le_right _ _) hσ0.le
    have h2 : (y ^ (1 / σ)) ^ σ = y := by
      rw [← Real.rpow_mul hy0.le, one_div_mul_cancel hσ0.ne', Real.rpow_one]
    rw [h2] at h1
    have h3 : C₁ * L₀ ^ σ ≤ C₁ * y := mul_le_mul_of_nonneg_left h1 hC₁
    have h4 : C₁ * y ≤ 1 / 2 := by
      rw [hy, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine ⟨L₀, 4 + 2 * C₁, hL₀pos, hL₀1, ?_⟩
  intro f₀ hprob hc₀ hM₀ hE₀ hN₀ b hb f hf Φ hΦ a b' ha hab hb'b hL p hp z u hu
  have hp0 : 0 ≤ p := (norm_nonneg _).trans (hp z a ⟨ha, le_rfl⟩)
  have hKp : p ≤ (4 + 2 * C₁) * (1 + p) - 1 := by nlinarith
  by_cases hua : u ≤ a
  · exact (hp z u ⟨hu.1, hua⟩).trans hKp
  · have hua' : a ≤ u := (not_le.1 hua).le
    obtain ⟨G, hG⟩ := velocity_lip hs0 hsd hb hf hΦ
    have hsub : Icc a b' ⊆ Icc (0 : ℝ) b := Icc_subset_Icc ha hb'b
    have hmain := X7gGP5d.stopping_envelope (fun u z => (Φ u z).2) (fun z : Phase d => z.2)
      (a := a) (b' := b') (G := G) (σ := σ) (C₁ := C₁) (L := L₀) (p := p) hab
      (fun z u hu u' hu' => hG z u (hsub hu) u' (hsub hu')) hσ0 hσ1 hC₁ hL hCL
      (fun a₁ Δ A ha₁ hΔ hend hA2 hstop henv w => hstep f₀ hprob hM₀ hc₀ hE₀ hN₀ b hb f hf Φ hΦ a₁ Δ A w
        hΔ hA2 (Icc_subset_Icc (ha.trans ha₁) (hend.trans hb'b)) hstop henv)
      (fun z => hp z a ⟨ha, le_rfl⟩)
    have h := hmain u ⟨hua', hu.2⟩ z
    refine h.trans ?_
    nlinarith [mul_nonneg hC₁ (sub_nonneg.2 hL₀1)]

end KineticRiesz.Impl.LaneI.X7gGP5
