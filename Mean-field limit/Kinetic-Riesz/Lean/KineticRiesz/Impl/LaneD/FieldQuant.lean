module

public import KineticRiesz.Impl.LaneD.FieldPackage

/-!
# lem:local, node L2 (field part): quantitative field bounds (lane D)

Source: proof of lem:local, l.9625-9631: `‖∂^β F‖_∞ ≤ ‖χ g_s‖_1 ‖∇∂^β ρ‖_∞ + … ≤ C B` for `|β| ≤ m - 1`,
with `B` the weighted sup norm of the spatial derivatives of `ρ` through order `m`.

`norm_iteratedFDeriv_rieszFieldSmooth_le`: there is `K = K(d, s)` such that for every smooth rapidly
decreasing `φ`, every `k` and every `B` with `‖D^{k+1} ρ_φ x‖ ≤ B (1 + ‖x‖)^{-(d+2)}`,
`‖D^k (rieszFieldSmooth s φ) x‖ ≤ K B`. For `s = 0` the mean-zero cancellation of `FieldPackage` is used.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric

namespace KineticRiesz.Impl.LaneD.FieldQuant

open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay
  KineticRiesz.Impl.LaneD.FieldPackage

variable {d : ℕ}

/-- Base bound with an explicit constant: `‖conv g_s G x‖ ≤ K B` for mean-zero `G` with
`‖G y‖ ≤ B (1 + ‖y‖)^{-N}`. -/
theorem norm_conv_rieszPotential_le {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {N : ℝ}
    (hN : (d : ℝ) + 1 < N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : Pos d → F} {B : ℝ}, DecayAll N G → (∫ y, G y = 0) →
        (∀ y, ‖G y‖ ≤ B * (1 + ‖y‖) ^ (-N)) → ∀ x, ‖conv (rieszPotential s) G x‖ ≤ K * B := by
  have hd := one_le_d hs
  have hN0 : 0 ≤ N := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hw : Integrable (fun y : Pos d => (1 + ‖y‖) ^ (-N)) := by
    simpa [zero_sub, norm_neg] using integrable_weight (d := d) (N := N) (by linarith) 0
  have hB0 : ∀ {F : Type} [NormedAddCommGroup F] {G : Pos d → F} {B : ℝ},
      (∀ y, ‖G y‖ ≤ B * (1 + ‖y‖) ^ (-N)) → 0 ≤ B := by
    intro F _ G B hG
    have := (norm_nonneg _).trans (hG 0)
    have hp : (0 : ℝ) < (1 + ‖(0 : Pos d)‖) ^ (-N) := by positivity
    exact nonneg_of_mul_nonneg_left this hp
  rcases hs with ⟨hs0, hsd⟩ | ⟨rfl, hd2⟩
  · have hβ : s - 1 + 1 < d := by linarith
    refine ⟨(1 / s) * (nearConst d (s - 1) + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)),
      mul_nonneg (by positivity) (add_nonneg (nearConst_nonneg hβ)
        (integral_nonneg fun y => weight_nonneg (d := d) N y)), ?_⟩
    intro F _ _ _ G B hG _ hGB x
    have hB := hB0 hGB
    have hA : ∀ y, ‖G y‖ ≤ B := fun y =>
      (hGB y).trans (by simpa using mul_le_mul_of_nonneg_left (weight_le_one (d := d) hN0 y) hB)
    have hI : ∫ y, ‖G y‖ ≤ B * ∫ y : Pos d, (1 + ‖y‖) ^ (-N) := by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hw.const_mul _)
        (ae_of_all _ fun y => hGB y)
    have h := norm_conv_le hd hβ (by positivity) (abs_rieszPotential_le_bdd hs0)
      (hG.integrable (by linarith)) hA hI x
    calc ‖conv (rieszPotential s) G x‖ ≤ 1 / s * (B * nearConst d (s - 1) +
          B * ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) := h
      _ = (1 / s) * (nearConst d (s - 1) + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) * B := by ring
  · have hβ : (-1 / 2 : ℝ) + 1 < d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    refine ⟨2 * nearConst d (-1 / 2) + ∫ w : Pos d, (1 + ‖w‖) ^ (-(N - 1)),
      add_nonneg (mul_nonneg (by norm_num) (nearConst_nonneg hβ))
        (integral_nonneg fun w => weight_nonneg (d := d) (N - 1) w), ?_⟩
    intro F _ _ _ G B hG h0 hGB x
    have h := norm_conv_log_le hd2 hN hG.continuous (hG.integrable (by linarith)) hGB h0 x
    calc ‖conv (rieszPotential 0) G x‖ ≤ 2 * B * nearConst d (-1 / 2) +
          B * ∫ w : Pos d, (1 + ‖w‖) ^ (-(N - 1)) := h
      _ = (2 * nearConst d (-1 / 2) + ∫ w : Pos d, (1 + ‖w‖) ^ (-(N - 1))) * B := by ring

/-- Propagation to all derivatives with the same constant. -/
theorem norm_iteratedFDeriv_conv_rieszPotential_le {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {N : ℝ} (hN : (d : ℝ) + 1 < N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] {G : Pos d → F} {B : ℝ}, DecayAll N G → (∫ y, G y = 0) →
        (∀ y, ‖iteratedFDeriv ℝ k G y‖ ≤ B * (1 + ‖y‖) ^ (-N)) →
          ∀ x, ‖iteratedFDeriv ℝ k (conv (rieszPotential s) G) x‖ ≤ K * B := by
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  have hd := one_le_d hs
  obtain ⟨K, hK0, hK⟩ := norm_conv_rieszPotential_le hs hN
  refine ⟨K, hK0, fun k => ?_⟩
  induction k with
  | zero =>
    intro F _ _ _ G B hG h0 hGB x
    rw [norm_iteratedFDeriv_zero]
    exact hK hG h0 (fun y => by simpa only [norm_iteratedFDeriv_zero] using hGB y) x
  | succ k ih =>
    intro F _ _ _ G B hG _ hGB x
    rw [← norm_iteratedFDeriv_fderiv, fderiv_conv hd (measurable_rieszPotential s) hβ hc hg hN hG]
    exact ih hG.fderiv (integral_fderiv_eq_zero (by linarith) hG)
      (fun y => by rw [norm_iteratedFDeriv_fderiv]; exact hGB y) x

/-- Quantitative field bound: `‖D^k F_φ x‖ ≤ K B` when `‖D^{k+1} ρ_φ‖ ≤ B (1+‖·‖)^{-(d+2)}`. -/
theorem norm_iteratedFDeriv_rieszFieldSmooth_le {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) →
      ∀ (k : ℕ) (B : ℝ),
        (∀ y, ‖iteratedFDeriv ℝ (k + 1) (spatialDensity φ) y‖ ≤ B * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) →
          ∀ x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s φ) x‖ ≤ K * B := by
  have hN : (d : ℝ) + 1 < (d : ℝ) + 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := norm_iteratedFDeriv_conv_rieszPotential_le hs hN
  refine ⟨K, hK0, fun φ hφ hdec k B hB x => ?_⟩
  have hNat : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
  have hρ : DecayAll ((d : ℝ) + 2) (spatialDensity φ) := by
    have := (decayAll_spatialDensity (ι := Unit) (fun _ => hφ)
      (fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ z => hC z⟩) (d + 2)).single ()
    rwa [hNat] at this
  have hG : DecayAll ((d : ℝ) + 2) (gradient (spatialDensity φ)) :=
    (decayAll_gradient (ι := Unit) (ρ := fun _ => spatialDensity φ)
      ⟨fun _ => hρ.1, fun k => by obtain ⟨C, hC⟩ := hρ.2 k; exact ⟨C, fun _ x => hC x⟩⟩).single ()
  have h0 := integral_gradient_eq_zero (by linarith) hρ
  have he : gradient (spatialDensity φ) =
      (InnerProductSpace.toDual ℝ (Pos d)).symm ∘ fderiv ℝ (spatialDensity φ) := rfl
  have hGB : ∀ y, ‖iteratedFDeriv ℝ k (gradient (spatialDensity φ)) y‖ ≤
      B * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := fun y => by
    rw [he, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
    exact hB y
  rw [rieszFieldSmooth_eq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact hK k hG h0 hGB x

end KineticRiesz.Impl.LaneD.FieldQuant
