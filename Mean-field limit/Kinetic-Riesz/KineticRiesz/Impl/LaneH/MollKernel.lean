module

public import KineticRiesz.Impl.LaneD.FieldPackage

/-!
# lem:local, node N3d-a: the mollified Riesz kernel is `C^∞` with bounded derivatives (author H)

Interface Workers/H/shared/N3d_interface.lean.txt (87ad11ba…), statements copied byte-for-byte.
Source l.9613-9616: "We first convolve the potential with a nonnegative smooth mollifier `χ_ε` …
For fixed `ε` the regularized force and its derivatives are bounded."

`W = mollKernel s χ = -(g_s ⋆ ∇χ)` has the shape of D's `rieszFieldSmooth`, with the density gradient
replaced by `∇χ`. So D's N3a/N3b convolution package (`contDiff_conv`, `bdd_iteratedFDeriv_conv`,
`norm_conv_le` for `s > 0`, `norm_conv_log_le` with `∫ ∇χ = 0` for `s = 0`) applies to the one-point
family `fun _ : Unit => χ`, once `χ` decays with all derivatives (`decayAllU_of_hasCompactSupport`).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH.MollKernel

open MeasureTheory
open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay
  KineticRiesz.Impl.LaneD.FieldPackage

/-- The mollified force kernel `W = -∇(g_s ⋆ χ) = -(g_s ⋆ ∇χ)` (l.9613-9616). -/
@[expose] def mollKernel {d : ℕ} (s : ℝ) (χ : Pos d → ℝ) (x : Pos d) : Pos d :=
  -∫ y, rieszPotential s y • gradient χ (x - y)

/-- The mollified phase density `(x, v) ↦ ∫ x', χ (x - x') f (x', v)`; its spatial density is `χ ⋆ ρ_f`. -/
@[expose] def mollPhase {d : ℕ} (χ : Pos d → ℝ) (f : Phase d → ℝ) (z : Phase d) : ℝ :=
  ∫ x', χ (z.1 - x') * f (x', z.2)

/-- A smooth compactly supported function decays with all derivatives, at every rate. -/
theorem decayAllU_of_hasCompactSupport {d : ℕ} {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (N : ℝ) :
    DecayAllU N (fun _ : Unit => χ) := by
  refine ⟨fun _ => hχ, fun k => ?_⟩
  have hck : Continuous (iteratedFDeriv ℝ k χ) := hχ.continuous_iteratedFDeriv (by simp)
  have hw : Continuous fun x : Pos d => (1 + ‖x‖) ^ N :=
    (continuous_const.add continuous_norm).rpow_const fun x =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne'
  have hc : HasCompactSupport fun x : Pos d => (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k χ x‖ :=
    (hχc.iteratedFDeriv k).norm.mul_left
  obtain ⟨C, hC⟩ := (hw.mul hck.norm).bounded_above_of_compact_support hc
  refine ⟨C, fun _ x => ?_⟩
  have hx1 : 0 < 1 + ‖x‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)
  have hp : 0 < (1 + ‖x‖) ^ N := Real.rpow_pos_of_pos hx1 N
  have hq : 0 ≤ (1 + ‖x‖) ^ (-N) := (Real.rpow_pos_of_pos hx1 (-N)).le
  have h1 : ‖(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k χ x‖‖ ≤ C := hC x
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (norm_nonneg _))] at h1
  have h2 : (1 + ‖x‖) ^ (-N) * (1 + ‖x‖) ^ N = 1 := by
    rw [Real.rpow_neg hx1.le, inv_mul_cancel₀ hp.ne']
  calc ‖iteratedFDeriv ℝ k χ x‖
      = (1 + ‖x‖) ^ (-N) * ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k χ x‖) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ (1 + ‖x‖) ^ (-N) * C := mul_le_mul_of_nonneg_left h1 hq
    _ = C * (1 + ‖x‖) ^ (-N) := mul_comm _ _

theorem mollKernel_eq {d : ℕ} (s : ℝ) (χ : Pos d → ℝ) :
    mollKernel s χ =
      (LinearIsometryEquiv.neg ℝ (E := Pos d)) ∘ conv (rieszPotential s) (gradient χ) :=
  rfl

/-- **N3d-a.** The mollified kernel is `C^∞` with every derivative bounded. -/
theorem mollKernel_smooth {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollKernel s χ) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (mollKernel s χ) x‖ ≤ C := by
  have hd := one_le_d hs
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  set N : ℝ := ((d + 2 : ℕ) : ℝ) with hNdef
  have hN : (d : ℝ) + 1 < N := by simp only [N]; push_cast; linarith
  have hχd := decayAllU_of_hasCompactSupport hχ hχc N
  have hG := decayAll_gradient hχd
  have h0 : ∀ i : Unit, ∫ y, (fun _ : Unit => gradient χ) i y = 0 := fun i =>
    integral_gradient_eq_zero (N := N) (by linarith) (hχd.single i)
  refine ⟨?_, fun j => ?_⟩
  · rw [mollKernel_eq]
    exact (LinearIsometryEquiv.neg ℝ (E := Pos d)).contDiff.comp
      (contDiff_conv hd (measurable_rieszPotential s) hβ hc hg hN (hG.single ()))
  have base : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
      {G : Unit → Pos d → F'}, DecayAllU N G → (∀ i, ∫ y, G i y = 0) →
      ∃ B : ℝ, ∀ i x, ‖conv (rieszPotential s) (G i) x‖ ≤ B := by
    intro F' _ _ _ G hG' h0'
    obtain ⟨C, hC0, hCw, hCA, hCI⟩ := hG'.sup_L1 (by linarith)
    rcases hs with ⟨hs0, hsd⟩ | ⟨rfl, hd2⟩
    · exact ⟨_, fun i x => norm_conv_le hd (by linarith) (by positivity)
        (abs_rieszPotential_le_bdd hs0) ((hG'.single i).integrable (by linarith)) (hCA i)
        (hCI i) x⟩
    · exact ⟨_, fun i x => norm_conv_log_le hd2 hN (hG'.1 i).continuous
        ((hG'.single i).integrable (by linarith)) (hCw i) (h0' i) x⟩
  obtain ⟨B, hB⟩ := bdd_iteratedFDeriv_conv hd (measurable_rieszPotential s) hβ hc hg hN base j hG h0
  refine ⟨B, fun x => ?_⟩
  rw [mollKernel_eq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact hB () x

end KineticRiesz.Impl.LaneH.MollKernel
