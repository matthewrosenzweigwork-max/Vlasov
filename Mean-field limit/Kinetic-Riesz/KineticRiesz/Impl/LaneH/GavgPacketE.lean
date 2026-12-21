module

public import KineticRiesz.Impl.LaneH.GavgPotSelf
public import KineticRiesz.Impl.LaneH.GavgMeanFin
public import KineticRiesz.Frozen.Shared.spatialDensity

/-! # Lane H checked helpers: lem:gavg chain, node G10 (potential energy), packet input of the self terms
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `lintegral_packet_eq_one`: `G_u` keeps unit mass (Liouville, `lintegral_sol_comp_flow`);
* `spatial_packet_le`: `ρ_{G_u} ≤ C(1+|u|)^{-d}` (lem:packet decay clause `hρ`);
* `selfSigma`, `self_bound_packet`: one ideal component at `u = ±A` has `g_s * ρ_j ≤ L σ(A, ε)` with
  `σ(A, ε) = (1/s)((C(1+A)^{-d} + ε V)(1+A)^{d-s} N + (1+A)^{-s}(1 + ε V'))` (l.7896-7903). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem lintegral_packet_eq_one (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0 : IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (u : ℝ) : ∫⁻ z, ENNReal.ofReal (G u z) = 1 := by
  have ha : min u (-1) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hb : (0 : ℝ) ≤ max u 1 := zero_le_one.trans (le_max_right _ _)
  have hab : min u (-1) < max u 1 := by
    linarith [min_le_right u (-1), le_max_right u 1]
  obtain ⟨h1, h2⟩ := hG _ _ ha hb
  have := lintegral_sol_comp_flow (Or.inl hs) hab ha hb h1.1 h2
    ⟨min_le_left _ _, le_max_left _ _⟩ (fun _ => 1)
  simp only [mul_one] at this
  rw [this, ← ofReal_integral_eq_lintegral_ofReal hG0.2.1 (ae_of_all _ hG0.1), hG0.2.2,
    ENNReal.ofReal_one]

theorem spatial_packet_le (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0nn : ∀ z, 0 ≤ G 0 z)
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {C : ℝ} (hρ : ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) (u : ℝ) (y : Pos d) :
    ∫⁻ v, ENNReal.ofReal (G u (y, v)) ≤ ENNReal.ofReal (C * (1 + |u|) ^ (-(d : ℝ))) := by
  have ha : min u (-1) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hb : (0 : ℝ) ≤ max u 1 := zero_le_one.trans (le_max_right _ _)
  obtain ⟨h1, -⟩ := hG _ _ ha hb
  have hint := h1.1.density_integrable u ⟨min_le_left _ _, le_max_left _ _⟩ y
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun v => packet_nonneg hs hG0nn hG u _)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hρ u y))

theorem packet_C_nonneg {G : ℝ → Phase d → ℝ} {C : ℝ}
    (hρ : ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) : 0 ≤ C := by
  have h := (abs_nonneg _).trans (hρ 0 0)
  simpa using h

/-- The self-term constant `σ(A, ε)`. -/
@[expose] noncomputable def selfSigma (d : ℕ) (s C A ε R : ℝ) : ℝ :=
  (1 / s) * ((C * (1 + A) ^ (-(d : ℝ)) + ε * (volume (Metric.closedBall (0 : Pos d) R)).toReal) *
      ((1 + A) ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
    (1 + A) ^ (-s) * (1 + ε * (volume (Metric.closedBall (0 : Phase d) R)).toReal))

theorem self_bound_packet (hd : 1 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0 : IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {C : ℝ} (hρ : ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ)))
    {L : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : ℓ ^ (-s) = L) {u A : ℝ} (hu : |u| = A)
    {Ru : ℝ} (hRu : ∀ w ∈ tsupport (G u), ‖w‖ ≤ Ru) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {F : Phase d → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) {cj pj : Pos d}
    (hclose : ∀ (y v : Pos d),
      |ℓ ^ d * F (ℓ • y, v) - G u (y - ℓ⁻¹ • cj - u • pj, v - pj)| ≤ ε)
    (hsupp : ∀ (y v : Pos d), F (ℓ • y, v) ≠ 0 → ∃ w ∈ tsupport (G u),
      ‖((y - ℓ⁻¹ • cj - u • pj, v - pj) : Phase d) - w‖ ≤ ε) (x : Pos d) :
    ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * spatialDensityL F y ≤
      ENNReal.ofReal (L * selfSigma d s C A ε (Ru + 1)) := by
  have hA0 : 0 ≤ A := hu ▸ abs_nonneg u
  have hC0 := packet_C_nonneg hρ
  have hGm : Measurable (G u) := (packet_continuous hG u).measurable
  have hG0nn : ∀ z, 0 ≤ G u z := packet_nonneg hs hG0.1 hG u
  have h := self_comp_bound hd hs.1 hs.2 hℓ hFm hF0 hGm hG0nn (a := ℓ⁻¹ • cj + u • pj) (p := pj)
    (R := Ru + 1) (M := C * (1 + A) ^ (-(d : ℝ))) hε0 (by positivity)
    (fun y v => by
      have := hclose y v
      rw [sub_sub] at this
      linarith [(abs_le.1 this).2])
    (fun y v hne => by
      obtain ⟨w, hw, hwd⟩ := hsupp y v hne
      rw [sub_sub] at hwd
      calc ‖((y - (ℓ⁻¹ • cj + u • pj), v - pj) : Phase d)‖
          ≤ ‖((y - (ℓ⁻¹ • cj + u • pj), v - pj) : Phase d) - w‖ + ‖w‖ := norm_le_norm_sub_add _ _
        _ ≤ ε + Ru := add_le_add hwd (hRu w hw)
        _ ≤ Ru + 1 := by linarith)
    (fun y => by
      have := spatial_packet_le hs hG0.1 hG hρ u y
      rwa [hu] at this)
    (lintegral_packet_eq_one hs hG0 hG u).le (r := 1 + A) (by linarith) x
  rw [hLℓ] at h
  exact h

end KineticRiesz.Impl.LaneH
