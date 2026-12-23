module

public import KineticRiesz.Impl.LaneE.C4Boot3
public import KineticRiesz.Impl.LaneE.C4Boot4

/-!
# th:main approximation chain, C4.2 node H2.boot B3 assembly: the slice inequality on the bootstrap interval (source l.5363-5373)

`gap_slice_at` (abstract): with `δ u`, `ω u` the least sup bounds of the field gap and its derivative, the `C¹` bound of
C4Boot2.field_gap_c1_static and the flow gaps of C4Boot3.invFlow_gaps_at give `δ u + ω u ≤ c + bootConst · ∫₀ᵘ (δ + ω)`
(C4Boot4.slice_le). `gap_slice_flow`: the same for the actual reference / cut flows at time `u ≤ T`, every hypothesis on `[0,u]`
only (Q4 C5): reference phase field `K`-Lipschitz, cut phase field `K'`-Lipschitz (`K' = K + 1` under the bootstrap), and
`c` = omitted-part + mass remainders (`O(δ_cut)` for the transverse cut). With C4Boot4.gap_gronwall this is the Gronwall step
"`‖E^B - E‖_{C¹} = O_T(δ)` on this interval".
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open KineticRiesz.Impl.LaneA.LemEst
open scoped NNReal

variable {d : ℕ}

/-- H2.boot B3 slice (source l.5363-5373): at a time `u`, with `δ u`, `ω u` the least sup bounds of the field gap and of its
derivative, the bounds of C4Boot2.field_gap_c1_static (transport part `C₁ M₁ ζ`, `C₁ (M₂ ζ Λ + M₁ κ)`, remainders `c₀`, `c₁`)
and C4Boot3.invFlow_gaps_at (`ζ ≤ E ∫₀ᵘ δ`, `κ ≤ E Λ (∫₀ᵘ ω + M ζ T)`) give `δ u + ω u ≤ (c₀ + c₁) + bootConst · ∫₀ᵘ (δ + ω)`. -/
theorem gap_slice_at {gap : Pos d → Pos d} {δ ω : ℝ → ℝ} {u T C₁ M₁ M₂ M Λ E ζ κ c₀ c₁ : ℝ}
    (hu : 0 ≤ u) (hC₁ : 0 ≤ C₁) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hE : 0 ≤ E)
    (hT : 0 ≤ T) (hδc : ContinuousOn δ (Icc 0 u)) (hωc : ContinuousOn ω (Icc 0 u))
    (hδ0 : ∀ r ∈ Icc (0 : ℝ) u, 0 ≤ δ r) (hω0 : ∀ r ∈ Icc (0 : ℝ) u, 0 ≤ ω r)
    (hδu : ∀ B, (∀ x, ‖gap x‖ ≤ B) → δ u ≤ B) (hωu : ∀ B, (∀ x, ‖fderiv ℝ gap x‖ ≤ B) → ω u ≤ B)
    (hstat : ∀ x, ‖gap x‖ ≤ C₁ * (M₁ * ζ) + c₀ ∧ ‖fderiv ℝ gap x‖ ≤ C₁ * (M₂ * ζ * Λ + M₁ * κ) + c₁)
    (hζ : ζ ≤ E * ∫ r in (0 : ℝ)..u, δ r) (hκ : κ ≤ E * (Λ * ((∫ r in (0 : ℝ)..u, ω r) + M * ζ * T))) :
    δ u + ω u ≤ (c₀ + c₁) + bootConst C₁ M₁ M₂ M Λ E T * ∫ r in (0 : ℝ)..u, (δ r + ω r) := by
  have hIδ : 0 ≤ ∫ r in (0 : ℝ)..u, δ r := intervalIntegral.integral_nonneg hu hδ0
  have hIω : 0 ≤ ∫ r in (0 : ℝ)..u, ω r := intervalIntegral.integral_nonneg hu hω0
  have h1 := hδu _ fun x => (hstat x).1
  have h2 := hωu _ fun x => (hstat x).2
  have hs := slice_le hC₁ hM₁ hM₂ hM hΛ hE hT hIδ hIω hζ hκ
  rw [intervalIntegral.integral_add ((hδc.intervalIntegrable_of_Icc hu)) (hωc.intervalIntegrable_of_Icc hu)]
  linarith


/-- H2.boot B3 slice for the actual flows at time `u ∈ [0,b]`, `u ≤ T` (hypotheses on `[0,u]` only, Q4 C5): C4Boot2's
`field_gap_c1_static` at time `u` and C4Boot3's `invFlow_gaps_at` combine into
`δ u + ω u ≤ c + bootConst (C_R) M₁ M₂ M Λ e^{KT} T · ∫₀ᵘ (δ + ω)` with `c` the omitted-part and mass remainders. -/
theorem gap_slice_flow {s b : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {q : ℕ} (hq : 2 * q ≤ d)
    {f g : ℝ → Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    {Yi Zi : ℝ → Phase d → Phase d} (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w)
    (hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w) {u T : ℝ} (hu : u ∈ Icc (0 : ℝ) b) (huT : u ≤ T)
    {K K' : ℝ≥0} {δ ω : ℝ → ℝ} {M : ℝ} (hδc : Continuous δ) (hωc : Continuous ω)
    (hω0 : ∀ r ∈ Icc (0 : ℝ) u, 0 ≤ ω r) (hM0 : 0 ≤ M)
    (hV : ∀ r ∈ Icc (0 : ℝ) u, LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f r) z.1)))
    (hV' : ∀ r ∈ Icc (0 : ℝ) u, LipschitzWith K' (fun z : Phase d => (z.2, rieszFieldSmooth s (g r) z.1)))
    (hδ : ∀ r ∈ Icc (0 : ℝ) u, ∀ x, ‖rieszFieldSmooth s (g r) x - rieszFieldSmooth s (f r) x‖ ≤ δ r)
    (hω : ∀ r ∈ Icc (0 : ℝ) u, ∀ x x', ‖(rieszFieldSmooth s (g r) x - rieszFieldSmooth s (f r) x) -
      (rieszFieldSmooth s (g r) x' - rieszFieldSmooth s (f r) x')‖ ≤ ω r * ‖x - x'‖)
    (hM : ∀ r ∈ Icc (0 : ℝ) u, ∀ y a a' : Pos d, ‖rieszFieldSmooth s (f r) (y + a + a') -
      rieszFieldSmooth s (f r) (y + a) - rieszFieldSmooth s (f r) (y + a') + rieszFieldSmooth s (f r) y‖ ≤
        M * ‖a‖ * ‖a'‖)
    (hδu : ∀ B, (∀ x, ‖rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x‖ ≤ B) → δ u ≤ B)
    (hωu : ∀ B, (∀ x, ‖fderiv ℝ (fun y => rieszFieldSmooth s (g u) y - rieszFieldSmooth s (f u) y) x‖ ≤ B) →
      ω u ≤ B)
    {F₀ B : Phase d → ℝ} {m : ℝ}
    (hg : ∀ w, g u w = m⁻¹ * (B (Zi u w) * F₀ (Zi u w))) (hf : ∀ w, f u w = F₀ (Yi u w))
    (hF : ContDiff ℝ 1 F₀) (hB : ContDiff ℝ 1 B) (hZ : ContDiff ℝ 1 (Zi u)) (hY : ContDiff ℝ 1 (Yi u))
    {b1 ε C R M₀ M₁ M₂ : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hR : 0 ≤ R) (hM₂ : 0 ≤ M₂)
    (hB01 : ∀ z, 0 ≤ B z ∧ B z ≤ 1) (hb1 : ∀ z, ‖fderiv ℝ B z‖ ≤ b1)
    (hBsupp : ∀ w, 1 - B w ≠ 0 → ∃ k : Fin q, ‖pvec hq k w.1‖ ≤ ε ∧ ‖pvec hq k w.2‖ ≤ ε)
    (hf0 : ∀ z, |F₀ z| ≤ M₀) (hf1 : ∀ z, ‖fderiv ℝ F₀ z‖ ≤ M₁)
    (hf2 : ∀ p p', ‖fderiv ℝ F₀ p - fderiv ℝ F₀ p'‖ ≤ M₂ * ‖p - p'‖)
    (hΛ : ∀ w, ‖fderiv ℝ (Zi u) w‖ ≤ Real.exp (K' * T) * Real.exp (K' * T))
    (hsuppZ : ∀ z, F₀ (Zi u z) ≠ 0 → ‖z‖ ≤ R) (hsuppY : ∀ z, F₀ (Yi u z) ≠ 0 → ‖z‖ ≤ R)
    (hplane : ∀ (k : Fin q) (z : Phase d),
      ‖pvec hq k (Ψ u z).2‖ ≤ 2 * (‖((pvec hq k z.1, pvec hq k z.2) : Phase d)‖ * C)) :
    δ u + ω u ≤
      ((fieldRhoConst d s R * (M₀ * (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2)))) +
          |m⁻¹ - 1| * (fieldC1Const d s R * M₀)) +
        (fieldRhoConst d s R * ((1 * (M₁ * (Real.exp (K' * T) * Real.exp (K' * T))) +
            M₀ * (b1 * (Real.exp (K' * T) * Real.exp (K' * T)))) *
            (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2)))) +
          |m⁻¹ - 1| * (fieldC1Const d s R * (1 * (M₁ * (Real.exp (K' * T) * Real.exp (K' * T))) +
            M₀ * (b1 * (Real.exp (K' * T) * Real.exp (K' * T))))))) +
      bootConst (fieldC1Const d s R) M₁ M₂ M (Real.exp (K' * T) * Real.exp (K' * T)) (Real.exp (K * T)) T *
        ∫ r in (0 : ℝ)..u, (δ r + ω r) := by
  set Λ := Real.exp (K' * T) * Real.exp (K' * T) with hΛdef
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hK'0 : (0 : ℝ) ≤ K' := K'.2
  have hT : 0 ≤ T := hu.1.trans huT
  have hδ0 : ∀ r ∈ Icc (0 : ℝ) u, 0 ≤ δ r := fun r hr => (norm_nonneg _).trans (hδ r hr 0)
  have hIδ : 0 ≤ ∫ r in (0 : ℝ)..u, δ r := intervalIntegral.integral_nonneg hu.1 hδ0
  have hIω : 0 ≤ ∫ r in (0 : ℝ)..u, ω r := intervalIntegral.integral_nonneg hu.1 hω0
  obtain ⟨-, hζ, hκ⟩ := invFlow_gaps_at hΦ hΨ hYi hZi hu hδc hωc hω0 hM0 hV hV' hδ hω hM
  set ζ := Real.exp (K * u) * ∫ r in (0 : ℝ)..u, δ r with hζdef
  have hζ0 : 0 ≤ ζ := mul_nonneg (Real.exp_pos _).le hIδ
  have hEu : Real.exp (K * u) ≤ Real.exp (K * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huT hK0)
  have hE'u : Real.exp (K' * u) ≤ Real.exp (K' * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huT hK'0)
  have hΛu : Real.exp (K' * u) * Real.exp (K' * u) ≤ Λ :=
    mul_le_mul hE'u hE'u (Real.exp_pos _).le (Real.exp_pos _).le
  have hΛ0 : 0 ≤ Λ := by positivity
  set κ := Real.exp (K * T) * (Λ * ((∫ r in (0 : ℝ)..u, ω r) + M * ζ * T)) with hκdef
  have hκw : ∀ w, ‖fderiv ℝ (Zi u) w - fderiv ℝ (Yi u) w‖ ≤ κ := fun w => by
    refine (hκ w ((hZ.differentiable one_ne_zero) w) ((hY.differentiable one_ne_zero) w)).trans ?_
    have hin : (∫ r in (0 : ℝ)..u, ω r) + M * ζ * u ≤ (∫ r in (0 : ℝ)..u, ω r) + M * ζ * T := by
      have := mul_le_mul_of_nonneg_left huT (mul_nonneg hM0 hζ0); linarith
    have hin0 : 0 ≤ (∫ r in (0 : ℝ)..u, ω r) + M * ζ * u := by
      have := mul_nonneg (mul_nonneg hM0 hζ0) hu.1; linarith
    exact mul_le_mul hEu (mul_le_mul hΛu hin hin0 hΛ0) (by positivity) (Real.exp_pos _).le
  have hstat := field_gap_c1_static (Φ := Ψ u) hs0 hsd hq hg hf hF hB hZ hY (fun w => hZi u hu w) hε hC hR hM₂
    hB01 hb1 hBsupp hf0 hf1 hf2 hΛ (fun w => hζ w) hκw hsuppZ hsuppY hplane
  have hC₁ : 0 ≤ fieldC1Const d s R := by
    simp only [fieldC1Const]
    have := LaneA.nearConst_nonneg (d := d) hsd
    positivity
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hf1 0)
  have hζE : ζ ≤ Real.exp (K * T) * ∫ r in (0 : ℝ)..u, δ r := mul_le_mul_of_nonneg_right hEu hIδ
  refine gap_slice_at (gap := fun y => rieszFieldSmooth s (g u) y - rieszFieldSmooth s (f u) y) hu.1 hC₁ hM₁ hM₂
    hM0 hΛ0 (Real.exp_pos _).le hT hδc.continuousOn hωc.continuousOn hδ0 hω0 hδu hωu (fun x => ?_) hζE le_rfl
  obtain ⟨h1, h2⟩ := hstat x
  constructor
  · exact h1.trans_eq (by ring)
  · exact h2.trans_eq (by ring)

end KineticRiesz.Impl.LaneE.C4
