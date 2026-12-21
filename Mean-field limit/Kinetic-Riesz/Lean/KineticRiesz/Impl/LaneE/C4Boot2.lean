module

public import KineticRiesz.Impl.LaneE.C4Boot1
public import KineticRiesz.Impl.LaneE.C4Omit
public import KineticRiesz.Impl.LaneE.C4DiffC1

/-!
# th:main approximation chain, C4.2 node H2.boot B2 (fixed time): `C¹` bound of the field gap (source l.5363-5372)

At a fixed time, with the cut flow inverse `Zi` and the reference flow inverse `Yi`, `field_gap_c1_static` bounds
`‖E[g] - E[f]‖` and `‖D(E[g] - E[f])‖` by the three pieces of `field_gap_decomp` (C4Boot1):
* transport gap `F₀∘Zi - F₀∘Yi` (`transport_gap_c1`: `|·| ≤ M₁ζ`, `‖D·‖ ≤ M₂ζΛ + M₁κ`, `ζ = sup‖Zi - Yi‖`, `κ = sup‖DZi - DYi‖`),
  field via C4FieldPhase;
* omitted part `(1 - B∘Zi)(F₀∘Zi)` through its spatial density (C4Omit.omit_dens_c1, `O(ε²)` volume), field via
  `field_c1_of_rho` (C4FieldC1 at orders 0, 1; constant `fieldRhoConst`);
* mass renormalisation `(m⁻¹ - 1)(B∘Zi)(F₀∘Zi)`, field via C4FieldPhase.
`norm_fderiv_invFlow_sub_le` supplies `κ` at time `t` from the backward characteristics (C4DiffC1). The remaining time
dependence (`ζ`, `ω`, `Λ` on the bootstrap interval, Q4 condition C5) is supplied by the caller (B2/B3 time step).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open KineticRiesz.Impl.LaneA.LemEst

variable {d : ℕ}

/-- `‖lsmul.flip‖ (nearConst + |B_R|)`: field bound per unit spatial-density bound (`norm_iteratedFDeriv_field_le_of_rho`). -/
noncomputable def fieldRhoConst (d : ℕ) (s R : ℝ) : ℝ :=
  ‖((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos d →L[ℝ] Pos d).flip)‖ *
    (LaneA.nearConst d s + (volume : Measure (Pos d)).real (closedBall 0 R))

theorem spatialDensity_eq_zero_of_supp {h : Phase d → ℝ} {R : ℝ} (hR : ∀ z, h z ≠ 0 → ‖z‖ ≤ R) (y : Pos d)
    (hy : R < ‖y‖) : spatialDensity h y = 0 := by
  have : ∀ v, h (y, v) = 0 := fun v => by
    by_contra hne
    exact absurd ((norm_fst_le (y, v)).trans (hR _ hne)) (not_le.2 hy)
  simp [spatialDensity, this]

/-- Field `C¹` bound from spatial-density bounds `A₀`, `A₁` (density supported in `B_R`). -/
theorem field_c1_of_rho {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {h : Phase d → ℝ}
    (hρ1 : ContDiff ℝ 1 (spatialDensity h)) {R A₀ A₁ : ℝ} (hR : ∀ z, h z ≠ 0 → ‖z‖ ≤ R)
    (hA₀ : ∀ y, |spatialDensity h y| ≤ A₀) (hA₁ : ∀ y, ‖fderiv ℝ (spatialDensity h) y‖ ≤ A₁) (x : Pos d) :
    ‖rieszFieldSmooth s h x‖ ≤ fieldRhoConst d s R * A₀ ∧
      ‖fderiv ℝ (rieszFieldSmooth s h) x‖ ≤ fieldRhoConst d s R * A₁ := by
  have hρR := spatialDensity_eq_zero_of_supp hR
  constructor
  · have := norm_iteratedFDeriv_field_le_of_rho hs0 hsd 0 hρ1 (hρ1.of_le (by norm_num)) hρR
      (A := A₀) (fun y => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hA₀ y) x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans_eq (by simp only [fieldRhoConst]; ring)
  · have := norm_iteratedFDeriv_field_le_of_rho hs0 hsd 1 hρ1 hρ1 hρR
      (A := A₁) (fun y => by rw [norm_iteratedFDeriv_one]; exact hA₁ y) x
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans_eq (by simp only [fieldRhoConst]; ring)

/-- Transport-gap piece `F₀ ∘ Zi - F₀ ∘ Yi`: `C¹`, `|·| ≤ M₁ ζ`, `‖D·‖ ≤ M₂ ζ Λ + M₁ κ`. -/
theorem transport_gap_c1 {F₀ : Phase d → ℝ} {Zi Yi : Phase d → Phase d} (hF : ContDiff ℝ 1 F₀)
    (hZ : ContDiff ℝ 1 Zi) (hY : ContDiff ℝ 1 Yi) {M₁ M₂ Λ ζ κ : ℝ} (hM₂ : 0 ≤ M₂)
    (hF1 : ∀ p, ‖fderiv ℝ F₀ p‖ ≤ M₁) (hF2 : ∀ p p', ‖fderiv ℝ F₀ p - fderiv ℝ F₀ p'‖ ≤ M₂ * ‖p - p'‖)
    (hΛ : ∀ w, ‖fderiv ℝ Zi w‖ ≤ Λ) (hζ : ∀ w, ‖Zi w - Yi w‖ ≤ ζ)
    (hκ : ∀ w, ‖fderiv ℝ Zi w - fderiv ℝ Yi w‖ ≤ κ) :
    ContDiff ℝ 1 (fun w => F₀ (Zi w) - F₀ (Yi w)) ∧ (∀ w, |F₀ (Zi w) - F₀ (Yi w)| ≤ M₁ * ζ) ∧
      ∀ w, ‖fderiv ℝ (fun w => F₀ (Zi w) - F₀ (Yi w)) w‖ ≤ M₂ * ζ * Λ + M₁ * κ := by
  have hFd : Differentiable ℝ F₀ := hF.differentiable one_ne_zero
  have hZd : Differentiable ℝ Zi := hZ.differentiable one_ne_zero
  have hYd : Differentiable ℝ Yi := hY.differentiable one_ne_zero
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hF1 0)
  refine ⟨(hF.comp hZ).sub (hF.comp hY), fun w => ?_, fun w => ?_⟩
  · rw [← Real.norm_eq_abs]
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := F₀) (fun p _ => hFd p) (fun p _ => hF1 p)
      (mem_univ (Yi w)) (mem_univ (Zi w))
    exact this.trans (mul_le_mul_of_nonneg_left (hζ w) hM₁)
  · have h1 : DifferentiableAt ℝ (fun w => F₀ (Zi w)) w := (hFd _).comp w (hZd w)
    have h2 : DifferentiableAt ℝ (fun w => F₀ (Yi w)) w := (hFd _).comp w (hYd w)
    rw [fderiv_fun_sub h1 h2]
    have := norm_fderiv_comp_sub_le (w := w) hFd (hZd w) (hYd w) hM₂ hF1 hF2 (hΛ w)
    refine this.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hκ w) hM₁))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hζ w) hM₂) ((norm_nonneg _).trans (hΛ w))
/-- H2.boot B2, fixed time (source l.5363-5372): `C¹` bound of the field gap `E[g] - E[f]` from the time-`t` flow data:
transport gap (`ζ = sup‖Zi - Yi‖`, `κ = sup‖DZi - DYi‖`), omitted part (`ε`-thin cutoff, spatial density `O(ε²)`), and mass
renormalisation `|m⁻¹ - 1|`. -/
theorem field_gap_c1_static {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {q : ℕ} (hq : 2 * q ≤ d)
    {F₀ B : Phase d → ℝ} {m : ℝ} {Zi Yi Φ : Phase d → Phase d} {g f : Phase d → ℝ}
    (hg : ∀ w, g w = m⁻¹ * (B (Zi w) * F₀ (Zi w))) (hf : ∀ w, f w = F₀ (Yi w))
    (hF : ContDiff ℝ 1 F₀) (hB : ContDiff ℝ 1 B) (hZ : ContDiff ℝ 1 Zi) (hY : ContDiff ℝ 1 Yi)
    (hΦZ : ∀ w, Φ (Zi w) = w) {b1 ε C R M₀ M₁ M₂ Λ ζ κ : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hR : 0 ≤ R) (hM₂ : 0 ≤ M₂)
    (hB01 : ∀ z, 0 ≤ B z ∧ B z ≤ 1) (hb1 : ∀ z, ‖fderiv ℝ B z‖ ≤ b1)
    (hBsupp : ∀ w, 1 - B w ≠ 0 → ∃ k : Fin q, ‖pvec hq k w.1‖ ≤ ε ∧ ‖pvec hq k w.2‖ ≤ ε)
    (hf0 : ∀ z, |F₀ z| ≤ M₀) (hf1 : ∀ z, ‖fderiv ℝ F₀ z‖ ≤ M₁)
    (hf2 : ∀ p p', ‖fderiv ℝ F₀ p - fderiv ℝ F₀ p'‖ ≤ M₂ * ‖p - p'‖)
    (hΛ : ∀ w, ‖fderiv ℝ Zi w‖ ≤ Λ) (hζ : ∀ w, ‖Zi w - Yi w‖ ≤ ζ)
    (hκ : ∀ w, ‖fderiv ℝ Zi w - fderiv ℝ Yi w‖ ≤ κ)
    (hsuppZ : ∀ z, F₀ (Zi z) ≠ 0 → ‖z‖ ≤ R) (hsuppY : ∀ z, F₀ (Yi z) ≠ 0 → ‖z‖ ≤ R)
    (hplane : ∀ (k : Fin q) (z : Phase d),
      ‖pvec hq k (Φ z).2‖ ≤ 2 * (‖((pvec hq k z.1, pvec hq k z.2) : Phase d)‖ * C)) (x : Pos d) :
    ‖rieszFieldSmooth s g x - rieszFieldSmooth s f x‖ ≤
        fieldC1Const d s R * (M₁ * ζ) +
          fieldRhoConst d s R * (M₀ * (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2)))) +
            |m⁻¹ - 1| * (fieldC1Const d s R * M₀) ∧
      ‖fderiv ℝ (fun y => rieszFieldSmooth s g y - rieszFieldSmooth s f y) x‖ ≤
        fieldC1Const d s R * (M₂ * ζ * Λ + M₁ * κ) +
          fieldRhoConst d s R * ((1 * (M₁ * Λ) + M₀ * (b1 * Λ)) *
            (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2)))) +
            |m⁻¹ - 1| * (fieldC1Const d s R * (1 * (M₁ * Λ) + M₀ * (b1 * Λ))) := by
  set P1 : Phase d → ℝ := fun w => F₀ (Zi w) - F₀ (Yi w) with hP1
  set P2 : Phase d → ℝ := fun w => (1 - B (Zi w)) * F₀ (Zi w) with hP2
  set P3 : Phase d → ℝ := fun w => B (Zi w) * F₀ (Zi w) with hP3
  set G : ℝ := 1 * (M₁ * Λ) + M₀ * (b1 * Λ) with hGdef
  -- piece 1
  obtain ⟨c1, v1, d1⟩ := transport_gap_c1 hF hZ hY hM₂ hf1 hf2 hΛ hζ hκ
  have s1 : ∀ z, P1 z ≠ 0 → ‖z‖ ≤ R := fun z hz => by
    by_cases h0 : F₀ (Zi z) = 0
    · refine hsuppY z fun h1 => hz ?_
      simp only [P1, h0, h1, sub_zero]
    · exact hsuppZ z h0
  -- piece 2
  have hb0 : ∀ z, |1 - B z| ≤ 1 := fun z => by
    rw [abs_le]; constructor <;> linarith [(hB01 z).1, (hB01 z).2]
  obtain ⟨c2, d2⟩ := omit_fderiv hB hF hZ hb0 hb1 hf0 hf1 hΛ
  have v2 : ∀ z, |P2 z| ≤ M₀ := fun z => by
    simp only [P2, abs_mul]
    exact (mul_le_mul (hb0 _) (hf0 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have s2 : ∀ z, P2 z ≠ 0 → ‖z‖ ≤ R := fun z hz =>
    hsuppZ z fun h0 => hz (by simp only [P2, h0, mul_zero])
  obtain ⟨ρ2c, ρ2v, ρ2d⟩ := omit_dens_c1 hq hB hF hZ hΦZ hε hC hR hB01 hb1 hBsupp hf0 hf1 hΛ hsuppZ hplane
  -- piece 3 as an omitted part of the cutoff `1 - B`
  have hB' : ContDiff ℝ 1 (fun z => 1 - B z) := contDiff_const.sub hB
  have hb0' : ∀ z, |1 - (fun z => 1 - B z) z| ≤ 1 := fun z => by
    simp only [sub_sub_cancel, abs_le]; constructor <;> linarith [(hB01 z).1, (hB01 z).2]
  have hb1' : ∀ z, ‖fderiv ℝ (fun z => 1 - B z) z‖ ≤ b1 := fun z => by
    rw [fderiv_const_sub, norm_neg]; exact hb1 z
  obtain ⟨c3', d3'⟩ := omit_fderiv hB' hF hZ hb0' hb1' hf0 hf1 hΛ
  have e3 : (fun z => (1 - (fun z => 1 - B z) (Zi z)) * F₀ (Zi z)) = P3 := by
    funext z; simp only [P3]; ring
  rw [e3] at c3' d3'
  have v3 : ∀ z, |P3 z| ≤ M₀ := fun z => by
    simp only [P3, abs_mul]
    have : |B (Zi z)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hB01 (Zi z)).1, (hB01 (Zi z)).2]
    exact (mul_le_mul this (hf0 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have s3 : ∀ z, P3 z ≠ 0 → ‖z‖ ≤ R := fun z hz =>
    hsuppZ z fun h0 => hz (by simp only [P3, h0, mul_zero])
  -- field bounds
  have ok1 : FieldOK P1 := fieldOK_of_c1 c1 s1 d1 v1
  have ok2 : FieldOK P2 := fieldOK_of_c1 c2 s2 d2 v2
  have ok3 : FieldOK P3 := fieldOK_of_c1 c3' s3 d3' v3
  obtain ⟨E1, D1⟩ := field_c1_of_phase hs0 (by linarith) c1 s1 d1 v1 x
  obtain ⟨E2, D2⟩ := field_c1_of_rho hs0 hsd ρ2c s2 ρ2v ρ2d x
  obtain ⟨E3, D3⟩ := field_c1_of_phase hs0 (by linarith) c3' s3 d3' v3 x
  have hdec := congrFun (field_gap_decomp hs0 hsd hg hf ok1 ok2 ok3) x
  have hdecD := fderiv_field_gap_decomp hs0 hsd hg hf ok1 ok2 ok3 x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hdec
  constructor
  · rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add E1 E2)) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left E3 (abs_nonneg _)
  · rw [hdecD]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add D1 D2)) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left D3 (abs_nonneg _)

/-- B2 time input `κ`: the derivative gap of the two inverse flows at time `t`, `Zi w = γ w 0`, `Yi w = η w 0` (backward
characteristics from `(t, w)`), is `≤ Λ (ω + M ζ) t e^{L t}` (C4DiffC1.diff_flow_lip_bwd + norm_fderiv_sub_le_of_lip). -/
theorem norm_fderiv_invFlow_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} (ht : 0 ≤ t)
    {V₁ V₂ : ℝ → E → E} {L M Λ ω ζ : ℝ} {γ η : E → ℝ → E}
    (hγ : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (γ w) (V₁ r (γ w r)) (Icc 0 t) r)
    (hη : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (η w) (V₂ r (η w r)) (Icc 0 t) r)
    (hγt : ∀ w, γ w t = w) (hηt : ∀ w, η w t = w)
    (hW : ∀ r ∈ Icc 0 t, ∀ p p', ‖(V₁ r p - V₂ r p) - (V₁ r p' - V₂ r p')‖ ≤ ω * ‖p - p'‖)
    (hL : ∀ r ∈ Icc 0 t, ∀ p p', ‖V₂ r p - V₂ r p'‖ ≤ L * ‖p - p'‖)
    (hM : ∀ r ∈ Icc 0 t, ∀ p x x', ‖V₂ r (p + x + x') - V₂ r (p + x) - V₂ r (p + x') + V₂ r p‖ ≤ M * ‖x‖ * ‖x'‖)
    (hΛ : ∀ r ∈ Icc 0 t, ∀ w w', ‖γ w r - γ w' r‖ ≤ Λ * ‖w - w'‖)
    (hζ : ∀ r ∈ Icc 0 t, ∀ w, ‖γ w r - η w r‖ ≤ ζ)
    (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hω0 : 0 ≤ ω) (hζ0 : 0 ≤ ζ) {Zi Yi : E → E}
    (hZi : ∀ w, Zi w = γ w 0) (hYi : ∀ w, Yi w = η w 0) {w : E} (hZd : DifferentiableAt ℝ Zi w)
    (hYd : DifferentiableAt ℝ Yi w) :
    ‖fderiv ℝ Zi w - fderiv ℝ Yi w‖ ≤ Λ * (ω + M * ζ) * t * Real.exp (L * t) := by
  refine norm_fderiv_sub_le_of_lip hZd hYd (by positivity) fun w' => ?_
  rw [hZi, hZi, hYi, hYi]
  exact diff_flow_lip_bwd ht hγ hη hγt hηt hW hL hM hΛ hζ hL0 hM0 hΛ0 hω0 hζ0 w w'

end KineticRiesz.Impl.LaneE.C4
