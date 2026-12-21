module

public import KineticRiesz.Impl.LaneE.C4FieldPhase

/-!
# th:main approximation chain, C4.2 node H2.boot B1: time-`t` decomposition of the field gap (source l.5359-5363)

`FieldOK h` (integrable velocity slices, `C¹` compactly supported spatial density) makes the field linear (`field_lin2`, via the
convolution form `SingIBP.rieszFieldSmooth_eq_conv`); `fieldOK_of_c1` gives it for `C¹` phase functions of bounded support.
`field_gap_decomp`: with `g = m⁻¹ (B ∘ Zi)(F₀ ∘ Zi)` (eq:cuttransport, `cut_transport`) and `f = F₀ ∘ Yi` (`flow_rep`),
`E[g] - E[f] = E[F₀∘Zi - F₀∘Yi] - E[(1 - B∘Zi)(F₀∘Zi)] + (m⁻¹ - 1) E[(B∘Zi)(F₀∘Zi)]`: transport gap (C4DiffC1/C4FieldPhase),
omitted part (C4Omit/C4FieldC1), mass renormalisation (C4CutMass); `fderiv_field_gap_decomp` is the same identity for the
derivative (`FieldOK.contDiff_field`). Pure time-`t` identity; no bootstrap hypothesis.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric

variable {d : ℕ}

/-- Side conditions under which the field is linear: integrable velocity slices, `C¹` compactly supported density. -/
def FieldOK (h : Phase d → ℝ) : Prop :=
  (∀ x, Integrable (fun v => h (x, v))) ∧ ContDiff ℝ 1 (spatialDensity h) ∧ HasCompactSupport (spatialDensity h)

theorem spatialDensity_lin2 {h₁ h₂ : Phase d → ℝ} (h1 : ∀ x, Integrable (fun v => h₁ (x, v)))
    (h2 : ∀ x, Integrable (fun v => h₂ (x, v))) (a b : ℝ) :
    spatialDensity (fun z => a * h₁ z + b * h₂ z) = a • spatialDensity h₁ + b • spatialDensity h₂ := by
  funext x
  simp only [spatialDensity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((h1 x).const_mul a) ((h2 x).const_mul b), integral_const_mul, integral_const_mul]

theorem FieldOK.lin2 {h₁ h₂ : Phase d → ℝ} (h1 : FieldOK h₁) (h2 : FieldOK h₂) (a b : ℝ) :
    FieldOK (fun z => a * h₁ z + b * h₂ z) := by
  refine ⟨fun x => ((h1.1 x).const_mul a).add ((h2.1 x).const_mul b), ?_, ?_⟩
  · rw [spatialDensity_lin2 h1.1 h2.1]
    exact (h1.2.1.const_smul a).add (h2.2.1.const_smul b)
  · rw [spatialDensity_lin2 h1.1 h2.1]
    exact (h1.2.2.smul_left).add h2.2.2.smul_left

/-- Linearity of the field on `FieldOK` functions (convolution form, `SingIBP.rieszFieldSmooth_eq_conv`). -/
theorem field_lin2 {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {h₁ h₂ : Phase d → ℝ} (h1 : FieldOK h₁)
    (h2 : FieldOK h₂) (a b : ℝ) :
    rieszFieldSmooth s (fun z => a * h₁ z + b * h₂ z) = a • rieszFieldSmooth s h₁ + b • rieszFieldSmooth s h₂ := by
  have hd : 1 ≤ d := SingIBP.one_le_d_of hs0 hsd
  have h12 := h1.lin2 h2 a b
  have hK : LocallyIntegrable (rieszForce (d := d) s) := LaneA.locallyIntegrable_rieszForce hd hs0 hsd
  rw [SingIBP.rieszFieldSmooth_eq_conv hs0 hsd h12.2.1 h12.2.2, SingIBP.rieszFieldSmooth_eq_conv hs0 hsd h1.2.1 h1.2.2,
    SingIBP.rieszFieldSmooth_eq_conv hs0 hsd h2.2.1 h2.2.2, spatialDensity_lin2 h1.1 h2.1,
    ConvolutionExists.distrib_add, convolution_smul, convolution_smul]
  · exact (h1.2.2.smul_left (f := fun _ => a)).convolutionExists_right _ hK ((h1.2.1.continuous).const_smul a)
  · exact (h2.2.2.smul_left (f := fun _ => b)).convolutionExists_right _ hK ((h2.2.1.continuous).const_smul b)
/-- A `C¹` phase function with bounded support and bounded value/derivative is `FieldOK`. -/
theorem fieldOK_of_c1 {h : Phase d → ℝ} (hh : ContDiff ℝ 1 h) {R G M : ℝ} (hR : ∀ z, h z ≠ 0 → ‖z‖ ≤ R)
    (hG : ∀ z, ‖fderiv ℝ h z‖ ≤ G) (hM : ∀ z, |h z| ≤ M) : FieldOK h := by
  refine ⟨fun x => ?_, contDiff_spatialDensity hh hR hG hM, ?_⟩
  · refine (hh.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun v hv => ?_
    by_contra hne
    exact hv (mem_closedBall_zero_iff.2 ((norm_snd_le (x, v)).trans (hR _ hne)))
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun y hy => ?_
    have : ∀ v, h (y, v) = 0 := fun v => by
      by_contra hne
      exact hy (mem_closedBall_zero_iff.2 ((norm_fst_le (y, v)).trans (hR _ hne)))
    simp [spatialDensity, this]

/-- H2.boot B1 (source l.5359-5363): time-`t` decomposition of the field gap. With `U = F₀ ∘ Zi` (uncut data along the
cut flow), `F = F₀ ∘ Yi` (reference), `g = m⁻¹ (B ∘ Zi) U` (eq:cuttransport) and `f = F` (flow_rep):
`E[g] - E[f] = E[U - F] - E[(1 - B ∘ Zi) U] + (m⁻¹ - 1) E[(B ∘ Zi) U]`. -/
theorem field_gap_decomp {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {F₀ B : Phase d → ℝ} {m : ℝ}
    {Zi Yi : Phase d → Phase d} {g f : Phase d → ℝ} (hg : ∀ w, g w = m⁻¹ * (B (Zi w) * F₀ (Zi w)))
    (hf : ∀ w, f w = F₀ (Yi w))
    (h1 : FieldOK (fun w => F₀ (Zi w) - F₀ (Yi w)))
    (h2 : FieldOK (fun w => (1 - B (Zi w)) * F₀ (Zi w)))
    (h3 : FieldOK (fun w => B (Zi w) * F₀ (Zi w))) :
    rieszFieldSmooth s g - rieszFieldSmooth s f =
      rieszFieldSmooth s (fun w => F₀ (Zi w) - F₀ (Yi w)) -
        rieszFieldSmooth s (fun w => (1 - B (Zi w)) * F₀ (Zi w)) +
          (m⁻¹ - 1) • rieszFieldSmooth s (fun w => B (Zi w) * F₀ (Zi w)) := by
  set P1 : Phase d → ℝ := fun w => F₀ (Zi w) - F₀ (Yi w)
  set P2 : Phase d → ℝ := fun w => (1 - B (Zi w)) * F₀ (Zi w)
  set P3 : Phase d → ℝ := fun w => B (Zi w) * F₀ (Zi w)
  have hge : g = fun z => m⁻¹ * P3 z + 0 * P3 z := by funext z; simp only [P3, hg z]; ring
  have hfe : f = fun z => 1 * (fun z => 1 * P2 z + 1 * P3 z) z + (-1) * P1 z := by
    funext z; simp only [P1, P2, P3, hf z]; ring
  rw [hge, hfe, field_lin2 hs0 hsd h3 h3, field_lin2 hs0 hsd (h2.lin2 h3 1 1) h1, field_lin2 hs0 hsd h2 h3]
  module
/-- The field of a `FieldOK` function is `C¹`. -/
theorem FieldOK.contDiff_field {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {h : Phase d → ℝ} (hh : FieldOK h) :
    ContDiff ℝ 1 (rieszFieldSmooth s h) := by
  have hd : 1 ≤ d := SingIBP.one_le_d_of hs0 hsd
  rw [SingIBP.rieszFieldSmooth_eq_conv hs0 hsd hh.2.1 hh.2.2]
  exact hh.2.2.contDiff_convolution_right _ (LaneA.locallyIntegrable_rieszForce hd hs0 hsd) hh.2.1

/-- B1, derivative form: `D(E[g] - E[f]) = D E[U - F] - D E[(1 - B∘Zi) U] + (m⁻¹ - 1) D E[(B∘Zi) U]`. -/
theorem fderiv_field_gap_decomp {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {F₀ B : Phase d → ℝ} {m : ℝ}
    {Zi Yi : Phase d → Phase d} {g f : Phase d → ℝ} (hg : ∀ w, g w = m⁻¹ * (B (Zi w) * F₀ (Zi w)))
    (hf : ∀ w, f w = F₀ (Yi w))
    (h1 : FieldOK (fun w => F₀ (Zi w) - F₀ (Yi w)))
    (h2 : FieldOK (fun w => (1 - B (Zi w)) * F₀ (Zi w)))
    (h3 : FieldOK (fun w => B (Zi w) * F₀ (Zi w))) (x : Pos d) :
    fderiv ℝ (fun y => rieszFieldSmooth s g y - rieszFieldSmooth s f y) x =
      fderiv ℝ (rieszFieldSmooth s (fun w => F₀ (Zi w) - F₀ (Yi w))) x -
        fderiv ℝ (rieszFieldSmooth s (fun w => (1 - B (Zi w)) * F₀ (Zi w))) x +
          (m⁻¹ - 1) • fderiv ℝ (rieszFieldSmooth s (fun w => B (Zi w) * F₀ (Zi w))) x := by
  have he := field_gap_decomp hs0 hsd hg hf h1 h2 h3
  have hD : ∀ {h : Phase d → ℝ}, FieldOK h → DifferentiableAt ℝ (rieszFieldSmooth s h) x := fun hh =>
    (hh.contDiff_field hs0 hsd).differentiable one_ne_zero x
  rw [show (fun y => rieszFieldSmooth s g y - rieszFieldSmooth s f y) =
    rieszFieldSmooth s g - rieszFieldSmooth s f from rfl, he,
    fderiv_add ((hD h1).sub (hD h2)) ((hD h3).const_smul _), fderiv_sub (hD h1) (hD h2), fderiv_const_smul (hD h3)]

end KineticRiesz.Impl.LaneE.C4
