module

public import KineticRiesz.Pro.ClassScorePrimitive

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

open Metric

theorem cutScore_weighted {χ : ℝ → ℝ} {H t : ℝ}
    (hb : BumpWith q hq c₀ h f₀) (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (i : Fin n) (x k : Pos d)
    (hg : Continuous (fun z => h (Ψ i t 0 z)))
    (hd : ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)}) (v : Pos d) :
    let P := fun v => scorePrimitive c₀ (H * Real.log n) χ (h (Ψ i t 0 (x,v)))
    DifferentiableAt ℝ P v ∧
    compDens f₀ Ψ i t (x,v) * cutScore f₀ h χ H Ψ i t (x,v) k = fderiv ℝ P v k := by
  intro P
  let g := fun w => h (Ψ i t 0 (x,w))
  have hL := mul_nonneg hH (Real.log_natCast_nonneg n)
  have hgc : Continuous g := hg.comp (continuous_const.prodMk continuous_id)
  have hgd : ∀ w, 0 < g w → DifferentiableAt ℝ g w :=
    fun w hw => (diffAt_inr_of_contDiffOn (isOpen_lt continuous_const hg) hd
      (y := (x,w)) hw).1
  have hder := scorePrimitive_diff (c := c₀) hχ hχ0 hL hgc hgd v
  refine ⟨hder.differentiableAt, ?_⟩
  have hP : fderiv ℝ P v = scoreWeight c₀ (H * Real.log n) χ (g v) • fderiv ℝ g v := hder.fderiv
  have he : ∀ w, compDens f₀ Ψ i t (x,w) = c₀ * expNegInvGlue (g w) := by
    intro w; rw [compDens,bump_eq hb]
  rw [hP, scoreWeight, smul_apply, smul_eq_mul, cutScore]
  by_cases hv : 0 < g v
  · have hp : 0 < compDens f₀ Ψ i t (x,v) := by
      rw [he]
      exact mul_pos (bump_c_pos hb) (by rw [expNegInvGlue, ite_eq_right (not_le.mpr hv)]; exact Real.exp_pos _)
    have he' : (fun w => Real.log (compDens f₀ Ψ i t (x,w))) = (fun w => Real.log (c₀ * expNegInvGlue (g w))) :=
      funext fun w => congrArg Real.log (he w)
    rw [ite_eq_left hp, he', fderiv_log_bump (bump_c_pos hb) (hgd v hv) hv, he v,
      smul_apply, smul_eq_mul]
    unfold g
    ring
  · rw [he v]; simp [expNegInvGlue, not_lt.mp hv]

/-- Cut-score centering against a position-dependent vector, including the
integrability convention of the Bochner integral. -/
theorem integral_cutScore_zero {χ : ℝ → ℝ} {H t R : ℝ}
    (hb : BumpWith q hq c₀ h f₀) (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (i : Fin n) (K : Pos d → Pos d)
    (hg : Continuous (fun z => h (Ψ i t 0 z)))
    (hd : ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)})
    (hR : ∀ z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R) :
    ∫ z, cutScore f₀ h χ H Ψ i t z (K z.1) ∂densMeas (compDens f₀ Ψ i t) = 0 := by
  have hf : Measurable (compDens f₀ Ψ i t) := by
    simp only [bump_eq hb]
    exact (continuous_const.mul ((show ContDiff ℝ ((1:ℕ∞) : WithTop ℕ∞) expNegInvGlue from expNegInvGlue.contDiff).continuous.comp hg)).measurable
  have hnn : ∀ z, 0 ≤ compDens f₀ Ψ i t z := fun z => bump_nonneg hb _
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
  let F := fun z => compDens f₀ Ψ i t z * cutScore f₀ h χ H Ψ i t z (K z.1)
  by_cases hi : Integrable F
  · rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod F hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hi.prod_right_ae] with x hx
    let P := fun v => scorePrimitive c₀ (H * Real.log n) χ (h (Ψ i t 0 (x,v)))
    have h1 := cutScore_weighted hb hχ hχ0 hH i x (K x) hg hd
    have hPd : Differentiable ℝ P := fun v => (h1 v).1
    have hPs : HasCompactSupport P := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pos d) R) ?_
      intro v hv
      have hg' : 0 < h (Ψ i t 0 (x,v)) := by
        by_contra hh
        exact hv (scorePrimitive_zero hχ0 (mul_nonneg hH (Real.log_natCast_nonneg n))
          (le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hH (Real.log_natCast_nonneg n))
            (not_lt.mp hh)) (by norm_num)))
      have hpos : 0 < compDens f₀ Ψ i t (x,v) := by
        rw [compDens, hb.2.2.1, ite_eq_left hg']
        exact mul_pos (bump_c_pos hb) (Real.exp_pos _)
      exact mem_closedBall_zero_iff.mpr ((norm_snd_le _).trans (hR _ hpos.ne'))
    have hPi : Integrable P := hPd.continuous.integrable_of_hasCompactSupport hPs
    have hF : (fun v => F (x,v)) = fun v => fderiv ℝ P v (K x) := funext (fun v => (h1 v).2)
    rw [hF] at hx ⊢
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := P) (g := fun _ : Pos d => (1 : ℝ)) (v := K x)
      (by simpa using hx) (by simp) (by simpa using hPi) (fun v _ => hPd v) (fun v _ => differentiableAt_const _)
    simpa using hibp.symm
  · exact integral_undef hi

end KineticRiesz.Pro.Class
