module

public import KineticRiesz.Impl.LaneH.SlowUltra.TargetInitial

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- Adding a radial independent compact boost adds the same variance in all
directions and does not modify the incoming anisotropic component. -/
theorem avgShift_variance (μ : Measure (Pos d)) [IsProbabilityMeasure μ]
    {M : ℝ} (hμ : ∀ᵐ u ∂μ, ‖u‖ ≤ M)
    {p : Pos d → ℝ} (hp : IsProbDens p) (hpc : Continuous p) (hpK : HasCompactSupport p)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → p x = p y) (i : Fin d) :
    Integrable (fun v => v i ^ 2 * avgShift μ p v) ∧
      (∫ v, v i ^ 2 * avgShift μ p v) =
        (∫ v, v i ^ 2 * p v) + ∫ u, u i ^ 2 ∂μ := by
  have hpi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  set m : ℝ := ∫ v, v i ^ 2 * p v with hm
  have h0 := hp.2.1
  have h1 : Integrable (fun v => v i * p v) := (hpi.mul hpc).integrable_of_hasCompactSupport hpK.mul_left
  have h2 : Integrable (fun v => v i ^ 2 * p v) :=
    ((hpi.pow 2).mul hpc).integrable_of_hasCompactSupport hpK.mul_left
  have hU2 : Integrable (fun u : Pos d => u i ^ 2) μ := by
    refine (integrable_const ((max 0 M)^2 : ℝ)).mono' (hpi.pow 2).aestronglyMeasurable ?_
    filter_upwards [hμ] with u hu
    rw [Real.norm_eq_abs,abs_pow]
    have h : |u i| ≤ max (0 : ℝ) M := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le u i).trans (hu.trans (le_max_right 0 M))
    gcongr
  let G : Pos d → Pos d → ℝ := fun v u => v i ^ 2 * p (v-u)
  have hCont : Continuous (Function.uncurry G) :=
    ((hpi.comp continuous_fst).pow 2).mul (hpc.comp (continuous_fst.sub continuous_snd))
  have hLoc (u : Pos d) : Integrable (fun v => G v u) := by
    let f : Pos d → ℝ := fun w => (w i + u i)^2 * p w
    have hf : Integrable f :=
      ((((hpi.add continuous_const).pow 2).mul hpc)).integrable_of_hasCompactSupport hpK.mul_left
    have he : (fun v => G v u) = fun v => f (v-u) := by
      funext v
      change v i ^ 2 * p (v-u) = ((v-u) i + u i)^2 * p (v-u)
      simp [PiLp.sub_apply]
    rw [he]
    exact hf.comp_sub_right u
  have hEq (u : Pos d) : ∫ v, G v u = m + u i ^ 2 := by
    let f : Pos d → ℝ := fun w => (w i + u i)^2 * p w
    have he : (fun v => G v u) = fun v => f (v-u) := by
      funext v
      change v i ^ 2 * p (v-u) = ((v-u) i + u i)^2 * p (v-u)
      simp [PiLp.sub_apply]
    rw [he,integral_sub_right_eq_self]
    have hE : f = fun w => (w i ^ 2 * p w + (2*u i)*(w i*p w)) + u i ^ 2 * p w := by
      funext w
      simp only [f]
      ring
    have hL : Integrable (fun w => w i ^ 2 * p w + (2*u i)*(w i*p w)) := h2.add (h1.const_mul _)
    have hR : Integrable (fun w => u i ^ 2 * p w) := h0.const_mul _
    have hJ : Integrable (fun w => (2*u i)*(w i*p w)) := h1.const_mul _
    rw [hE,integral_add hL hR,integral_add h2 hJ,integral_const_mul,integral_const_mul,integral_radial_odd p hrad i,
      hp.2.2,mul_zero,add_zero,mul_one,hm]
  have hG : Integrable (Function.uncurry G) ((volume : Measure (Pos d)).prod μ) := by
    rw [integrable_prod_iff' hCont.aestronglyMeasurable]
    refine ⟨ae_of_all _ hLoc,?_⟩
    have hA : (fun u => ∫ v, ‖G v u‖) = fun u => m + u i ^ 2 := by
      funext u
      rw [← hEq]
      exact integral_congr_ae (ae_of_all _ fun v => by
        change ‖G v u‖ = G v u
        exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp.1 _)))
    change Integrable (fun u => ∫ v, ‖G v u‖) μ
    rw [hA]
    exact (integrable_const m).add hU2
  have hL : (fun v => ∫ u, G v u ∂μ) = fun v => v i ^ 2 * avgShift μ p v := by
    funext v
    change (∫ u, v i ^ 2 * p (v-u) ∂μ) = _
    rw [integral_const_mul,avgShift]
  refine ⟨by rw [← hL]; exact hG.integral_prod_left,?_⟩
  rw [← hL,integral_integral_swap (f := G) hG]
  simp_rw [hEq]
  rw [integral_add (integrable_const m) hU2,integral_const,probReal_univ,smul_eq_mul,one_mul]

end KineticRiesz.Impl.LaneH.SlowUltra
