module
public import KineticRiesz.Impl.LaneH.SlowUltra.SchwartzMoment
public import KineticRiesz.Impl.LaneH.SlowUltra.PacketTargetTest
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal
variable {d : ℕ}

theorem fCirc_initial_zero_schwartz (hd : 2 ≤ d) {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hc : ∀ x y, ‖x‖ = ‖y‖ → c x = c y)
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    (hp : Continuous p) (F : SchwartzMap (Phase d) ℝ) (hF : ⇑F = fCirc c p G₀ U) :
    (∫ z, (z.1 ⟨0,by omega⟩ ^ 2 - z.1 ⟨1,by omega⟩ ^ 2) * fCirc c p G₀ U z = 0) ∧
    (∫ z, (2*(z.1 ⟨0,by omega⟩*z.2 ⟨0,by omega⟩) -
      2*(z.1 ⟨1,by omega⟩*z.2 ⟨1,by omega⟩)) * fCirc c p G₀ U z = 0) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let f := fCirc c p G₀ U
  let q := avgShift ((densMeas G₀).map U) p
  have he : ∀ z : Phase d, f z = c z.1 * q z.2 := fCirc_eq hGm hG.1 hU hp
  have hm (k : Fin d) : Integrable (fun z => 2*(z.1 k*z.2 k) * f z) := by
    rw [show f = ⇑F from hF.symm]
    exact (phase_poly_coordinates F k).2
  have hInt (k : Fin d) : ∫ z : Phase d, 2*(z.1 k*z.2 k) * f z = 0 := by
    have heq : (fun z : Phase d => 2*(z.1 k*z.2 k) * f z) =
        fun z => (2 * (z.1 k*c z.1)) * (z.2 k*q z.2) := by funext z; rw [he]; ring
    rw [heq]
    change (∫ z : Pos d × Pos d, (2 * (z.1 k*c z.1)) * (z.2 k*q z.2)
      ∂((volume : Measure (Pos d)).prod volume)) = 0
    rw [integral_prod_mul (fun x : Pos d => 2*(x k*c x)) (fun v : Pos d => v k*q v),
      integral_const_mul,integral_radial_odd c hc k,mul_zero,zero_mul]
  constructor
  · have heq : (fun z : Phase d => (z.1 i^2-z.1 j^2) * f z) =
      fun z => ((z.1 i ^ 2-z.1 j ^ 2)*c z.1) * q z.2 := by funext z; rw [he]; ring
    change (∫ z : Phase d, (z.1 i^2-z.1 j^2) * f z) = 0
    rw [heq]
    change (∫ z, ((z.1 i ^ 2-z.1 j ^ 2)*c z.1) * q z.2
      ∂((volume : Measure (Pos d)).prod volume)) = 0
    rw [integral_prod_mul (fun x : Pos d => (x i ^ 2-x j ^ 2)*c x) q,
      radial_second_diff_zero hd c hc,zero_mul]
  · change (∫ z : Phase d, (2*(z.1 i*z.2 i) - 2*(z.1 j*z.2 j)) * f z) = 0
    simp_rw [sub_mul]
    rw [integral_sub (hm i) (hm j), hInt i, hInt j, sub_zero]

theorem avgShift_variance_schwartz (μ : Measure (Pos d)) [IsProbabilityMeasure μ]
    {M : ℝ} (hμ : ∀ᵐ u ∂μ, ‖u‖ ≤ M)
    (P : SchwartzMap (Pos d) ℝ) (hp : IsProbDens P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y) (i : Fin d) :
    Integrable (fun v => v i ^ 2 * avgShift μ P v) ∧
      (∫ v, v i ^ 2 * avgShift μ P v) =
        (∫ v, v i ^ 2 * P v) + ∫ u, u i ^ 2 ∂μ := by
  have hpi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  set m : ℝ := ∫ v, v i ^ 2 * P v with hm
  have h0 := hp.2.1
  have hpc := P.continuous
  have h1 : Integrable (fun v => v i * P v) := schwartz_mul_quadratic P hpi (C := 2) (fun v => by
    have h := PiLp.norm_apply_le v i
    change ‖v i‖ ≤ ‖v‖ at h
    nlinarith [sq_nonneg (‖v‖-1),sq_nonneg ‖v‖])
  have h2 : Integrable (fun v => v i ^ 2 * P v) :=
    schwartz_mul_quadratic P (hpi.pow 2) (C := 1) (fun v => by
      rw [Real.norm_of_nonneg (sq_nonneg _),one_mul]
      linarith [real_coordinate_sq_le v i])
  have hU2 : Integrable (fun u : Pos d => u i ^ 2) μ := by
    refine (integrable_const ((max 0 M)^2 : ℝ)).mono' (hpi.pow 2).aestronglyMeasurable ?_
    filter_upwards [hμ] with u hu
    rw [Real.norm_eq_abs,abs_pow]
    have h : |u i| ≤ max (0 : ℝ) M := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le u i).trans (hu.trans (le_max_right 0 M))
    gcongr
  let G : Pos d → Pos d → ℝ := fun v u => v i ^ 2 * P (v-u)
  have hCont : Continuous (Function.uncurry G) :=
    ((hpi.comp continuous_fst).pow 2).mul (hpc.comp (continuous_fst.sub continuous_snd))
  have hLoc (u : Pos d) : Integrable (fun v => G v u) := by
    let f : Pos d → ℝ := fun w => (w i + u i)^2 * P w
    have hP := ((h2.add (h1.const_mul (2*u i))).add (h0.const_mul ((u i)^2)))
    have hex : f = fun w => w i^2*P w + (2*u i)*(w i*P w) + ((u i)^2)*P w := by
      funext w
      dsimp [f]
      ring
    have hf : Integrable f := by rw [hex]; exact hP
    have he : (fun v => G v u) = fun v => f (v-u) := by
      funext v
      change v i ^ 2 * P (v-u) = ((v-u) i + u i)^2 * P (v-u)
      simp [PiLp.sub_apply]
    rw [he]
    exact hf.comp_sub_right u
  have hEq (u : Pos d) : ∫ v, G v u = m + u i ^ 2 := by
    let f : Pos d → ℝ := fun w => (w i + u i)^2 * P w
    have he : (fun v => G v u) = fun v => f (v-u) := by
      funext v
      change v i ^ 2 * P (v-u) = ((v-u) i + u i)^2 * P (v-u)
      simp [PiLp.sub_apply]
    rw [he,integral_sub_right_eq_self]
    have hE : f = fun w => (w i ^ 2 * P w + (2*u i)*(w i*P w)) + u i ^ 2 * P w := by
      funext w
      simp only [f]
      ring
    have hL : Integrable (fun w => w i ^ 2 * P w + (2*u i)*(w i*P w)) := h2.add (h1.const_mul _)
    have hR : Integrable (fun w => u i ^ 2 * P w) := h0.const_mul _
    have hJ : Integrable (fun w => (2*u i)*(w i*P w)) := h1.const_mul _
    rw [hE,integral_add hL hR,integral_add h2 hJ,integral_const_mul,integral_const_mul,integral_radial_odd P hrad i,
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
  have hL : (fun v => ∫ u, G v u ∂μ) = fun v => v i ^ 2 * avgShift μ P v := by
    funext v
    change (∫ u, v i ^ 2 * P (v-u) ∂μ) = _
    rw [integral_const_mul,avgShift]
  refine ⟨by rw [← hL]; exact hG.integral_prod_left,?_⟩
  rw [← hL,integral_integral_swap (f := G) hG]
  simp_rw [hEq]
  rw [integral_add (integrable_const m) hU2,integral_const,probReal_univ,smul_eq_mul,one_mul]

theorem fCirc_velocity2_schwartz {c : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hc : IsProbDens c) (P : SchwartzMap (Pos d) ℝ) (hp : IsProbDens P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M) (i : Fin d) :
    (∫ z, z.2 i ^ 2 * fCirc c P G₀ U z) =
      (∫ v, v i ^ 2 * P v) + ∫ z, (U z i) ^ 2 ∂densMeas G₀ := by
  let μ := (densMeas G₀).map U
  have : IsProbabilityMeasure (densMeas G₀) := isProbabilityMeasure_densMeas hG
  have : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hb := map_compl_closedBall_eq_zero hGm hU (fun z hz => hUb z (subset_tsupport _ hz))
  have ha : ∀ᵐ u ∂μ, u ∈ Metric.closedBall 0 M := hb
  have hμ : ∀ᵐ u ∂μ, ‖u‖ ≤ M := ha.mono (fun _ h => mem_closedBall_zero_iff.1 h)
  have he := (avgShift_variance_schwartz μ hμ P hp hrad i).2
  have hmap : (∫ u, u i ^ 2 ∂μ) = ∫ z, (U z i)^2 ∂densMeas G₀ :=
    integral_map hU (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).aestronglyMeasurable)
  have hF : (fun z : Phase d => z.2 i ^ 2 * fCirc c P G₀ U z) =
      fun z => c z.1 * (z.2 i^2 * avgShift μ P z.2) := by
    funext z
    rw [fCirc_eq hGm hG.1 hU P.continuous,avgShift]
    ring
  rw [hF]
  change (∫ z : Pos d × Pos d, c z.1 * (z.2 i ^ 2 * avgShift μ P z.2)
    ∂((volume : Measure (Pos d)).prod volume)) = _
  rw [integral_prod_mul c (fun v => v i ^ 2 * avgShift μ P v),hc.2.2,one_mul,he,hmap]

end KineticRiesz.Impl.LaneH.SlowUltra
