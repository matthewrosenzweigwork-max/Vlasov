module

public import KineticRiesz.Impl.LaneH.SlowUltra.CompactBranchTime
public import KineticRiesz.Impl.LaneH.SlowUltra.TargetCompact
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal

variable {d : ℕ}

theorem integral_radial_odd (c : Pos d → ℝ) (hc : ∀ x y, ‖x‖ = ‖y‖ → c x = c y)
    (k : Fin d) : ∫ x, x k * c x = 0 := by
  let A : Pos d ≃ₗᵢ[ℝ] Pos d := LinearIsometryEquiv.neg ℝ
  have h := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding (fun x => x k * c x)
  have he : (fun x => (A x) k * c (A x)) = fun x => -(x k*c x) := by
    funext x
    rw [hc (A x) x (A.norm_map x)]
    simp [A]
  rw [he,integral_neg] at h
  linarith

theorem swapFirstTwo_zero (hd : 2 ≤ d) (x : Pos d) :
    (swapFirstTwo hd x) ⟨0,by omega⟩ = x ⟨1,by omega⟩ := by simp [swapFirstTwo]

theorem swapFirstTwo_one (hd : 2 ≤ d) (x : Pos d) :
    (swapFirstTwo hd x) ⟨1,by omega⟩ = x ⟨0,by omega⟩ := by simp [swapFirstTwo]

theorem radial_second_diff_zero (hd : 2 ≤ d) (c : Pos d → ℝ)
    (hc : ∀ x y, ‖x‖ = ‖y‖ → c x = c y) :
    ∫ x, (x ⟨0,by omega⟩ ^ 2 - x ⟨1,by omega⟩ ^ 2) * c x = 0 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let A := swapIso hd
  let w : Pos d → ℝ := fun x => (x i ^ 2 - x j ^ 2) * c x
  have h := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding w
  have he : w ∘ A = fun x => -w x := by
    funext x
    change (((A x) i)^2 - ((A x) j)^2) * c (A x) = -w x
    rw [hc (A x) x (A.norm_map x),show (A x) i = x j from swapFirstTwo_zero hd x,
      show (A x) j = x i from swapFirstTwo_one hd x]
    simp only [w]
    ring
  change (∫ x, (w ∘ A) x) = ∫ x, w x at h
  rw [he,integral_neg] at h
  change (∫ x, w x) = 0
  linarith

theorem force_swap_of_radial {s : ℝ} (hd : 2 ≤ d) {g : Phase d → ℝ}
    (hρ : ∀ x y, ‖x‖ = ‖y‖ → spatialDensity g x = spatialDensity g y)
    (x : Pos d) : rieszFieldSmooth s g (swapFirstTwo hd x) =
      swapFirstTwo hd (rieszFieldSmooth s g x) := by
  let A := swapIso hd
  have hEq : spatialDensity (fun z => g (phaseIso A z)) = spatialDensity g := by
    rw [spatialDensity_comp_iso]
    exact funext fun x => hρ (A x) x (A.norm_map x)
  have h := field_iso A s g x
  have hL : rieszFieldSmooth s (fun z => g (phaseIso A z)) x = rieszFieldSmooth s g x := by
    simp only [rieszFieldSmooth,hEq]
  rw [hL] at h
  change rieszFieldSmooth s g (A x) = A (rieszFieldSmooth s g x)
  rw [h,A.apply_symm_apply]

theorem force_moment_radial {s : ℝ} (hd : 2 ≤ d) {g : Phase d → ℝ}
    (hρ : ∀ x y, ‖x‖ = ‖y‖ → spatialDensity g x = spatialDensity g y) :
    ∫ x, (x ⟨0,by omega⟩ * rieszFieldSmooth s g x ⟨0,by omega⟩ -
      x ⟨1,by omega⟩ * rieszFieldSmooth s g x ⟨1,by omega⟩) * spatialDensity g x = 0 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let A := swapIso hd
  let w : Pos d → ℝ := fun x =>
    (x i * rieszFieldSmooth s g x i - x j * rieszFieldSmooth s g x j) * spatialDensity g x
  have h := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding w
  have he : w ∘ A = fun x => -w x := by
    funext x
    change (((A x) i) * rieszFieldSmooth s g (A x) i -
      ((A x) j) * rieszFieldSmooth s g (A x) j) * spatialDensity g (A x) = - w x
    rw [show rieszFieldSmooth s g (A x) = A (rieszFieldSmooth s g x)
        from force_swap_of_radial hd hρ x,
      hρ (A x) x (A.norm_map x),
      show (A x) i = x j from swapFirstTwo_zero hd x,
      show (A x) j = x i from swapFirstTwo_one hd x,
      show (A (rieszFieldSmooth s g x)) i = rieszFieldSmooth s g x j from swapFirstTwo_zero hd _,
      show (A (rieszFieldSmooth s g x)) j = rieszFieldSmooth s g x i from swapFirstTwo_one hd _]
    simp only [w]
    ring
  change (∫ x, (w ∘ A) x) = ∫ x, w x at h
  rw [he,integral_neg] at h
  change (∫ x, w x) = 0
  linarith

/-- The two vanishing moments for the compact target hold for the exact
packet mixture, using only its radial spatial factor. -/
theorem fCirc_initial_zero (hd : 2 ≤ d) {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hc : ∀ x y, ‖x‖ = ‖y‖ → c x = c y)
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    (hp : Continuous p) (hf : Continuous (fCirc c p G₀ U)) (hK : HasCompactSupport (fCirc c p G₀ U)) :
    (∫ z, (z.1 ⟨0,by omega⟩ ^ 2 - z.1 ⟨1,by omega⟩ ^ 2) * fCirc c p G₀ U z = 0) ∧
    (∫ z, (2*(z.1 ⟨0,by omega⟩*z.2 ⟨0,by omega⟩) -
      2*(z.1 ⟨1,by omega⟩*z.2 ⟨1,by omega⟩)) * fCirc c p G₀ U z = 0) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let f := fCirc c p G₀ U
  let q := avgShift ((densMeas G₀).map U) p
  have he : ∀ z : Phase d, f z = c z.1 * q z.2 := fCirc_eq hGm hG.1 hU hp
  have hm (k : Fin d) : Integrable (fun z => 2*(z.1 k*z.2 k) * f z) := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hCont : Continuous (fun z : Phase d => 2*(z.1 k*z.2 k) * f z) :=
      (continuous_const.mul ((h1.comp continuous_fst).mul (h1.comp continuous_snd))).mul hf
    exact hCont.integrable_of_hasCompactSupport hK.mul_left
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

end KineticRiesz.Impl.LaneH.SlowUltra
