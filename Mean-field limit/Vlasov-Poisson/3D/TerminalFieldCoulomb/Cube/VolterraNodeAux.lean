import Mathlib
import TerminalFieldCoulomb.Cube.SignedDUniform
import TerminalFieldCoulomb.Cube.SignedDMeas
import TerminalFieldCoulomb.Cube.Parameters

/-!
# Elementary helpers for the `cube_volterra` (the corresponding source passage)

* `volume_closedBall_sq_rpow_le`: `|B_{N²}|^{1/p} ≤ 5 e^{6J/p}` (`J = log N`), the factor of the
  ball residual `C r e^{6J/p}` (the corresponding source passage);
* `intervalIntegrable_toReal_eLpNorm_cubeSignedD`: `s ↦ ‖D_s‖_p` is interval integrable on `[0,t]`
  along a path continuous on `[0,T]` (needed to split `∫ (t-s)(‖D_s‖_p + a²) ds`);
* `norm_pos_sub_le_of_integral_eq`: the position equation `X(t) = X(0) + ∫₀ᵗ V` and `|V| ≤ B`
  give `|X(t) - X(t₀)| ≤ B (t - t₀)` (the corresponding source passage, "velocities on `𝓔_N` are at most `C_T √N`");
* `exc_term_le` and `mesh_term_le`: the scalar bounds of the exceptional-time term
  (`C_T p t a⁻³ b N⁻³⁰ ≤ C_T T p a²`, the corresponding source passage) and of the mesh error (`O(N⁻¹⁰)`, the corresponding source passage).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Function Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

/-- `|B_{N²}|^{1/p} ≤ 5 e^{6 J / p}` with `J = log N`, for `N ≥ 1` and `p ≥ 1`. -/
theorem volume_closedBall_sq_rpow_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p) :
    volume (closedBall (0 : Space) ((N : ℝ) ^ 2)) ^ p⁻¹ ≤
      ENNReal.ofReal (5 * Real.exp (6 * Jc N / p)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 < p := by linarith
  have hpi : 0 ≤ p⁻¹ := inv_nonneg.2 hp0.le
  have hvol : volume (closedBall (0 : Space) ((N : ℝ) ^ 2)) ≤
      ENNReal.ofReal (5 * (N : ℝ) ^ 6) := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : 0 ≤ (N : ℝ) ^ 6 := by positivity
    have hpi4 : Real.pi * 4 / 3 ≤ 5 := by linarith [Real.pi_lt_d2]
    rw [← pow_mul]
    nlinarith
  refine (ENNReal.rpow_le_rpow hvol hpi).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpi]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have h5 : (5 : ℝ) ^ p⁻¹ ≤ 5 := by
    calc (5 : ℝ) ^ p⁻¹ ≤ (5 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ hp)
      _ = 5 := Real.rpow_one 5
  have hN6 : ((N : ℝ) ^ 6) ^ p⁻¹ = Real.exp (6 * Jc N / p) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
  rw [hN6]
  exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le

/-- Along a path continuous on `[0, T]`, `s ↦ ‖D_s‖_p` (as a real number) is interval integrable
on `[0, t]` for `0 ≤ t ≤ T` and `p ≥ 2`. -/
theorem intervalIntegrable_toReal_eLpNorm_cubeSignedD {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) {T : ℝ} {N : ℕ}
    {Y : ℝ → Existence.PS N} (hY : ContinuousOn Y (Icc 0 T)) {p : ℝ} (hp : 2 ≤ p) {t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s => (eLpNorm (cubeSignedD φ a N (Y s).1 (spatialDensity f s))
      (ENNReal.ofReal p) volume).toReal) volume 0 t := by
  have hT : 0 ≤ T := ht.trans htT
  obtain ⟨M, hM⟩ := exists_uniform_bound_eLpNorm_cubeSignedD hf hfs hφ ha T
    (X := fun s => (Y s).1) (continuous_fst.comp_continuousOn hY) hp
  set Yc : ℝ → Existence.PS N := fun s => Y (projIcc 0 T hT s) with hYcdef
  have hYc : Continuous Yc :=
    hY.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc 0 T hT s).2
  have hYeq : ∀ s ∈ Icc 0 T, Yc s = Y s := fun s hs => by
    simp only [hYcdef, projIcc_of_mem hT hs]
  have hm := aemeasurable_eLpNorm_cubeSignedD hf hfs hφ ha (X := fun s => (Yc s).1)
    (continuous_fst.comp hYc).measurable (by linarith : (0 : ℝ) < p)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hmeas : AEStronglyMeasurable (fun s => (eLpNorm (cubeSignedD φ a N (Y s).1
      (spatialDensity f s)) (ENNReal.ofReal p) volume).toReal) (volume.restrict (Ioc 0 t)) := by
    refine ((hm.mono_measure (Measure.restrict_mono (fun s hs => mem_Ici.2 hs.1.le)
      le_rfl)).ennreal_toReal.aestronglyMeasurable).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    simp only [hYeq s ⟨hs.1.le, hs.2.trans htT⟩]
  refine Integrable.mono' (integrable_const (max M 0)) hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right M 0)
    ((hM s ⟨hs.1.le, hs.2.trans htT⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))

/-- The position equation `X_i(t) = X_i(0) + ∫₀ᵗ V_i` at two times `t₀ ≤ t` in `[0, T]`, with
velocities continuous and bounded by `B` on `[0, T]`, gives `|X_i(t) - X_i(t₀)| ≤ B (t - t₀)`. -/
theorem norm_pos_sub_le_of_integral_eq {N : ℕ} {Yp : ℝ → Existence.PS N} {T B t₀ t : ℝ}
    (hc : ContinuousOn Yp (Icc 0 T)) (ht₀ : 0 ≤ t₀) (h : t₀ ≤ t) (htT : t ≤ T) (i : Fin N)
    (hB : ∀ s ∈ Icc 0 T, ‖(Yp s).2 i‖ ≤ B) {x₀ : Space}
    (e₁ : (Yp t).1 i = x₀ + ∫ s in Icc 0 t, (Yp s).2 i)
    (e₀ : (Yp t₀).1 i = x₀ + ∫ s in Icc 0 t₀, (Yp s).2 i) :
    ‖(Yp t).1 i - (Yp t₀).1 i‖ ≤ B * (t - t₀) := by
  have ht : 0 ≤ t := ht₀.trans h
  have hV : ContinuousOn (fun s => (Yp s).2 i) (Icc 0 T) :=
    (continuous_apply i).comp_continuousOn (continuous_snd.comp_continuousOn hc)
  have hI : ∀ u, 0 ≤ u → u ≤ T → IntervalIntegrable (fun s => (Yp s).2 i) volume 0 u :=
    fun u hu huT => (hV.mono (by rw [uIcc_of_le hu]; exact Icc_subset_Icc le_rfl huT)).intervalIntegrable
  have hIcc : ∀ u, 0 ≤ u → ∫ s in Icc 0 u, (Yp s).2 i = ∫ s in (0 : ℝ)..u, (Yp s).2 i :=
    fun u hu => by rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu]
  rw [e₁, e₀, hIcc t ht, hIcc t₀ ht₀, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hI t ht htT) (hI t₀ ht₀ (h.trans htT))]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
    (f := fun s => (Yp s).2 i) (C := B) fun s hs => by
      rw [uIoc_of_le h] at hs
      exact hB s ⟨ht₀.trans hs.1.le, hs.2.trans htT⟩
  rwa [abs_of_nonneg (by linarith)] at hb

/-- The exceptional-time term (the corresponding source passage): `C_T p t a⁻³ b N⁻³⁰ ≤ C_T T · p a²` when `0 < a ≤ 1`,
`a⁻³ ≤ N`, `0 < b ≤ 1` and `0 ≤ t ≤ T`. -/
theorem exc_term_le {CT p t T a b : ℝ} {N : ℕ} (hN : 1 ≤ N) (hCT : 0 ≤ CT) (hp : 0 ≤ p)
    (ht : 0 ≤ t) (htT : t ≤ T) (ha : 0 < a) (ha1 : a ≤ 1) (haN : (a ^ 3)⁻¹ ≤ N) (hb : 0 < b)
    (hb1 : b ≤ 1) :
    CT * p * t * (a ^ 3)⁻¹ * b * ((N : ℝ) ^ 30)⁻¹ ≤ CT * T * (p * a ^ 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have ha3 : 0 < a ^ 3 := by positivity
  -- `(a³)⁻¹ b N⁻³⁰ ≤ a²`
  have hkey : (a ^ 3)⁻¹ * b * ((N : ℝ) ^ 30)⁻¹ ≤ a ^ 2 := by
    have h1 : 1 ≤ (N : ℝ) * a ^ 3 := by
      have := mul_le_mul_of_nonneg_right haN ha3.le
      rwa [inv_mul_cancel₀ ha3.ne'] at this
    have h30 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 30 := pow_le_pow_right₀ hN1 (by norm_num)
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hstep : (a ^ 3)⁻¹ * b * ((N : ℝ) ^ 30)⁻¹ ≤ (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by
      have hi : ((N : ℝ) ^ 30)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := inv_anti₀ hN2 h30
      have hb' : (a ^ 3)⁻¹ * b ≤ N := by
        calc (a ^ 3)⁻¹ * b ≤ (a ^ 3)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hb1 (inv_nonneg.2 ha3.le)
          _ ≤ N := by rw [mul_one]; exact haN
      exact mul_le_mul hb' hi (by positivity) hN0.le
    have hNN : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ := by
      field_simp
    rw [hNN] at hstep
    refine hstep.trans ?_
    rw [inv_le_iff_one_le_mul₀ hN0]
    have : a ^ 3 ≤ a ^ 2 := pow_le_pow_of_le_one ha.le ha1 (by norm_num)
    nlinarith
  calc CT * p * t * (a ^ 3)⁻¹ * b * ((N : ℝ) ^ 30)⁻¹
      = CT * p * t * ((a ^ 3)⁻¹ * b * ((N : ℝ) ^ 30)⁻¹) := by ring
    _ ≤ CT * p * T * a ^ 2 := by
        have h1 : CT * p * t ≤ CT * p * T :=
          mul_le_mul_of_nonneg_left htT (mul_nonneg hCT hp)
        exact mul_le_mul h1 hkey (by positivity) (mul_nonneg (mul_nonneg hCT hp) (ht.trans htT))
    _ = CT * T * (p * a ^ 2) := by ring

/-- The mesh error (the corresponding source passage): with `a⁻³ ≤ N`, `0 ≤ t - t₀ ≤ N⁻²⁰` and velocities `≤ B √N`,
`C_L a⁻³ (B √N (t - t₀) + (t - t₀)) ≤ C_L (B + 1) N⁻¹⁰`. -/
theorem mesh_term_le {CL B a t₀ t : ℝ} {N : ℕ} (hN : 1 ≤ N) (hCL : 0 ≤ CL) (hB : 0 ≤ B)
    (ha : 0 < a) (haN : (a ^ 3)⁻¹ ≤ N) (h : t₀ ≤ t) (hmesh : t - t₀ ≤ ((N : ℝ) ^ 20)⁻¹) :
    CL * (a ^ 3)⁻¹ * (B * Real.sqrt N * (t - t₀) + (t - t₀)) ≤
      CL * (B + 1) * ((N : ℝ) ^ 10)⁻¹ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hd : 0 ≤ t - t₀ := by linarith
  have hsq : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : B * Real.sqrt N * (t - t₀) + (t - t₀) ≤ (B + 1) * N * ((N : ℝ) ^ 20)⁻¹ := by
    have hB' : B * Real.sqrt N + 1 ≤ (B + 1) * N := by nlinarith
    calc B * Real.sqrt N * (t - t₀) + (t - t₀) = (B * Real.sqrt N + 1) * (t - t₀) := by ring
      _ ≤ (B + 1) * N * ((N : ℝ) ^ 20)⁻¹ :=
          mul_le_mul hB' hmesh hd (by positivity)
  have h2 : (N : ℝ) * ((B + 1) * N * ((N : ℝ) ^ 20)⁻¹) ≤ (B + 1) * ((N : ℝ) ^ 10)⁻¹ := by
    have e : (N : ℝ) * ((B + 1) * N * ((N : ℝ) ^ 20)⁻¹) = (B + 1) * ((N : ℝ) ^ 18)⁻¹ := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hN1 (by norm_num))) (by linarith)
  have ha3 : 0 ≤ (a ^ 3)⁻¹ := by positivity
  calc CL * (a ^ 3)⁻¹ * (B * Real.sqrt N * (t - t₀) + (t - t₀))
      ≤ CL * N * ((B + 1) * N * ((N : ℝ) ^ 20)⁻¹) := by
        rw [mul_assoc, mul_assoc CL]
        refine mul_le_mul_of_nonneg_left (mul_le_mul haN h1 (by positivity) hN0.le) hCL
    _ ≤ CL * ((B + 1) * ((N : ℝ) ^ 10)⁻¹) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hCL
    _ = CL * (B + 1) * ((N : ℝ) ^ 10)⁻¹ := by ring

end TerminalFieldCoulomb.Cube
