import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxFlowVolume

/-!
# Moments of the Brownian noise and of its time integral (`hier_smooth_regularity`)

Source (the corresponding source passage): the transported density is supported in the boxes
`|v_i − √(2ν) W_i(s)| ≤ C`, `|x_i − √(2ν) ∫_0^s W_i| ≤ C`; "these boxes have deterministic volumes
and their translations have moments of every order."

Here (general HRS layer): for a Brownian filtration `W` (every path continuous), the noise
majorant `noiseMajorant W t ω = ∑ₖ (|W_t^k(ω)| + ∫_0^t |W_s^k(ω)| ds)` lies in every `L^p`,
`p < ∞` (`memLp_noiseMajorant`), so `(c + noiseMajorant)^m` is integrable for all `c ≥ 0`,
`m ∈ ℕ` (`integrable_pow_noiseMajorant`).  The proof uses Jensen on `[0, t]`, Tonelli, and the
monotonicity in the variance of the absolute Gaussian moments (`integral_abs_pow_gaussianReal_le`,
by scaling).  For the particle noise, `‖noise_v(t)‖` and `‖∫_0^t noise_v‖` are bounded by
`√(2ν)` times the corresponding parts of the majorant (`norm_noiseVel_le`,
`norm_integral_noiseVel_le`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Existence

/-- Absolute Gaussian moments are monotone in the variance. -/
theorem integral_abs_pow_gaussianReal_le {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    ∫ x, |x| ^ m ∂gaussianReal 0 s ≤ ∫ x, |x| ^ m ∂gaussianReal 0 t := by
  rcases eq_or_ne t 0 with ht | ht
  · have : s = 0 := le_antisymm (ht ▸ hst) (zero_le)
    subst this; subst ht; exact le_rfl
  set c : ℝ := Real.sqrt (s / t)
  have hc2 : c ^ 2 = s / t := Real.sq_sqrt (by positivity)
  have htpos : (0 : ℝ) < t := by positivity
  have hmap : gaussianReal 0 s = (gaussianReal 0 t).map (fun x => c * x) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, hc2]
    field_simp
  have hc1 : |c| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact div_le_one_of_le₀ (by exact_mod_cast hst) htpos.le
  have hint : Integrable (fun x : ℝ => |x| ^ m) (gaussianReal 0 t) := by
    rcases eq_or_ne m 0 with hm | hm
    · subst hm; simp
    · simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal' (μ := 0) (v := t) (m : ℝ≥0∞)
        (by simp)).integrable_norm_pow hm
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  refine integral_mono (hint.const_mul (|c| ^ m) |>.congr (Eventually.of_forall fun x => by
    simp [abs_mul, mul_pow])) hint fun x => ?_
  simp only [abs_mul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hc1)

/-- Jensen on `[0, t]`: `(∫_0^t f)^m ≤ t^{m-1} ∫_0^t f^m` for continuous `f ≥ 0`. -/
theorem pow_setIntegral_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hf0 : ∀ s ∈ Icc 0 t, 0 ≤ f s) (m : ℕ) :
    (∫ s in Icc 0 t, f s) ^ m ≤ t ^ m / t * ∫ s in Icc 0 t, f s ^ m := by
  have hμ : volume (Icc 0 t) = ENNReal.ofReal t := by simp [Real.volume_Icc]
  have hfi : IntegrableOn f (Icc 0 t) := hf.integrableOn_compact isCompact_Icc
  have hgi : IntegrableOn (fun s => f s ^ m) (Icc 0 t) :=
    (hf.pow m).integrableOn_compact isCompact_Icc
  have hJ := ConvexOn.map_set_average_le (convexOn_pow m) (continuous_pow m).continuousOn
    isClosed_Ici (μ := volume) (t := Icc 0 t) (f := f) (by simp [hμ, ht]) (by simp [hμ])
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hf0)) hfi hgi
  simp only [setAverage_eq, smul_eq_mul, measureReal_def, hμ,
    ENNReal.toReal_ofReal ht.le] at hJ
  rw [mul_pow, inv_pow] at hJ
  have htm : 0 < t ^ m := pow_pos ht m
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  calc (∫ s in Icc 0 t, f s) ^ m * t = t ^ m * ((t ^ m)⁻¹ * (∫ s in Icc 0 t, f s) ^ m) * t := by
        field_simp
    _ ≤ t ^ m * (t⁻¹ * ∫ s in Icc 0 t, f s ^ m) * t := by gcongr
    _ = t ^ m * ∫ s in Icc 0 t, f s ^ m := by field_simp

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] {P : Measure Ω}
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

theorem measurable_coord_uncurry (hW : HRS.IsBrownianFiltration P ℱ W) (k : ι) :
    Measurable (uncurry fun (s : ℝ) ω => W s.toNNReal ω k) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => ((continuous_apply k).comp (hW.cont ω)).comp continuous_real_toNNReal)
    (fun _ => hW.measurable_coord _ k)

theorem integrable_pow_setIntegral_abs_coord [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) (t : ℝ) (k : ι) (m : ℕ) :
    Integrable (fun ω => (∫ s in Icc 0 t, |W s.toNNReal ω k|) ^ m) P := by
  rcases le_or_gt t 0 with ht | ht
  · have : ∀ ω, (∫ s in Icc 0 t, |W s.toNNReal ω k|) = 0 := fun _ => by
      rw [Measure.restrict_eq_zero.2 (by simp [Real.volume_Icc, ht])]; simp
    simp only [this]; exact integrable_const _
  have hcont : ∀ ω, Continuous fun s : ℝ => |W s.toNNReal ω k| := fun ω =>
    (((continuous_apply k).comp (hW.cont ω)).comp continuous_real_toNNReal).abs
  set F : ℝ × Ω → ℝ := fun p => |W p.1.toNNReal p.2 k| ^ m with hF
  have hFm : StronglyMeasurable F :=
    ((measurable_coord_uncurry hW k).abs.pow_const m).stronglyMeasurable
  -- uniform Gaussian moment bound on `[0, t]`
  set C := ∫ x, |x| ^ m ∂gaussianReal 0 t.toNNReal
  have hmom : ∀ s ∈ Icc 0 t, ∫ ω, |W s.toNNReal ω k| ^ m ∂P ≤ C := by
    intro s hs
    have h := (HRS.IsBrownianFiltration.hasLaw_coord hW s.toNNReal k).integral_comp
      (f := fun x : ℝ => |x| ^ m) (by fun_prop)
    simp only [comp_def] at h
    rw [h]
    exact integral_abs_pow_gaussianReal_le (Real.toNNReal_le_toNNReal hs.2) m
  have hint_s : ∀ s : ℝ, Integrable (fun ω => |W s.toNNReal ω k| ^ m) P := by
    intro s
    rcases eq_or_ne m 0 with hm | hm
    · subst hm; simp
    · simpa [Real.norm_eq_abs] using
        (HRS.IsBrownianFiltration.memLp_coord hW s.toNNReal k (p := (m : ℝ≥0∞))
          (by simp)).integrable_norm_pow hm
  have hFint : Integrable F ((volume.restrict (Icc 0 t)).prod P) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => hint_s s, ?_⟩
    have hmeas : StronglyMeasurable fun s => ∫ ω, ‖F (s, ω)‖ ∂P :=
      (hFm.norm).integral_prod_right'
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => ?_)
    have h0 : 0 ≤ ∫ ω, ‖F (s, ω)‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg h0]
    simpa [hF, Real.norm_eq_abs, abs_pow] using hmom s hs
  have hJ : Integrable (fun ω => ∫ s in Icc 0 t, F (s, ω)) P := hFint.integral_prod_right
  refine Integrable.mono' (hJ.const_mul (t ^ m / t)) ?_ (Eventually.of_forall fun ω => ?_)
  · have hI : StronglyMeasurable fun ω => ∫ s in Icc 0 t, |W s.toNNReal ω k| :=
      ((measurable_coord_uncurry hW k).abs.stronglyMeasurable).integral_prod_left
        (f := fun (s : ℝ) ω => |W s.toNNReal ω k|)
    exact (hI.measurable.pow_const m).aestronglyMeasurable
  · have h0 : 0 ≤ ∫ s in Icc 0 t, |W s.toNNReal ω k| := integral_nonneg fun _ => abs_nonneg _
    rw [Real.norm_of_nonneg (pow_nonneg h0 m)]
    exact pow_setIntegral_le ht (hcont ω).continuousOn (fun _ _ => abs_nonneg _) m

theorem memLp_setIntegral_abs_coord [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) (t : ℝ) (k : ι) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => ∫ s in Icc 0 t, |W s.toNNReal ω k|) p P := by
  have hI : StronglyMeasurable fun ω => ∫ s in Icc 0 t, |W s.toNNReal ω k| :=
    ((measurable_coord_uncurry hW k).abs.stronglyMeasurable).integral_prod_left
      (f := fun (s : ℝ) ω => |W s.toNNReal ω k|)
  set m : ℕ := ⌈p.toReal⌉₊ + 1
  have hm : (m : ℝ≥0∞) ≠ 0 := by simp [m]
  have hmem : MemLp (fun ω => ∫ s in Icc 0 t, |W s.toNNReal ω k|) m P := by
    rw [← integrable_norm_rpow_iff hI.aestronglyMeasurable hm (by simp)]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    refine (integrable_pow_setIntegral_abs_coord hW t k m).congr (Eventually.of_forall fun ω => ?_)
    have h0 : 0 ≤ ∫ s in Icc 0 t, |W s.toNNReal ω k| := integral_nonneg fun _ => abs_nonneg _
    simp [Real.norm_of_nonneg h0]
  refine hmem.mono_exponent ?_
  calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp).symm
    _ ≤ ENNReal.ofReal (m : ℝ) := ENNReal.ofReal_le_ofReal (by
        simp only [m, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil p.toReal])
    _ = m := by simp

/-- The noise majorant `∑ₖ (|W_t^k| + ∫_0^t |W_s^k| ds)` controlling the support boxes. -/
noncomputable def noiseMajorant (W : ℝ≥0 → Ω → ι → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ k, (|W t.toNNReal ω k| + ∫ s in Icc 0 t, |W s.toNNReal ω k|)

theorem noiseMajorant_nonneg (W : ℝ≥0 → Ω → ι → ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ noiseMajorant W t ω :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

theorem memLp_noiseMajorant [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    (t : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (noiseMajorant W t) p P := by
  unfold noiseMajorant
  refine memLp_finsetSum (f := fun k ω => |W t.toNNReal ω k| + ∫ s in Icc 0 t, |W s.toNNReal ω k|)
    _ fun k _ => ?_
  exact ((HRS.IsBrownianFiltration.memLp_coord hW t.toNNReal k hp).abs).add
    (memLp_setIntegral_abs_coord hW t k hp)

/-- **Moments of every order of the noise majorant.** -/
theorem integrable_pow_noiseMajorant [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    Integrable (fun ω => (c + noiseMajorant W t ω) ^ m) P := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm; simp
  have h := ((memLp_const c).add (memLp_noiseMajorant hW t (p := (m : ℝ≥0∞))
    (by simp))).integrable_norm_pow hm
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp [Real.norm_of_nonneg (add_nonneg hc (noiseMajorant_nonneg W t ω))]

end General

section Particle

variable {N : ℕ}

theorem norm_noiseVec_snd_le (ν : ℝ) (ik : Fin N × Fin 3) :
    ‖(noiseVec N ν ik).2‖ ≤ Real.sqrt (2 * ν) := by
  simp only [noiseVec]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  by_cases h : i = ik.1
  · subst h; simp [norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [h, Real.sqrt_nonneg]

theorem norm_noiseVel_le (ν : ℝ) (w : ℝ≥0 → Fin N × Fin 3 → ℝ) (t : ℝ) :
    ‖noiseVel ν w t‖ ≤ Real.sqrt (2 * ν) * ∑ k, |w t.toNNReal k| := by
  have : noiseVel ν w t = ∑ k, w t.toNNReal k • (noiseVec N ν k).2 := by
    simp [noiseVel, HRS.addNoise, Prod.snd_sum]
  rw [this, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_noiseVec_snd_le ν k) (abs_nonneg _)

theorem norm_integral_noiseVel_le (ν : ℝ) {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w)
    (t : ℝ) : ‖∫ s in Icc 0 t, noiseVel ν w s‖ ≤
      Real.sqrt (2 * ν) * ∑ k, ∫ s in Icc 0 t, |w s.toNNReal k| := by
  have hc : ∀ k, Continuous fun s : ℝ => |w s.toNNReal k| := fun k =>
    (((continuous_apply k).comp hw).comp continuous_real_toNNReal).abs
  have hi : ∀ k, IntegrableOn (fun s : ℝ => |w s.toNNReal k|) (Icc 0 t) := fun k =>
    (hc k).integrableOn_Icc
  rw [← integral_finsetSum _ fun k _ => hi k, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ (Eventually.of_forall fun s => ?_))
  · exact ((continuous_const.mul (continuous_finsetSum _ fun k _ => hc k))).integrableOn_Icc
  · simpa using norm_noiseVel_le ν w s

end Particle

end TerminalFieldCoulomb.Hierarchy
