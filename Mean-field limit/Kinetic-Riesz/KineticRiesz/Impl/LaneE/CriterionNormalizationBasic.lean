module

public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.IsCFSolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# prop:criterion #normalization (l.1075-1081), basic part (Lane F for Lane E)

Definitions `velScale` (`D_a`), `scaleDens` (density of `(D_a)_# f`), `normB` (`b_N`), verbatim
from the interface `Workers/F/shared/criterion_hellinger_normalization.lean.txt`, and:
* N1 `map_velScale_densMeas`: `(D_a)_# (f dz) = (a^{-d} f(x, v/a)) dz`;
* N5 `isCFSolution_normB_iff`: the `1/N` solution is `D_b z̃(b t)` with `z̃` solving eq:newton.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

/-- `D_a(x, v) = (x, a v)` (l.1079). -/
@[expose] noncomputable def velScale (a : ℝ) (z : Phase d) : Phase d := (z.1, a • z.2)

/-- Density of `(D_a)_# f`: `a^{-d} f(x, v/a)` (l.1083). -/
@[expose] noncomputable def scaleDens (a : ℝ) (f : Phase d → ℝ) (z : Phase d) : ℝ :=
  (a ^ d)⁻¹ * f (z.1, a⁻¹ • z.2)

/-- `b_N = √((N-1)/N)` (l.1079). -/
@[expose] noncomputable def normB (N : ℕ) : ℝ := Real.sqrt (((N : ℝ) - 1) / N)

theorem velScale_velScale {a b : ℝ} (z : Phase d) :
    velScale a (velScale b z) = velScale (a * b) z := by
  simp [velScale, smul_smul]

theorem velScale_one (z : Phase d) : velScale 1 z = z := by simp [velScale]

theorem velScale_inv_velScale {a : ℝ} (ha : a ≠ 0) (z : Phase d) :
    velScale a⁻¹ (velScale a z) = z := by
  rw [velScale_velScale, inv_mul_cancel₀ ha, velScale_one]

theorem velScale_velScale_inv {a : ℝ} (ha : a ≠ 0) (z : Phase d) :
    velScale a (velScale a⁻¹ z) = z := by
  rw [velScale_velScale, mul_inv_cancel₀ ha, velScale_one]

theorem continuous_velScale (a : ℝ) : Continuous (velScale (d := d) a) :=
  continuous_fst.prodMk (continuous_snd.const_smul a)

theorem measurable_velScale (a : ℝ) : Measurable (velScale (d := d) a) :=
  (continuous_velScale a).measurable

/-- `D_a` as a measurable equivalence. -/
@[expose] noncomputable def velScaleEquiv {a : ℝ} (ha : a ≠ 0) : Phase d ≃ᵐ Phase d :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (Homeomorph.smulOfNeZero a ha).toMeasurableEquiv

theorem velScaleEquiv_apply {a : ℝ} (ha : a ≠ 0) (z : Phase d) :
    velScaleEquiv ha z = velScale a z := rfl

theorem velScaleEquiv_symm_apply {a : ℝ} (ha : a ≠ 0) (z : Phase d) :
    (velScaleEquiv ha).symm z = velScale a⁻¹ z := rfl

theorem map_velScale_volume {a : ℝ} (ha : a ≠ 0) :
    (volume : Measure (Phase d)).map (velScale a) = ENNReal.ofReal |(a ^ d)⁻¹| • volume := by
  have hfin : Module.finrank ℝ (Pos d) = d := by simp
  have hmap := Measure.map_addHaar_smul (volume : Measure (Pos d)) ha
  rw [hfin] at hmap
  have e : velScale (d := d) a = Prod.map id (a • ·) := rfl
  rw [e, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ measurable_id
    (measurable_const_smul a), Measure.map_id, hmap, Measure.prod_smul_right]

/-- N1: `(D_a)_# (f dz) = (a^{-d} f(x, v/a)) dz`. -/
theorem map_velScale_densMeas {f : Phase d → ℝ} {a : ℝ} (ha : 0 < a) :
    (densMeas f).map (velScale a) = densMeas (scaleDens a f) := by
  set e := velScaleEquiv (d := d) ha.ne'
  have hc0 : 0 ≤ (a ^ d)⁻¹ := by positivity
  ext s hs
  rw [Measure.map_apply (measurable_velScale a) hs, densMeas, densMeas,
    withDensity_apply' _ _, withDensity_apply _ hs]
  have hpre : velScale a ⁻¹' s = e ⁻¹' s := rfl
  have h1 : ∫⁻ z in e ⁻¹' s, ENNReal.ofReal (f z) =
      ∫⁻ y in s, ENNReal.ofReal (f (e.symm y)) ∂((volume : Measure (Phase d)).map e) := by
    rw [e.restrict_map, lintegral_map_equiv]
    simp only [MeasurableEquiv.symm_apply_apply]
  have hve : (volume : Measure (Phase d)).map e = ENNReal.ofReal |(a ^ d)⁻¹| • volume :=
    map_velScale_volume ha.ne'
  rw [hpre, h1, hve, Measure.restrict_smul, lintegral_smul_measure, abs_of_nonneg hc0]
  unfold scaleDens
  simp_rw [ENNReal.ofReal_mul hc0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]
  rfl

/-! ### N5: time change -/

theorem normB_sq {N : ℕ} (hN : 1 ≤ N) : normB N ^ 2 = ((N : ℝ) - 1) / N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [normB, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

theorem normB_pos {N : ℕ} (hN : 2 ≤ N) : 0 < normB N := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))

theorem normB_le_one (N : ℕ) : normB N ≤ 1 := by
  rw [normB, Real.sqrt_le_one]
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have : (0 : ℝ) < N := by exact_mod_cast h
    rw [div_le_one this]; linarith

theorem inv_div_normB_sq {N : ℕ} (hN : 2 ≤ N) : (N : ℝ)⁻¹ / normB N ^ 2 = ((N : ℝ) - 1)⁻¹ := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [normB_sq (by omega)]
  have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (N : ℝ) ≠ 0 := by linarith
  field_simp

/-- The continuous linear map `Z ↦ (D_c Z_i)_i` on configurations. -/
@[expose] noncomputable def cfgScaleL (N : ℕ) (c : ℝ) : Config d N →L[ℝ] Config d N :=
  ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.id ℝ (Pos d)).prodMap (c • ContinuousLinearMap.id ℝ (Pos d))).comp
      (ContinuousLinearMap.proj i)

theorem cfgScaleL_apply (N : ℕ) (c : ℝ) (Z : Config d N) :
    cfgScaleL N c Z = fun i => velScale c (Z i) := rfl

/-- Time change: if `z` solves the `κ` system on `[0,T]`, then `u ↦ D_{1/β} z(u/β)` solves the
`κ/β²` system on `[0, βT]`. -/
theorem isCFSolution_scale (K : Pos d → Pos d) {N : ℕ} {β κ : ℝ} (hβ : 0 < β) {T : ℝ}
    {Z₀ : Config d N} {z : ℝ → Config d N} (h : IsCFSolution (pairField κ K) T Z₀ z) :
    IsCFSolution (pairField (κ / β ^ 2) K) (β * T) (fun i => velScale β⁻¹ (Z₀ i))
      (fun u i => velScale β⁻¹ (z (u / β) i)) := by
  obtain ⟨h0, hnc, hder⟩ := h
  have hmaps : MapsTo (fun u : ℝ => u / β) (Icc 0 (β * T)) (Icc 0 T) := by
    intro u hu
    refine ⟨div_nonneg hu.1 hβ.le, ?_⟩
    rw [div_le_iff₀ hβ]; linarith [hu.2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [zero_div, h0]
  · intro u hu i j hij
    exact hnc (u / β) (hmaps hu) i j hij
  · intro u hu
    have hz := hder (u / β) (hmaps hu)
    have hh : HasDerivWithinAt (fun u : ℝ => u / β) (1 / β) (Icc 0 (β * T)) u :=
      ((hasDerivAt_id u).div_const β).hasDerivWithinAt
    have hc := hz.scomp u hh hmaps
    have hL := (cfgScaleL (d := d) N β⁻¹).hasFDerivAt.comp_hasDerivWithinAt u hc
    refine hL.congr_deriv ?_
    rw [cfgScaleL_apply]
    funext i
    simp only [pairField, velScale, Pi.smul_apply, Prod.smul_mk, smul_smul]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      congr 1
      field_simp

/-- N5 (l.1079-1081): `z` solves the `1/N` system on `[0,T]` from `Z₀` iff
`t ↦ D_{1/b} z(t/b)` solves eq:newton (`1/(N-1)`) on `[0,bT]` from `D_{1/b} Z₀`, `b = b_N`, `N ≥ 2`. -/
theorem isCFSolution_normB_iff (K : Pos d → Pos d) {N : ℕ} (hN : 2 ≤ N) (T : ℝ)
    (Z₀ : Config d N) (z : ℝ → Config d N) :
    IsCFSolution (pairField ((N : ℝ)⁻¹) K) T Z₀ z ↔
      IsCFSolution (pairField (((N : ℝ) - 1)⁻¹) K) (normB N * T) (fun i => velScale (normB N)⁻¹ (Z₀ i))
        (fun u i => velScale (normB N)⁻¹ (z (u / normB N) i)) := by
  have hb := normB_pos hN
  constructor
  · intro h
    have := isCFSolution_scale K hb h
    rwa [inv_div_normB_sq hN] at this
  · intro h
    have h2 := isCFSolution_scale K (inv_pos.2 hb) h
    have e1 : ((N : ℝ) - 1)⁻¹ / (normB N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by
      rw [inv_pow, div_inv_eq_mul, ← inv_div_normB_sq hN, div_mul_cancel₀ _ (by positivity)]
    have e2 : (normB N)⁻¹ * (normB N * T) = T := by field_simp
    have e3 : (fun i => velScale (normB N)⁻¹⁻¹ (velScale (normB N)⁻¹ (Z₀ i))) = Z₀ := by
      funext i; rw [inv_inv, velScale_velScale_inv hb.ne']
    have e4 : (fun u i => velScale (normB N)⁻¹⁻¹
        ((fun u i => velScale (normB N)⁻¹ (z (u / normB N) i)) (u / (normB N)⁻¹) i)) = z := by
      funext u i
      simp only
      rw [inv_inv, velScale_velScale_inv hb.ne', div_inv_eq_mul, mul_div_cancel_right₀ _ hb.ne']
    rwa [e1, e2, e3, e4] at h2

end KineticRiesz.Impl.LaneE.Criterion
