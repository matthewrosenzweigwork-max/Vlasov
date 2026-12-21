module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICCellSupport

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set KineticRiesz
open KineticRiesz.Impl.LaneI X7gIC5
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Taking the exact kinetic critical exponent root converts the one-cell determinant estimate
into the powers which sum by Hölder. -/
theorem root_cell_bound (hd : 1 ≤ d) {A : ℝ≥0∞} {C B J lam : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hlam : 0 < lam)
    (h : A ≤ ENNReal.ofReal (C * B ^ (2 / (d : ℝ)) * J ^ (1 + 1 / (d : ℝ))) /
      ENNReal.ofReal (lam ^ (1 / (d : ℝ)))) :
    A ^ ((d : ℝ) / ((d : ℝ) + 3)) ≤
      ENNReal.ofReal (C ^ ((d : ℝ) / ((d : ℝ) + 3))) *
      ENNReal.ofReal (lam ^ (-1 / ((d : ℝ) + 3))) *
      (ENNReal.ofReal B ^ (2 / ((d : ℝ) + 3)) *
        ENNReal.ofReal J ^ (((d : ℝ) + 1) / ((d : ℝ) + 3))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set r := (d : ℝ) / ((d : ℝ) + 3)
  have hr : 0 ≤ r := by positivity
  have hrB : (2 / (d : ℝ)) * r = 2 / ((d : ℝ) + 3) := by
    unfold r
    field_simp
  have hrJ : (1 + 1 / (d : ℝ)) * r = ((d : ℝ) + 1) / ((d : ℝ) + 3) := by
    unfold r
    field_simp
  have hrlam : (1 / (d : ℝ)) * r = 1 / ((d : ℝ) + 3) := by
    unfold r
    field_simp
  refine (ENNReal.rpow_le_rpow h hr).trans_eq ?_
  rw [ENNReal.div_rpow_of_nonneg _ _ hr, ENNReal.ofReal_rpow_of_nonneg (by positivity) hr,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hr, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC (by positivity), ← Real.rpow_mul hB, ← Real.rpow_mul hJ,
    ← Real.rpow_mul hlam.le, hrB, hrJ, hrlam,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
    ← ENNReal.ofReal_rpow_of_nonneg hB (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hJ (by positivity),
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hlam _),
    ← Real.rpow_neg hlam.le, neg_div]
  ac_rfl

/-- The exact equality of the Galilean and laboratory-frame. moment integrals used in IC.5. -/
theorem galilean_moment_eq {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hn : ∀ z, 0 ≤ f₀ z) (hc : HasCompactSupport f₀)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (hYc : Continuous (Function.uncurry Yi))
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
    {A : Set (Phase d)} (hA : MeasurableSet A) (ν : Pos d) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ q in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)), labelDensityE A f₀ Yi q.1 q.2 ^ p =
      ∫⁻ q in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi ν q.1) q.2 ^ p) := by
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf0c : Continuous f₀ := by
    have h := (LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl,hb.le⟩) hf.smooth).continuous
    rwa [hf.initial] at h
  obtain ⟨Yc,R,B,hYcc,hYYc,hR0,hB0,hRC⟩ := X7gIC5Push.label_data hr hn hc hb hf hΦ hYi
  have hbd := X7gIC5M.label_bounds hn A ν hRC
  have hm := X7gIC5Int.measurable_hl hf0c hA ν hYc
  have hlm : Measurable (fun q : ℝ × Pos d =>
      spatialDensity (labelDensity A f₀ Yi ν q.1) q.2) := X7gIC5Int.measurable_density hm
  let I := Ioo (0 : ℝ) b
  have hμ : (volume : Measure (ℝ × Pos d)).restrict (I ×ˢ (univ : Set (Pos d))) =
      (volume.restrict I).prod volume := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  change (∫⁻ q in I ×ˢ (univ : Set (Pos d)), _) = ∫⁻ q in I ×ˢ (univ : Set (Pos d)), _
  have hm1 : Measurable (fun q : ℝ × Pos d => labelDensityE A f₀ Yi q.1 q.2 ^ p) :=
    (measurable_labelDensityE hA hf0c.measurable hYc.measurable).pow_const p
  rw [hμ,lintegral_prod (fun q : ℝ × Pos d => labelDensityE A f₀ Yi q.1 q.2 ^ p) hm1.aemeasurable,
    lintegral_prod
      (fun q : ℝ × Pos d => ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi ν q.1) q.2 ^ p))
      ((hlm.pow_const p).ennreal_ofReal.aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' : t ∈ Icc (0 : ℝ) b := Ioo_subset_Icc_self ht
  have hgal (x : Pos d) :
      ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi ν t) x ^ p) =
        labelDensityE A f₀ Yi t (x + t • ν) ^ p := by
    have hV : Integrable (fun v => labelDensity A f₀ Yi ν t (x, v)) := by
      refine X7gIC5Meas.integrable_of_bdd (R := R + b * ‖ν‖ + ‖ν‖) (C := B)
        (hm.comp (by fun_prop : Measurable fun v : Pos d => (t,(x,v)))) ?_ ?_
      · exact fun v hv => (norm_snd_le (x,v)).trans ((hbd t ht').1 (x,v) hv)
      · exact fun v => (hbd t ht').2 (x,v)
    have hnn : 0 ≤ spatialDensity (labelDensity A f₀ Yi ν t) x :=
      integral_nonneg fun _ => indicator_nonneg (fun z _ => hn z) _
    rw [← ENNReal.ofReal_rpow_of_nonneg hnn hp, galilean_density_eq hn hV]
  rw [lintegral_congr hgal]
  exact (lintegral_add_right_eq_self (μ := (volume : Measure (Pos d)))
    (fun x : Pos d => labelDensityE A f₀ Yi t x ^ p) (t • ν)).symm

end KineticRiesz.Impl.LaneF.ContinuumUltra
