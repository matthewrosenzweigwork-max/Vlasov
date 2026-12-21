module

public import KineticRiesz.LaneG.FCircInvariance
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Polar link: `fcircDens` is the Lebesgue density of `law(C, P + U₋)` (l.5823-5843, l.6141-6148)

* `capLawPlus π g` is the law of `p n₋`. Here `p` has density `π` on `(0,∞)`, and it is independent of `n₋`, which
  has density `g` with respect to the surface measure `volume.toSphere` on the unit sphere.
* `capLawU π g` is the law of `U₋ = ±p n₋`, with the two signs equally likely.
* `fcircLaw` is `law(C, U₋ + P)`, with `C`, `P` and `U₋` independent and radial densities for `C` and `P`.
  * Since `U₋ + P = P + U₋`, this is `law(C, P + U₋)` (eq:fixed). It is the product of the law of `C` with the
    convolution of the laws of `U₋` and `P`.
* Change of variables to polar coordinates, using Mathlib's `measurePreserving_homeomorphUnitSphereProd`:
  * `capLawPlus π g = volume.withDensity (ofReal ∘ polarDens π g)` (`capLawPlus_eq`);
  * `capLawU π g = volume.withDensity (ofReal ∘ pairVelDens π g)` (`capLawU_eq`);
  * `fcircLaw = volume.withDensity (ofReal ∘ fcircDens …)` (`fcircLaw_eq_fcircDens`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG

open MeasureTheory Measure Set Metric
open scoped ENNReal

/-- Law of `p n₋`: `p` has density `π` on `(0,∞)`, independent of the unit vector `n₋`, which has
density `g` with respect to the surface measure (l.5841-5843). -/
@[expose] def capLawPlus {d : ℕ} (π : ℝ → ℝ) (g : Pos d → ℝ) : Measure (Pos d) :=
  ((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).prod
    (((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity
      fun r => ENNReal.ofReal (π r))).map fun q => (q.2 : ℝ) • (q.1 : Pos d)

/-- Law of `U₋ = ±p n₋` with equal probabilities for the two signs (l.6141-6143). -/
@[expose] def capLawU {d : ℕ} (π : ℝ → ℝ) (g : Pos d → ℝ) : Measure (Pos d) :=
  (2⁻¹ : ℝ≥0∞) • (capLawPlus π g + (capLawPlus π g).map Neg.neg)

/-- `law(C, U₋ + P) = law(C, P + U₋)` (eq:fixed): independent `C`, `P`, `U₋`; radial densities
`r_C(‖x‖)`, `r_P(‖v‖)` (l.5823-5826). -/
@[expose] def fcircLaw {d : ℕ} (rC rP π : ℝ → ℝ) (g : Pos d → ℝ) : Measure (Phase d) :=
  ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (rC ‖x‖)).prod
    (capLawU π g ∗ (volume : Measure (Pos d)).withDensity fun v => ENNReal.ofReal (rP ‖v‖))

/-- Polar density of `p n₋`: `π(‖u‖) g(u/‖u‖) ‖u‖^{1-d}`. -/
@[expose] def polarDens {d : ℕ} (π : ℝ → ℝ) (g : Pos d → ℝ) (u : Pos d) : ℝ :=
  π ‖u‖ * g (‖u‖⁻¹ • u) * ‖u‖ ^ (1 - (d : ℝ))

theorem measurable_polarDens {d : ℕ} {π : ℝ → ℝ} {g : Pos d → ℝ} (hπ : Measurable π)
    (hg : Measurable g) : Measurable (polarDens π g) := by
  unfold polarDens
  have h1 : Measurable fun u : Pos d => ‖u‖ := measurable_norm
  exact ((hπ.comp h1).mul (hg.comp (h1.inv.smul measurable_id))).mul (h1.pow_const _)

theorem polarDens_nonneg {d : ℕ} {π : ℝ → ℝ} {g : Pos d → ℝ} (hπ : ∀ r, 0 ≤ π r)
    (hg : ∀ x, 0 ≤ g x) (u : Pos d) : 0 ≤ polarDens π g u :=
  mul_nonneg (mul_nonneg (hπ _) (hg _)) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Polar change of variables: the law of `p n₋` has Lebesgue density `polarDens π g`. -/
theorem capLawPlus_eq {d : ℕ} (hd : 1 ≤ d) {π : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x) :
    capLawPlus π g = volume.withDensity fun u => ENNReal.ofReal (polarDens π g u) := by
  set m : sphere (0 : Pos d) 1 × Ioi (0 : ℝ) → Pos d := fun q => (q.2 : ℝ) • (q.1 : Pos d)
  have hmc : Continuous m :=
    (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
  have hm := hmc.measurable
  set h : Pos d → ℝ≥0∞ := fun u => ENNReal.ofReal (polarDens π g u)
  have hh : Measurable h := ENNReal.measurable_ofReal.comp (measurable_polarDens hπm hgm)
  set σ := (volume : Measure (Pos d)).toSphere
  set lam := (volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)
  have hlam0 : lam = volumeIoiPow 0 := by
    simp only [volumeIoiPow, pow_zero, ENNReal.ofReal_one, lam]
    exact (withDensity_one).symm
  have : SFinite lam := by rw [hlam0]; infer_instance
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hG1 : Measurable fun n : sphere (0 : Pos d) 1 => ENNReal.ofReal (g n) :=
    ENNReal.measurable_ofReal.comp (hgm.comp measurable_subtype_coe)
  have hG2 : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (π r) :=
    ENNReal.measurable_ofReal.comp (hπm.comp measurable_subtype_coe)
  set n := Module.finrank ℝ (Pos d) - 1 with hn_def
  have hn : (n : ℝ) = (d : ℝ) - 1 := by
    rw [hn_def, finrank_euclideanSpace_fin, Nat.cast_sub hd, Nat.cast_one]
  have hk : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ n) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const n)
  have hV : volumeIoiPow n = lam.withDensity fun r => ENNReal.ofReal (r.1 ^ n) := rfl
  ext A hA
  have hmA : MeasurableSet (m ⁻¹' A) := hm hA
  rw [capLawPlus, map_apply hm hA, withDensity_apply _ hA, prod_withDensity hG1 hG2,
    withDensity_apply _ hmA, ← lintegral_indicator hmA, ← lintegral_indicator hA]
  have hfm : Measurable fun q => A.indicator h (m q) := (hh.indicator hA).comp hm
  have hpolar : ∫⁻ u, A.indicator h u = ∫⁻ q, A.indicator h (m q) ∂(σ.prod (volumeIoiPow n)) := by
    calc ∫⁻ u, A.indicator h u
        = ∫⁻ u in ({0}ᶜ : Set (Pos d)), A.indicator h u := by rw [restrict_compl_singleton]
      _ = ∫⁻ x : ({0}ᶜ : Set (Pos d)), A.indicator h x ∂((volume : Measure (Pos d)).comap Subtype.val) :=
          (lintegral_subtype_comap (measurableSet_singleton _).compl _).symm
      _ = ∫⁻ x, (fun q => A.indicator h (m q)) (homeomorphUnitSphereProd (Pos d) x)
            ∂((volume : Measure (Pos d)).comap Subtype.val) := by
          refine lintegral_congr fun x => ?_
          have hx' : ‖(x : Pos d)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
          simp only [m, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
            smul_smul, mul_inv_cancel₀ hx', one_smul]
      _ = _ := ((volume : Measure (Pos d)).measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun q => A.indicator h (m q))
  have hk2 : Measurable fun z : sphere (0 : Pos d) 1 × Ioi (0 : ℝ) => ENNReal.ofReal (z.2.1 ^ n) :=
    hk.comp measurable_snd
  rw [hpolar, hV, prod_withDensity_right hk,
    lintegral_withDensity_eq_lintegral_mul _ hk2 hfm]
  refine lintegral_congr fun q => ?_
  obtain ⟨⟨u, hu⟩, ⟨r, hr⟩⟩ := q
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  have hr0 : 0 < r := hr
  by_cases hq : m (⟨u, hu⟩, ⟨r, hr⟩) ∈ A
  · rw [indicator_of_mem (show (⟨⟨u, hu⟩, ⟨r, hr⟩⟩ : sphere (0 : Pos d) 1 × Ioi (0 : ℝ)) ∈ m ⁻¹' A
      from hq), Pi.mul_apply, indicator_of_mem hq]
    have hnorm : ‖r • u‖ = r := by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr0.le]
    have hdir : r⁻¹ • (r • u) = u := by
      rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    simp only [h, m, polarDens, hnorm, hdir]
    rw [← ENNReal.ofReal_mul (hg _), ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    congr 1
    have hpow : r ^ n * r ^ (1 - (d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0, hn]; simp
    linear_combination (-(g u * π r)) * hpow
  · rw [indicator_of_notMem (show (⟨⟨u, hu⟩, ⟨r, hr⟩⟩ : sphere (0 : Pos d) 1 × Ioi (0 : ℝ)) ∉ m ⁻¹' A
      from hq), Pi.mul_apply, indicator_of_notMem hq, mul_zero]

theorem measurable_pairVelDens {d : ℕ} {π : ℝ → ℝ} {g : Pos d → ℝ} (hπ : Measurable π)
    (hg : Measurable g) : Measurable (pairVelDens π g) := by
  unfold pairVelDens
  have h1 : Measurable fun u : Pos d => ‖u‖ := measurable_norm
  exact ((((hπ.comp h1).mul (hg.comp (h1.inv.smul measurable_id))).add
    ((hπ.comp h1).mul (hg.comp (h1.inv.smul measurable_neg)))).mul (h1.pow_const _)).div_const _

theorem pairVelDens_nonneg {d : ℕ} {π : ℝ → ℝ} {g : Pos d → ℝ} (hπ : ∀ r, 0 ≤ π r)
    (hg : ∀ x, 0 ≤ g x) (u : Pos d) : 0 ≤ pairVelDens π g u := by
  unfold pairVelDens
  have := hπ ‖u‖
  have := hg (‖u‖⁻¹ • u)
  have := hg (‖u‖⁻¹ • -u)
  have := Real.rpow_nonneg (norm_nonneg u) (1 - (d : ℝ))
  positivity

theorem map_neg_withDensity {d : ℕ} (f : Pos d → ℝ≥0∞) :
    ((volume : Measure (Pos d)).withDensity f).map Neg.neg =
      (volume : Measure (Pos d)).withDensity fun u => f (-u) := by
  ext A hA
  rw [map_apply measurable_neg hA, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA]
  have hmp : MeasurePreserving (Neg.neg : Pos d → Pos d) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg (Pos d)).measurableEmbedding
    (fun u => f (-u)) A
  simpa only [neg_neg] using this

/-- The law of `U₋ = ±p n₋` has Lebesgue density `pairVelDens π g`. -/
theorem capLawU_eq {d : ℕ} (hd : 1 ≤ d) {π : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hgm : Measurable g) (hπ : ∀ r, 0 ≤ π r) (hg : ∀ x, 0 ≤ g x) :
    capLawU π g = volume.withDensity fun u => ENNReal.ofReal (pairVelDens π g u) := by
  have hh : Measurable fun u => ENNReal.ofReal (polarDens π g u) :=
    ENNReal.measurable_ofReal.comp (measurable_polarDens hπm hgm)
  have hh' : Measurable fun u : Pos d => ENNReal.ofReal (polarDens π g (-u)) := hh.comp measurable_neg
  rw [capLawU, capLawPlus_eq hd hπm hgm hg, map_neg_withDensity, ← withDensity_add_left hh,
    ← withDensity_smul _ (hh.add hh')]
  congr 1
  funext u
  show (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (polarDens π g u) + ENNReal.ofReal (polarDens π g (-u))) =
    ENNReal.ofReal (pairVelDens π g u)
  rw [← ENNReal.ofReal_add (polarDens_nonneg hπ hg _) (polarDens_nonneg hπ hg _),
    show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  unfold polarDens pairVelDens
  rw [norm_neg]
  ring

/-- `law(C, P + U₋)` has Lebesgue density `r_C(‖x‖) ∫ h(u) r_P(‖v - u‖) du` (as a lower integral). -/
theorem fcircLaw_eq {d : ℕ} (hd : 1 ≤ d) {rC rP π : ℝ → ℝ} {g : Pos d → ℝ} (hrCm : Measurable rC)
    (hrPm : Measurable rP) (hπm : Measurable π) (hgm : Measurable g) (hπ : ∀ r, 0 ≤ π r)
    (hg : ∀ x, 0 ≤ g x) :
    fcircLaw rC rP π g = volume.withDensity fun z : Phase d => ENNReal.ofReal (rC ‖z.1‖) *
      ∫⁻ u, ENNReal.ofReal (pairVelDens π g u) * ENNReal.ofReal (rP ‖z.2 - u‖) := by
  have hU : Measurable fun u => ENNReal.ofReal (pairVelDens π g u) :=
    ENNReal.measurable_ofReal.comp (measurable_pairVelDens hπm hgm)
  have hP : Measurable fun v : Pos d => ENNReal.ofReal (rP ‖v‖) :=
    ENNReal.measurable_ofReal.comp (hrPm.comp measurable_norm)
  have hC : Measurable fun x : Pos d => ENNReal.ofReal (rC ‖x‖) :=
    ENNReal.measurable_ofReal.comp (hrCm.comp measurable_norm)
  rw [fcircLaw, capLawU_eq hd hπm hgm hπ hg, conv_withDensity_eq_lconvolution hU hP,
    prod_withDensity hC (measurable_lconvolution _ hU hP), ← Measure.volume_eq_prod]
  congr 1
  funext z
  rw [lconvolution_def]
  simp only [neg_add_eq_sub]

/-- Polar link: with integrable convolution integrands, `law(C, P + U₋)` has Lebesgue density
`fcircDens r_C r_P (pairVelDens π g)`. -/
theorem fcircLaw_eq_fcircDens {d : ℕ} (hd : 1 ≤ d) {rC rP π : ℝ → ℝ} {g : Pos d → ℝ}
    (hrCm : Measurable rC) (hrPm : Measurable rP) (hπm : Measurable π) (hgm : Measurable g)
    (hrC : ∀ r, 0 ≤ rC r) (hrP : ∀ r, 0 ≤ rP r) (hπ : ∀ r, 0 ≤ π r) (hg : ∀ x, 0 ≤ g x)
    (hint : ∀ v : Pos d, Integrable fun u => rP ‖v - u‖ * pairVelDens π g u) :
    fcircLaw rC rP π g =
      volume.withDensity fun z => ENNReal.ofReal (fcircDens rC rP (pairVelDens π g) z) := by
  rw [fcircLaw_eq hd hrCm hrPm hπm hgm hπ hg]
  congr 1
  funext z
  unfold fcircDens
  rw [ENNReal.ofReal_mul (hrC _), ofReal_integral_eq_lintegral_ofReal (hint z.2)
    (Filter.Eventually.of_forall fun u => mul_nonneg (hrP _) (pairVelDens_nonneg hπ hg u))]
  congr 1
  refine lintegral_congr fun u => ?_
  rw [ENNReal.ofReal_mul (hrP _), mul_comm]

/-! ## Discharging the integrability hypothesis of `fcircLaw_eq_fcircDens` -/

/-- Finite mass of the law of `p n₋` for an integrable `p`-density and a continuous cap density. -/
theorem capLawPlus_univ_lt_top {d : ℕ} {π : ℝ → ℝ} {g : Pos d → ℝ} (hπi : Integrable π)
    (hgc : Continuous g) : capLawPlus π g univ < ∞ := by
  have hm : Measurable fun q : sphere (0 : Pos d) 1 × Ioi (0 : ℝ) => (q.2 : ℝ) • (q.1 : Pos d) :=
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).measurable
  have : SFinite ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
    have h0 : (volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ) = volumeIoiPow 0 := by
      simp only [volumeIoiPow, pow_zero, ENNReal.ofReal_one]
      exact (withDensity_one).symm
    rw [h0]; infer_instance
  rw [capLawPlus, map_apply hm MeasurableSet.univ, preimage_univ, ← univ_prod_univ, prod_prod,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    restrict_univ, restrict_univ]
  refine ENNReal.mul_lt_top ?_ ?_
  · have hgi : Integrable (fun n : sphere (0 : Pos d) 1 => g n) (volume : Measure (Pos d)).toSphere :=
      (hgc.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    exact hgi.lintegral_lt_top
  · rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (π r))]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hπi.lintegral_lt_top

/-- `pairVelDens π g` is integrable (the law of `U₋` has finite mass). -/
theorem integrable_pairVelDens {d : ℕ} (hd : 1 ≤ d) {π : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hπ : ∀ r, 0 ≤ π r) (hg : ∀ x, 0 ≤ g x) (hπi : Integrable π) (hgc : Continuous g) :
    Integrable (pairVelDens π g) := by
  have hP := capLawPlus_univ_lt_top hπi hgc
  have h2 : capLawU π g univ < ∞ := by
    rw [capLawU, Measure.smul_apply, Measure.add_apply, map_apply measurable_neg MeasurableSet.univ,
      preimage_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hP, hP⟩)
  rw [capLawU_eq hd hπm hgc.measurable hπ hg, withDensity_apply _ MeasurableSet.univ,
    restrict_univ] at h2
  exact ⟨(measurable_pairVelDens hπm hgc.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (pairVelDens_nonneg hπ hg))).2 h2⟩

/-- The `hint` of `fcircLaw_eq_fcircDens` for a bounded measurable `r_P`. -/
theorem fcirc_integrand_integrable {d : ℕ} (hd : 1 ≤ d) {rP π : ℝ → ℝ} {g : Pos d → ℝ}
    (hrPm : Measurable rP) {B : ℝ} (hB : ∀ r, |rP r| ≤ B) (hπm : Measurable π)
    (hπ : ∀ r, 0 ≤ π r) (hg : ∀ x, 0 ≤ g x) (hπi : Integrable π) (hgc : Continuous g) :
    ∀ v : Pos d, Integrable fun u => rP ‖v - u‖ * pairVelDens π g u := fun v =>
  (integrable_pairVelDens hd hπm hπ hg hπi hgc).bdd_mul (c := B)
    (hrPm.comp (measurable_norm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hB _)

/-- Polar link under the source's `C_c` densities (l.5823-5843: smooth, compactly supported `r_C`,
`r_P`, `π`; smooth cap density `g`): `law(C, P + U₋)` has Lebesgue density `fcircDens`. -/
theorem fcircLaw_eq_fcircDens_of_compactSupport {d : ℕ} (hd : 1 ≤ d) {rC rP π : ℝ → ℝ}
    {g : Pos d → ℝ} (hrCc : Continuous rC) (hrPc : Continuous rP) (hrPs : HasCompactSupport rP)
    (hπc : Continuous π) (hπs : HasCompactSupport π) (hgc : Continuous g)
    (hrC : ∀ r, 0 ≤ rC r) (hrP : ∀ r, 0 ≤ rP r) (hπ : ∀ r, 0 ≤ π r) (hg : ∀ x, 0 ≤ g x) :
    fcircLaw rC rP π g =
      volume.withDensity fun z => ENNReal.ofReal (fcircDens rC rP (pairVelDens π g) z) := by
  obtain ⟨B, hB⟩ := hrPc.bounded_above_of_compact_support hrPs
  refine fcircLaw_eq_fcircDens hd hrCc.measurable hrPc.measurable hπc.measurable hgc.measurable
    hrC hrP hπ hg ?_
  exact fcirc_integrand_integrable hd hrPc.measurable (B := B)
    (fun r => by rw [← Real.norm_eq_abs]; exact hB r) hπc.measurable hπ hg
    (hπc.integrable_of_hasCompactSupport hπs) hgc

/-! ## SU-a: `S U₊` has the law of `U₋` (l.6142, "by construction") -/

theorem pairVelDens_apply_isometry {d : ℕ} (π : ℝ → ℝ) (g : Pos d → ℝ) (S : Pos d ≃ₗᵢ[ℝ] Pos d)
    (u : Pos d) : pairVelDens π g (S u) = pairVelDens π (g ∘ S) u := by
  unfold pairVelDens
  rw [LinearIsometryEquiv.norm_map, ← map_neg, ← map_smul, ← map_smul]
  rfl

theorem map_isometry_withDensity {d : ℕ} (S : Pos d ≃ₗᵢ[ℝ] Pos d) (f : Pos d → ℝ≥0∞) :
    ((volume : Measure (Pos d)).withDensity fun u => f (S u)).map S =
      (volume : Measure (Pos d)).withDensity f := by
  ext A hA
  rw [map_apply S.continuous.measurable hA, withDensity_apply _ (S.continuous.measurable hA),
    withDensity_apply _ hA]
  exact S.measurePreserving.setLIntegral_comp_preimage_emb S.toHomeomorph.measurableEmbedding f A

/-- SU-a: with `n₊` of density `g ∘ S` (the cap densities are interchanged by `S`, l.5842-5843),
`U₊ = ±p n₊` satisfies `law(S U₊) = law(U₋)`. Only that `S` is a linear isometry is used; the
involution property is not needed. -/
theorem capLawU_map_symm {d : ℕ} (hd : 1 ≤ d) (S : Pos d ≃ₗᵢ[ℝ] Pos d) {π : ℝ → ℝ}
    {g : Pos d → ℝ} (hπm : Measurable π) (hπ : ∀ r, 0 ≤ π r) (hgm : Measurable g)
    (hg : ∀ x, 0 ≤ g x) :
    (capLawU π (g ∘ S)).map S = capLawU π g := by
  rw [capLawU_eq hd hπm (hgm.comp S.continuous.measurable) hπ (fun x => hg _),
    capLawU_eq hd hπm hgm hπ hg]
  have h := map_isometry_withDensity S (fun v => ENNReal.ofReal (pairVelDens π g v))
  simp only [pairVelDens_apply_isometry] at h
  exact h

end KineticRiesz.LaneG
