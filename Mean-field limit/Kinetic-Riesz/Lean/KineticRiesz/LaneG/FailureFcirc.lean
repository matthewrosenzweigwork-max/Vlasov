module

public import KineticRiesz.LaneG.FailurePairData
public import KineticRiesz.LaneG.PolarLaw
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.spatialDensityL
public import KineticRiesz.Frozen.Shared.kineticPart
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# th:failure, node F5d: properties of `f° = failF (pairBundle d hd s) s` (`d ≥ 2`)

* Generic facts for `fcircDens rC rP (pairVelDens π g)` with continuous, compactly supported
  profiles: it is `C^∞` (convolution of an integrable compactly supported `pairVelDens` with the
  smooth radial `rP`), compactly supported, nonnegative, and has mass `1` (polar link `PolarLaw`).
* Generic facts for continuous compactly supported nonnegative densities: bounded spatial density,
  finite kinetic part and finite `log(1+|x|)` moment (the helper hypotheses of `restore_energy` and
  `tendsto_energy_prodLaw`).
* Instance: `failF (pairBundle d hd s) s` is a `C^∞`, compactly supported probability density,
  invariant under every linear isometry fixing `e_d` (th:failure, the `f₀` conjuncts).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Measure Set Metric Filter KineticRiesz.LaneG
open scoped ENNReal Convolution

variable {d : ℕ}

/-! ## Continuous compactly supported densities: energy-side helper hypotheses -/

theorem spatialDensityL_bdd_of_cc {f : Phase d → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∃ Mρ : ℝ≥0∞, Mρ ≠ ⊤ ∧ ∀ x, spatialDensityL f x ≤ Mρ := by
  obtain ⟨B, hB⟩ := hfc.bounded_above_of_compact_support hfs
  obtain ⟨R, hR⟩ := hfs.isCompact.isBounded.subset_closedBall 0
  refine ⟨ENNReal.ofReal B * volume (closedBall (0 : Pos d) R),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne, fun x => ?_⟩
  unfold spatialDensityL
  calc ∫⁻ v, ENNReal.ofReal (f (x, v))
      ≤ ∫⁻ v, (closedBall (0 : Pos d) R).indicator (fun _ => ENNReal.ofReal B) v := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ closedBall (0 : Pos d) R
        · rw [indicator_of_mem hv]
          have := hB (x, v)
          rw [Real.norm_eq_abs] at this
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans this)
        · rw [indicator_of_notMem hv]
          have hns : (x, v) ∉ tsupport f := fun h => hv (by
            have h' := hR h
            rw [mem_closedBall, dist_zero_right] at h' ⊢
            exact (norm_snd_le (x, v)).trans h')
          rw [image_eq_zero_of_notMem_tsupport hns, ENNReal.ofReal_zero]
    _ = _ := by rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]

theorem kineticPart_ne_top_of_cc {f : Phase d → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    kineticPart f ≠ ⊤ := by
  unfold kineticPart
  have hc : Continuous fun z : Phase d => ‖z.2‖ ^ 2 * f z := (continuous_snd.norm.pow 2).mul hfc
  exact ((hc.integrable_of_hasCompactSupport
    (hfs.mul_left (f := fun z : Phase d => ‖z.2‖ ^ 2))).lintegral_lt_top).ne

theorem logMoment_ne_top_of_cc {f : Phase d → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hf0 : ∀ z, 0 ≤ f z) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + ‖z.1‖)) ∂(densMeas f) ≠ ⊤ := by
  unfold densMeas
  have hm : Measurable fun z : Phase d => ENNReal.ofReal (f z) :=
    ENNReal.measurable_ofReal.comp hfc.measurable
  have hcl : Continuous fun z : Phase d => Real.log (1 + ‖z.1‖) :=
    (continuous_const.add continuous_fst.norm).log fun z =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'
  rw [lintegral_withDensity_eq_lintegral_mul _ hm
    (g := fun z : Phase d => ENNReal.ofReal (Real.log (1 + ‖z.1‖))) hcl.measurable.ennreal_ofReal]
  have heq : ∀ z : Phase d,
      ((fun z : Phase d => ENNReal.ofReal (f z)) *
        fun z : Phase d => ENNReal.ofReal (Real.log (1 + ‖z.1‖))) z =
        ENNReal.ofReal (f z * Real.log (1 + ‖z.1‖)) := fun z => (ENNReal.ofReal_mul (hf0 z)).symm
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr heq) ?_)
  exact ((hfc.mul hcl).integrable_of_hasCompactSupport
    (hfs.mul_right (f' := fun z : Phase d => Real.log (1 + ‖z.1‖)))).lintegral_lt_top

/-! ## Generic `fcircDens` facts -/

theorem fcircDens_eq_conv (rC rP : ℝ → ℝ) (h : Pos d → ℝ) :
    fcircDens rC rP h = fun z => rC ‖z.1‖ *
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun v : Pos d => rP ‖v‖) z.2 := by
  funext z
  simp only [fcircDens, convolution_lsmul, smul_eq_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)

theorem hasCompactSupport_pairVelDens {π : ℝ → ℝ} (hπs : HasCompactSupport π) (g : Pos d → ℝ) :
    HasCompactSupport (pairVelDens π g) := by
  obtain ⟨R, hR⟩ := hπs.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun u hu => ?_
  have h0 : π ‖u‖ = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (by
    have h' := hR h
    rw [mem_closedBall, dist_zero_right] at h' ⊢
    rwa [Real.norm_eq_abs, abs_norm] at h')
  simp [pairVelDens, h0]

theorem contDiff_fcircDens (hd : 1 ≤ d) {rC rP π : ℝ → ℝ} {g : Pos d → ℝ}
    (hrC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => rC ‖x‖)
    (hrP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => rP ‖x‖)
    (hrPs : HasCompactSupport fun x : Pos d => rP ‖x‖)
    (hπc : Continuous π) (hπs : HasCompactSupport π) (hπ : ∀ r, 0 ≤ π r)
    (hgc : Continuous g) (hg : ∀ x, 0 ≤ g x) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fcircDens rC rP (pairVelDens π g)) := by
  have hhi : Integrable (pairVelDens π g) := integrable_pairVelDens hd hπc.measurable hπ hg
    (hπc.integrable_of_hasCompactSupport hπs) hgc
  have hconv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (pairVelDens π g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun v : Pos d => rP ‖v‖) :=
    hrPs.contDiff_convolution_right _ hhi.locallyIntegrable hrP
  rw [fcircDens_eq_conv]
  exact (hrC.comp contDiff_fst).mul (hconv.comp contDiff_snd)

theorem hasCompactSupport_fcircDens {rC rP π : ℝ → ℝ} {g : Pos d → ℝ}
    (hrCs : HasCompactSupport fun x : Pos d => rC ‖x‖)
    (hrPs : HasCompactSupport fun x : Pos d => rP ‖x‖) (hπs : HasCompactSupport π) :
    HasCompactSupport (fcircDens rC rP (pairVelDens π g)) := by
  have hcs : HasCompactSupport
      (pairVelDens π g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun v : Pos d => rP ‖v‖) :=
    (hasCompactSupport_pairVelDens hπs g).convolution _ hrPs
  rw [fcircDens_eq_conv]
  refine HasCompactSupport.intro (hrCs.isCompact.prod hcs.isCompact) fun z hz => ?_
  simp only [mem_prod, not_and_or] at hz
  rcases hz with h1 | h2
  · have h := image_eq_zero_of_notMem_tsupport h1
    rw [show rC ‖z.1‖ = 0 from h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]

theorem fcircDens_nonneg {rC rP π : ℝ → ℝ} {g : Pos d → ℝ} (hrC : ∀ r, 0 ≤ rC r)
    (hrP : ∀ r, 0 ≤ rP r) (hπ : ∀ r, 0 ≤ π r) (hg : ∀ x, 0 ≤ g x) (z : Phase d) :
    0 ≤ fcircDens rC rP (pairVelDens π g) z :=
  mul_nonneg (hrC _) (integral_nonneg fun u => mul_nonneg (hrP _) (pairVelDens_nonneg hπ hg u))

/-- Mass of the law of `p n₋`. -/
theorem capLawPlus_univ {π : ℝ → ℝ} {g : Pos d → ℝ} (hπc : Continuous π) (hπs : HasCompactSupport π)
    (hπ : ∀ r, 0 ≤ π r) (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hπ1 : ∫ r, π r = 1)
    (hgc : Continuous g) (hg : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    capLawPlus π g univ = 1 := by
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
    restrict_univ, restrict_univ,
    lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (π r))]
  have hgi : Integrable (fun n : sphere (0 : Pos d) 1 => g n) (volume : Measure (Pos d)).toSphere :=
    (hgc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun n => hg _), hg1,
    setLIntegral_eq_of_support_subset (s := Ioi 0) ?_,
    ← ofReal_integral_eq_lintegral_ofReal (hπc.integrable_of_hasCompactSupport hπs)
      (Eventually.of_forall hπ), hπ1, ENNReal.ofReal_one, one_mul]
  intro r hr
  simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hr
  exact hπpos r hr.ne'

theorem capLawU_univ {π : ℝ → ℝ} {g : Pos d → ℝ} (hP : capLawPlus π g univ = 1) :
    capLawU π g univ = 1 := by
  rw [capLawU, Measure.smul_apply, Measure.add_apply, map_apply measurable_neg MeasurableSet.univ, preimage_univ,
    smul_eq_mul, hP, ← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem lintegral_radial_eq_one {r : ℝ → ℝ} (hrc : Continuous fun x : Pos d => r ‖x‖)
    (hrs : HasCompactSupport fun x : Pos d => r ‖x‖) (hr0 : ∀ t, 0 ≤ r t)
    (hr1 : ∫ x : Pos d, r ‖x‖ = 1) : ∫⁻ x : Pos d, ENNReal.ofReal (r ‖x‖) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hrc.integrable_of_hasCompactSupport hrs)
    (Eventually.of_forall fun x => hr0 _), hr1, ENNReal.ofReal_one]

theorem lintegral_fcircDens (hd : 1 ≤ d) {rC rP π : ℝ → ℝ} {g : Pos d → ℝ}
    (hrCc : Continuous rC) (hrPc : Continuous rP) (hrPs' : HasCompactSupport rP)
    (hrCs : HasCompactSupport fun x : Pos d => rC ‖x‖)
    (hrPs : HasCompactSupport fun x : Pos d => rP ‖x‖)
    (hrC : ∀ r, 0 ≤ rC r) (hrP : ∀ r, 0 ≤ rP r)
    (hrC1 : ∫ x : Pos d, rC ‖x‖ = 1) (hrP1 : ∫ x : Pos d, rP ‖x‖ = 1)
    (hπc : Continuous π) (hπs : HasCompactSupport π) (hπ : ∀ r, 0 ≤ π r)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hπ1 : ∫ r, π r = 1)
    (hgc : Continuous g) (hg : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    ∫⁻ z, ENNReal.ofReal (fcircDens rC rP (pairVelDens π g) z) = 1 := by
  have hL := fcircLaw_eq_fcircDens_of_compactSupport hd hrCc hrPc hrPs' hπc hπs hgc hrC hrP hπ hg
  have hU := capLawU_univ (capLawPlus_univ hπc hπs hπ hπpos hπ1 hgc hg hg1)
  have : IsFiniteMeasure (capLawU π g) := ⟨by rw [hU]; exact ENNReal.one_lt_top⟩
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hL, fcircLaw, ← univ_prod_univ, prod_prod, withDensity_apply _ MeasurableSet.univ,
    restrict_univ, Measure.conv, map_apply (f := fun q : Pos d × Pos d => q.1 + q.2) (by fun_prop) MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, prod_prod, withDensity_apply _ MeasurableSet.univ,
    restrict_univ, hU,
    lintegral_radial_eq_one ((hrCc.comp continuous_norm)) hrCs hrC hrC1,
    lintegral_radial_eq_one ((hrPc.comp continuous_norm)) hrPs hrP hrP1, one_mul, one_mul]

/-! ## The pair instance -/

theorem failF_of_two_le (δ : FailData d) (s : ℝ) (hd : 2 ≤ d) :
    failF δ s = fcircDens δ.rC δ.rP (pairVelDens δ.π δ.g) := by
  funext z; exact ite_eq_left hd

theorem radDens_nonneg (κ t : ℝ) : 0 ≤ radDens d κ t :=
  mul_nonneg (inv_nonneg.2 (integral_nonneg fun _ => bumpE_nonneg _ _ _)) (expNegInvGlue.nonneg _)

theorem continuous_radDens (κ : ℝ) : Continuous (radDens d κ) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_const.sub (continuous_pow 2)))

theorem hasCompactSupport_radDens {κ : ℝ} (hκ : 0 ≤ κ) : HasCompactSupport (radDens d κ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) κ) fun t ht => ?_
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
  have h2 : κ ^ 2 - t ^ 2 ≤ 0 := by nlinarith [sq_abs t, abs_nonneg t]
  simp [radDens, expNegInvGlue.zero_of_nonpos h2]

theorem contDiff_radDens_norm (κ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Pos d => radDens d κ ‖x‖ := by
  simp only [radDens_norm]; exact contDiff_nbumpE volume (0 : Pos d) κ

theorem integral_radDens_norm {κ : ℝ} (hκ : 0 < κ) : ∫ x : Pos d, radDens d κ ‖x‖ = 1 := by
  simp only [radDens_norm]; exact integral_nbumpE volume (0 : Pos d) hκ

/-- F5d, the `f₀` conjuncts of th:failure for the pair instance: `C^∞`, compactly supported
probability density. -/
theorem failF_pair_regular (hd : 2 ≤ d) (s : ℝ) :
    IsProbDensity (failF (pairBundle d hd s) s) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (failF (pairBundle d hd s) s) ∧
      HasCompactSupport (failF (pairBundle d hd s) s) := by
  have hd1 : 1 ≤ d := by omega
  have hk := kap_pos
  have hcap := capDens_isSec5CapData hd hk (by norm_num [kap])
  have hπc : Continuous (nbumpE volume (1 : ℝ) kap) :=
    (contDiff_nbumpE volume (1 : ℝ) kap (n := 0)).continuous
  have hπs : HasCompactSupport (nbumpE volume (1 : ℝ) kap) := hasCompactSupport_nbumpE volume 1 hk.le
  have hπ0 : ∀ r, 0 ≤ nbumpE volume (1 : ℝ) kap r := nbumpE_nonneg volume 1 hk
  have hπpos : ∀ r, nbumpE volume (1 : ℝ) kap r ≠ 0 → 0 < r := fun r hr => by
    rw [nbumpE_ne_zero_iff volume 1 hk, Real.norm_eq_abs] at hr
    have := (abs_lt.1 hr).1
    norm_num [kap] at this ⊢; linarith
  have hgc : Continuous (capDens d hd kap) := hcap.2.2.2.1.continuous
  have hcont := contDiff_fcircDens hd1 (contDiff_radDens_norm (d := d) kap)
    (contDiff_radDens_norm (d := d) kap) (hasCompactSupport_radDens_norm hk.le) hπc hπs hπ0 hgc
    hcap.2.2.2.2.1
  have hcs := hasCompactSupport_fcircDens (g := capDens d hd kap)
    (hasCompactSupport_radDens_norm (d := d) hk.le) (hasCompactSupport_radDens_norm hk.le) hπs
  have h1 := lintegral_fcircDens hd1 (continuous_radDens kap) (continuous_radDens kap)
    (hasCompactSupport_radDens hk.le) (hasCompactSupport_radDens_norm hk.le)
    (hasCompactSupport_radDens_norm hk.le) (radDens_nonneg kap) (radDens_nonneg kap)
    (integral_radDens_norm hk) (integral_radDens_norm hk) hπc hπs hπ0 hπpos
    (integral_nbumpE volume 1 hk) hgc hcap.2.2.2.2.1 hcap.2.2.2.2.2.2.1
  have h0 := fcircDens_nonneg (radDens_nonneg (d := d) kap) (radDens_nonneg (d := d) kap) hπ0
    hcap.2.2.2.2.1
  have hpb : failF (pairBundle d hd s) s = fcircDens (radDens d kap) (radDens d kap)
      (pairVelDens (nbumpE volume 1 kap) (capDens d hd kap)) := failF_of_two_le _ _ hd
  rw [hpb]
  refine ⟨⟨h0, hcont.continuous.integrable_of_hasCompactSupport hcs, ?_⟩, hcont, hcs⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    hcont.continuous.aestronglyMeasurable]
  exact (congrArg ENNReal.toReal h1).trans ENNReal.toReal_one

/-- F5d, th:failure's invariance conjunct for the pair instance: `f₀` is invariant under every linear
isometry `A` fixing `e_d`, applied simultaneously to position and velocity. -/
theorem failF_pair_invariant (hd : 2 ≤ d) (s : ℝ) (A : Pos d ≃ₗᵢ[ℝ] Pos d)
    (hA : A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
      EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) (x v : Pos d) :
    failF (pairBundle d hd s) s (A x, A v) = failF (pairBundle d hd s) s (x, v) := by
  rw [failF_of_two_le _ _ hd]
  exact fcirc_invariant_src hd (capDens_isSec5CapData hd kap_pos (by norm_num [kap])) _ _ _ A hA (x, v)

/-- F5d, the energy-side helper hypotheses for the pair instance (consumed by F20 through
`restore_energy` / `tendsto_energy_prodLaw`). -/
theorem failF_pair_energyHyps (hd : 2 ≤ d) (s : ℝ) :
    (∃ Mρ : ℝ≥0∞, Mρ ≠ ⊤ ∧ ∀ x, spatialDensityL (failF (pairBundle d hd s) s) x ≤ Mρ) ∧
      kineticPart (failF (pairBundle d hd s) s) ≠ ⊤ ∧
      ∫⁻ z, ENNReal.ofReal (Real.log (1 + ‖z.1‖)) ∂(densMeas (failF (pairBundle d hd s) s)) ≠ ⊤ := by
  obtain ⟨hP, hc, hs⟩ := failF_pair_regular hd s
  exact ⟨spatialDensityL_bdd_of_cc hc.continuous hs, kineticPart_ne_top_of_cc hc.continuous hs,
    logMoment_ne_top_of_cc hc.continuous hs hP.1⟩

end KineticRiesz.Impl.LaneG.Failure
