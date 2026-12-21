module

public import KineticRiesz.Impl.LaneH.GibbsUltra.SignedPotential
public import KineticRiesz.Impl.LaneC.PositionEnergy

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Topology Set Metric KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneC KineticRiesz.Impl.LaneC.Radial KineticRiesz.Impl.LaneC.Elimination
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff

private theorem bounded_fraction_tilt {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {g : X → ℝ} {C K : ℝ} (h : Tilt.Control P g C K)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Tilt.Control P (fun x => a*g x) (1+C) (max K 0) := by
  have hF := h.int.const_mul a
  have hsq (x : X) : Real.exp (a*g x)^2 ≤ 1 + Real.exp (g x)^2 := by
    rcases le_total 0 (g x) with hx | hx
    · have hax := mul_le_of_le_one_left hx ha₁
      have hh := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 hax) 2
      linarith
    · have hax := mul_nonpos_of_nonneg_of_nonpos ha hx
      have he := Real.exp_le_one_iff.2 hax
      nlinarith [Real.exp_pos (a*g x),sq_nonneg (Real.exp (g x))]
  have hI : Integrable (fun x => Real.exp (a*g x)^2) P :=
    ((integrable_const (1:ℝ)).add h.sqInt).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable hF.aestronglyMeasurable).pow 2)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq x)
  refine ⟨hF,?_,hI,?_⟩
  · rw [integral_const_mul]
    have hc : -max K 0 ≤ -K := neg_le_neg (le_max_left _ _)
    have hcn : -max K 0 ≤ 0 := neg_nonpos.mpr (le_max_right _ _)
    have ht : -max K 0 ≤ a * -max K 0 := by
      rw [mul_comm]
      exact le_mul_of_le_one_right hcn ha₁
    exact ht.trans (mul_le_mul_of_nonneg_left (hc.trans h.avg) ha)
  · have hJ := integral_mono hI ((integrable_const (1:ℝ)).add h.sqInt) hsq
    change (∫ x, Real.exp (a*g x)^2 ∂P) ≤ ∫ x, 1 + Real.exp (g x)^2 ∂P at hJ
    rw [integral_add (integrable_const _) h.sqInt,integral_const,probReal_univ,one_smul] at hJ
    exact hJ.trans (add_le_add_right h.sq _)

private theorem compact_position_projection {d : ℕ} {f : Phase d → ℝ} (hfm : Measurable f) :
    (densMeas f).map Prod.fst = (volume : Measure (Pos d)).withDensity (spatialDensityL f) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA,densMeas,withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA]
  have he : Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Pos d)) := by ext z; simp
  rw [he,Measure.volume_eq_prod,setLIntegral_prod _ hfm.ennreal_ofReal.aemeasurable.restrict,Measure.restrict_univ]
  rfl

/-- Uniform exponential-integral control for the literal Lane H modulation. The
only analytic partition input is the already checked independent-pair estimate
from the contiguity proof; no external theorem or additional reference is used. -/
theorem compact_smallRange_tilt {d : ℕ} {s B : ℝ} (hs : 0 ≤ s) (hsd : s < (d:ℝ)/2) (hB : 0 ≤ B)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfs : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hrange : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ C K : ℝ, ∀ N, ∀ β ∈ Icc (0:ℝ) B, Tilt.Control (prodLaw f N)
      (fun Z => -β * modEnergy s f Z) C K := by
  let : IsProbabilityMeasure (densMeas f) := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_densMeas hf
  let ρ : Measure (Pos d) := volume.withDensity (spatialDensityL f)
  have hfm := hfs.continuous.measurable
  have hπ : (densMeas f).map Prod.fst = ρ := compact_position_projection hfm
  let : IsProbabilityMeasure ρ := hπ ▸ (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hd : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  let : NeZero d := ⟨hd.ne'⟩
  have hzero (x : Pos d) : ρ {x} = 0 := by
    change (volume.withDensity (spatialDensityL f)) {x} = 0
    exact measure_singleton x
  obtain ⟨M,hM,hρ⟩ := KineticRiesz.Impl.LaneG.Failure.spatialDensityL_bdd_of_cc hfs.continuous hK
  have hρb : ρ ≤ M • volume := by
    calc ρ ≤ volume.withDensity (fun _ : Pos d => M) := withDensity_mono (ae_of_all _ hρ)
      _ = _ := withDensity_const _
  have hm := KineticRiesz.Impl.LaneG.Failure.measurable_spatialDensityL hfm
  have hlog : s = 0 → ∃ R : ℝ, ∀ᵐ x ∂ρ, ‖x‖ ≤ R := by
    intro _
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Phase d)).1 hK.isCompact.isBounded
    refine ⟨R,(ae_withDensity_iff' hm.aemeasurable).mpr (ae_of_all _ fun x hx => ?_)⟩
    apply le_of_not_gt
    intro hxR
    apply hx
    unfold spatialDensityL
    refine (lintegral_congr (g := fun _ => (0:ℝ≥0∞)) fun v => ?_).trans lintegral_zero
    rw [show f (x,v) = 0 from ?_,ENNReal.ofReal_zero]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have h := hR hz
    rw [mem_closedBall,dist_zero_right] at h
    exact not_lt_of_ge ((norm_fst_le (x,v)).trans h) hxR
  obtain ⟨hW,hpM,hpI,heI,_⟩ := signedPotential_compact hrange hf hfs hK
  have hp (x : Pos d) : potP s f x = ∫ y, val s ‖x-y‖ ∂ρ := by
    have hV : Measurable (fun y : Pos d => val s ‖x-y‖) :=
      (val_meas s).comp (measurable_const.sub measurable_id).norm
    rw [← hπ,integral_map measurable_fst.aemeasurable hV.aestronglyMeasurable]
    exact ((signed_spatial_expectation hf hfm hV (by
      simpa only [val,rieszPotential] using hW.1 x)).2).symm
  have hI : potI s f = ∫ x, potP s f x ∂ρ := by
    rw [← hπ,integral_map measurable_fst.aemeasurable hpM.aestronglyMeasurable,heI]
  let B' := B+1
  have hB' : 0 < B' := by dsimp only [B']; linarith
  obtain ⟨C,K,H⟩ := position_control measurable_fst hπ hzero hρb hM hs hsd hlog hp hI
    (fun _ => B') (fun _ => ⟨hB'.le,le_rfl⟩)
  refine ⟨1+C,max K 0,fun N β hβ => ?_⟩
  have hctrl : Tilt.Control (prodLaw f N) (fun Z => -B' * modEnergy s f Z) C K := by
    simpa only [iid,prodLaw,raw,pairs,one_div,Function.comp_apply,val,rieszPotential,modEnergy]
      using H N
  let : IsProbabilityMeasure (prodLaw f N) := LaneE.prodLaw_isProbabilityMeasure hf N
  have ha : 0 ≤ β/B' := div_nonneg hβ.1 hB'.le
  have ha₁ : β/B' ≤ 1 := (div_le_one hB').2 (hβ.2.trans (by dsimp only [B']; linarith))
  have hX := bounded_fraction_tilt hctrl ha ha₁
  have ht (Z : Config d N) : β/B' * (-B' * modEnergy s f Z) = -β * modEnergy s f Z := by
    calc β/B' * (-B' * modEnergy s f Z) = (β/B' * B') * (-modEnergy s f Z) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hB'.ne',mul_neg,neg_mul]
  simpa only [ht] using hX

/-- The Lane H partition function is positive and finite, with logarithm
uniformly bounded in every compact nonnegative inverse-temperature range. -/
theorem compact_smallRange_logZ {d : ℕ} {s B : ℝ} (hs : 0 ≤ s) (hsd : s < (d:ℝ)/2)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfs : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hrange : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Icc (0:ℝ) B,
      partitionFn s N f β ≠ 0 ∧ partitionFn s N f β ≠ ⊤ ∧
      (1 / (N : ℝ)) * |Real.log (partitionFn s N f β).toReal| ≤ ε := by
  obtain ⟨C,K,H⟩ := compact_smallRange_tilt hs hsd (le_max_right B 0) hf hfs hK hrange
  let L := max (|K|) (|Real.log (1+C)|)
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (L/ε))
  filter_upwards [eventually_ge_atTop n] with N hN β hβ
  let : IsProbabilityMeasure (prodLaw f N) := LaneE.prodLaw_isProbabilityMeasure hf N
  have h := H N β ⟨hβ.1,hβ.2.trans (le_max_left _ _)⟩
  have hZ : partitionFn s N f β = ENNReal.ofReal (Tilt.normalizer (prodLaw f N)
      (fun Z => -β * modEnergy s f Z)) := by
    unfold partitionFn Tilt.normalizer
    rw [ofReal_integral_eq_lintegral_ofReal h.expInt (ae_of_all _ fun Z => (Real.exp_pos _).le)]
  rw [hZ,ENNReal.toReal_ofReal h.pos.le]
  refine ⟨(ENNReal.ofReal_pos.2 h.pos).ne',ENNReal.ofReal_ne_top,?_⟩
  have hℓ : |Real.log (Tilt.normalizer (prodLaw f N) (fun Z => -β * modEnergy s f Z))| ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) h.lower
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log h.pos h.upper
    exact abs_le.2 ⟨(neg_le_neg ((le_abs_self K).trans (le_max_left _ _))).trans h1,
      h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hnr : (n:ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N:ℝ) := (zero_lt_one.trans_le (le_max_left _ _)).trans (hn.trans_le hnr)
  refine (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans ?_
  rw [one_div_mul_eq_div,div_le_iff₀ hN₀]
  have hLN : L/ε ≤ (N:ℝ) := (le_max_right _ _).trans (hn.trans_le hnr).le
  exact ((div_le_iff₀ hε).1 hLN).trans_eq (mul_comm _ _)

end KineticRiesz.Impl.LaneH.GibbsUltra
