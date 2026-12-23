module

public import KineticRiesz.Impl.LaneA.RieszUniqOsgood
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# A: smoothness of the Riesz field of a smooth compactly supported density (route R3, step B1)

For `s + 1 < d` the kernel `K = rieszForce s` is locally integrable, so for `g ∈ C_c^n`
the convolution `K ⋆[L] g` is `C^n` (Mathlib `HasCompactSupport.contDiff_convolution_right`), and
`‖∇^j (K ⋆[L] g)‖∞ ≤ ‖L‖ (‖∇^j g‖∞ · d|B_1|/(d-s-1) + ‖∇^j g‖₁)` (cf. l.9636-9641).
The Riesz field of `ρ dx` is `K ⋆[(lsmul ℝ ℝ).flip] ρ`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution

/-- Unit-ball part of `|y|^{-(s+1)}`. -/
@[expose] noncomputable def nearOne {d : ℕ} (s : ℝ) (y : Pos d) : ℝ :=
  if ‖y‖ ≤ 1 then ‖y‖ ^ (-(s + 1)) else 0

theorem nearOne_nonneg {d : ℕ} (s : ℝ) (y : Pos d) : 0 ≤ nearOne s y := by
  unfold nearOne; split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

theorem measurable_nearOne {d : ℕ} (s : ℝ) : Measurable (nearOne (d := d) s) := by
  unfold nearOne
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_norm.pow_const _) measurable_const

/-- `d |B_1| / (d - s - 1) = ∫_{B_1} |y|^{-(s+1)} dy`. -/
@[expose] noncomputable def nearConst (d : ℕ) (s : ℝ) : ℝ :=
  d * volume.real (ball (0 : Pos d) 1) / ((d : ℝ) - (s + 1))

theorem nearConst_nonneg {d : ℕ} {s : ℝ} (hsd : s + 1 < d) : 0 ≤ nearConst d s :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (by linarith)

theorem lintegral_nearOne {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) :
    ∫⁻ y : Pos d, ENNReal.ofReal (nearOne s y) = ENNReal.ofReal (nearConst d s) := by
  obtain ⟨hI, hv⟩ := radial_near hd (b := 1) (β := s + 1) one_pos hsd
  have := lintegral_radial hd (fun r => if r ≤ 1 then r ^ (-(s + 1)) else 0)
    (fun r hr => by split_ifs <;> [exact Real.rpow_nonneg hr _; exact le_rfl]) hI
  rw [hv, Real.one_rpow, ← div_eq_mul_one_div] at this
  unfold nearOne nearConst
  exact this

theorem integrable_nearOne {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) :
    Integrable (nearOne (d := d) s) volume := by
  refine ⟨(measurable_nearOne s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (nearOne_nonneg s)), lintegral_nearOne hd hsd]
  exact ENNReal.ofReal_lt_top

theorem norm_rieszForce_le_nearOne_add_one {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (y : Pos d) :
    ‖rieszForce s y‖ ≤ nearOne s y + 1 := by
  unfold nearOne
  by_cases hy : ‖y‖ ≤ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
    linarith [norm_rieszForce_le_rpow s y]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), zero_add]
    exact (norm_rieszForce_le_rpow s y).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by push Not at hy; linarith) (by linarith))

theorem locallyIntegrable_rieszForce {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) :
    LocallyIntegrable (rieszForce (d := d) s) volume := by
  have hg : LocallyIntegrable (fun y : Pos d => nearOne s y + 1) volume :=
    (integrable_nearOne hd hsd).locallyIntegrable.add (locallyIntegrable_const 1)
  refine hg.mono (measurable_rieszForce s).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by linarith [nearOne_nonneg s y])]
  exact norm_rieszForce_le_nearOne_add_one hs y

theorem lintegral_sub_left_pos {d : ℕ} (g : Pos d → ℝ≥0∞) (x : Pos d) :
    ∫⁻ t, g (x - t) = ∫⁻ t, g t := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  exact lintegral_sub_left_eq_self g x

/-- Sup/L¹ bound for `K ⋆[L] g`. -/
theorem norm_conv_rieszForce_le {E' F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (hsd : s + 1 < d) (L : Pos d →L[ℝ] F' →L[ℝ] E') {g : Pos d → F'} (hg : Continuous g)
    (hcg : HasCompactSupport g) {A I : ℝ} (hA : ∀ y, ‖g y‖ ≤ A) (hI : ∫ y, ‖g y‖ ≤ I) (x : Pos d) :
    ‖(rieszForce s ⋆[L, volume] g) x‖ ≤ ‖L‖ * (A * nearConst d s + I) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hgi : Integrable (fun y => ‖g y‖) := hg.norm.integrable_of_hasCompactSupport hcg.norm
  have hI0 : 0 ≤ I := (integral_nonneg (fun y => norm_nonneg (g y))).trans hI
  have hN := nearConst_nonneg hsd
  rw [convolution_def]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg L.opNorm_nonneg (by positivity)) ?_)
  have hpt : ∀ t, ENNReal.ofReal ‖L (rieszForce s t) (g (x - t))‖ ≤
      ENNReal.ofReal ‖L‖ * (ENNReal.ofReal (nearOne s t) * ENNReal.ofReal A +
        ENNReal.ofReal ‖g (x - t)‖) := by
    intro t
    have e : ENNReal.ofReal ‖L‖ * (ENNReal.ofReal (nearOne s t) * ENNReal.ofReal A +
        ENNReal.ofReal ‖g (x - t)‖) = ENNReal.ofReal (‖L‖ * (nearOne s t * A + ‖g (x - t)‖)) := by
      rw [ENNReal.ofReal_mul L.opNorm_nonneg, ENNReal.ofReal_add
        (mul_nonneg (nearOne_nonneg s t) hA0) (norm_nonneg _), ENNReal.ofReal_mul (nearOne_nonneg s t)]
    rw [e]
    refine ENNReal.ofReal_le_ofReal ((L.le_opNorm₂ _ _).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ L.opNorm_nonneg
    have h1 := norm_rieszForce_le_nearOne_add_one hs t
    have h2 := hA (x - t)
    have h3 := nearOne_nonneg s t
    nlinarith [norm_nonneg (g (x - t)), norm_nonneg (rieszForce s t)]
  have hmN : Measurable (fun t => ENNReal.ofReal (nearOne (d := d) s t) * ENNReal.ofReal A) :=
    (ENNReal.measurable_ofReal.comp (measurable_nearOne s)).mul_const _
  calc ∫⁻ t, ENNReal.ofReal ‖L (rieszForce s t) (g (x - t))‖
      ≤ ∫⁻ t, ENNReal.ofReal ‖L‖ * (ENNReal.ofReal (nearOne s t) * ENNReal.ofReal A +
        ENNReal.ofReal ‖g (x - t)‖) := lintegral_mono hpt
    _ = ENNReal.ofReal ‖L‖ * ((∫⁻ t, ENNReal.ofReal (nearOne s t)) * ENNReal.ofReal A +
        ∫⁻ t, ENNReal.ofReal ‖g (x - t)‖) := by
        have hmG : Measurable (fun t => ENNReal.ofReal ‖g (x - t)‖) :=
          ENNReal.measurable_ofReal.comp (hg.norm.comp (continuous_const.sub continuous_id)).measurable
        have hmNG : Measurable (fun t => ENNReal.ofReal (nearOne (d := d) s t) * ENNReal.ofReal A +
            ENNReal.ofReal ‖g (x - t)‖) := hmN.add hmG
        rw [lintegral_const_mul _ hmNG, lintegral_add_left hmN,
          lintegral_mul_const (f := fun t : Pos d => ENNReal.ofReal (nearOne s t)) _
            (ENNReal.measurable_ofReal.comp (measurable_nearOne (d := d) s))]
    _ = ENNReal.ofReal ‖L‖ * (ENNReal.ofReal (nearConst d s) * ENNReal.ofReal A +
        ENNReal.ofReal (∫ y, ‖g y‖)) := by
        rw [lintegral_nearOne hd hsd, lintegral_sub_left_pos (fun t => ENNReal.ofReal ‖g t‖) x,
          ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun y => norm_nonneg _)]
    _ ≤ ENNReal.ofReal ‖L‖ * (ENNReal.ofReal (nearConst d s) * ENNReal.ofReal A + ENNReal.ofReal I) := by
        gcongr
    _ = ENNReal.ofReal (‖L‖ * (A * nearConst d s + I)) := by
        rw [← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_add (by positivity) hI0,
          ← ENNReal.ofReal_mul L.opNorm_nonneg]
        congr 2; ring

/-- Derivative bounds for `K ⋆[L] g`, `g ∈ C_c^j`, by induction on `j`. -/
theorem norm_iteratedFDeriv_conv_rieszForce_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (hsd : s + 1 < d) (j : ℕ) :
    ∀ {E' F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E']
      [NormedSpace ℝ E'] [CompleteSpace E'] (L : Pos d →L[ℝ] F' →L[ℝ] E') {g : Pos d → F'},
      ContDiff ℝ j g → HasCompactSupport g → ∀ {A I : ℝ}, (∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ A) →
      ∫ y, ‖iteratedFDeriv ℝ j g y‖ ≤ I → ∀ x,
      ‖iteratedFDeriv ℝ j (rieszForce s ⋆[L, volume] g) x‖ ≤ ‖L‖ * (A * nearConst d s + I) := by
  induction j with
  | zero =>
    intro E' F' _ _ _ _ _ L g hg hcg A I hA hI x
    simp only [norm_iteratedFDeriv_zero] at hA hI ⊢
    exact norm_conv_rieszForce_le hd hs hsd L hg.continuous hcg hA hI x
  | succ j ih =>
    intro E' F' _ _ _ _ _ L g hg hcg A I hA hI x
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 j)
    have hK := locallyIntegrable_rieszForce hd hs hsd
    have hfd : fderiv ℝ (rieszForce s ⋆[L, volume] g) =
        rieszForce s ⋆[L.precompR (Pos d), volume] fderiv ℝ g :=
      funext fun x₀ => (hcg.hasFDerivAt_convolution_right L hK hg1 x₀).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    have hgd : ContDiff ℝ j (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast le_refl _)
    have key := ih (L.precompR (Pos d)) hgd (hcg.fderiv (𝕜 := ℝ)) (A := A) (I := I)
      (fun y => by rw [norm_iteratedFDeriv_fderiv]; exact hA y)
      (by simpa only [norm_iteratedFDeriv_fderiv] using hI) x
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    have hI0 : 0 ≤ I := (integral_nonneg (fun y => norm_nonneg _)).trans hI
    exact key.trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_precompR_le _ L)
      (by have := nearConst_nonneg hsd; positivity))

theorem contDiff_conv_rieszForce {E' F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : 0 ≤ s) (hsd : s + 1 < d) (L : Pos d →L[ℝ] F' →L[ℝ] E') {g : Pos d → F'} {n : ℕ∞}
    (hg : ContDiff ℝ n g) (hcg : HasCompactSupport g) :
    ContDiff ℝ n (rieszForce s ⋆[L, volume] g) :=
  hcg.contDiff_convolution_right L (locallyIntegrable_rieszForce hd hs hsd) hg

/-- The Riesz field of `ρ dx` as a convolution. -/
theorem rieszField_withDensity_eq_conv {d : ℕ} (s : ℝ) {ρ : Pos d → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρm : Measurable ρ) (x : Pos d) :
    rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) x =
      (rieszForce s ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  unfold rieszField
  have hw : (fun y => ENNReal.ofReal (ρ y)) = fun y => ((ρ y).toNNReal : ℝ≥0∞) := rfl
  rw [hw, integral_withDensity_eq_integral_smul hρm.real_toNNReal, convolution_def]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  have h1 : ∀ y, (ρ y).toNNReal • rieszForce s (x - y) = ρ y • rieszForce s (x - y) := fun y => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hρ0 y)]
  simp_rw [h1]
  have h2 := integral_sub_left_eq_self (μ := volume) (fun y => ρ y • rieszForce s (x - y)) x
  simp only [sub_sub_cancel] at h2
  exact h2.symm

end KineticRiesz.LaneA
