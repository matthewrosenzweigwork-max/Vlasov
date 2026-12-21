module

public import KineticRiesz.Impl.LaneA.RieszUniqOsgood

/-!
# th:main approximation chain, X5d.1: eq:mass (source l.9216-9223)

"In the force integrals in initial coordinates a change of the initial density alone costs at most
`C (r^{d-α} + r^{-α} δ) ≤ C' δ^{1-α/d}`, `r = δ^{1/d}`. For the first term transport both initial
densities by the same flow and use eq:densityP for each."

Setting: two nonnegative integrable initial densities `f, F` on `Phase d`, one measurable position map
`X` (e.g. `z ↦ (Φ t z).1`, see `LaneA.pushDensity_map_fst`), both pushed spatial measures bounded by
`R · volume`, and `∫ |f - F| ≤ δ` with `δ > 0`. Then the two Riesz fields differ by at most
`massConst d s R · δ^{1-(s+1)/d}` at every point. The kernel is split at `3 δ^{1/d}` with Lane A's
`nearK`; the near part is paid by the density bounds of `f` and `F`, the far part by `δ`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The constant of eq:mass. -/
noncomputable def massConst (d : ℕ) (s : ℝ) (R : ℝ≥0) : ℝ :=
  2 * R * (LaneA.ballConst d * 3 ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))) + 1

theorem massConst_nonneg {s : ℝ} (hsd : s + 1 < d) (R : ℝ≥0) : 0 ≤ massConst d s R := by
  have h1 : 0 < (d : ℝ) - (s + 1) := by linarith
  have := LaneA.ballConst_nonneg d
  unfold massConst
  positivity

/-- Pointwise split of the kernel at `3ρ`, for weights `0 ≤ a ≤ b`. -/
theorem norm_force_mul_le {s : ℝ} (hs : 0 ≤ s) {ρ : ℝ} (hρ : 0 < ρ) (y : Pos d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    a * ‖rieszForce s y‖ ≤ b * LaneA.nearK s ρ y + ρ ^ (-(s + 1)) * a := by
  have hK := LaneA.norm_rieszForce_le_rpow s y
  have hn := LaneA.nearK_nonneg s ρ y
  have hρs : 0 ≤ ρ ^ (-(s + 1)) := Real.rpow_nonneg hρ.le _
  by_cases hy : ‖y‖ ≤ 3 * ρ
  · have he : LaneA.nearK s ρ y = ‖y‖ ^ (-(s + 1)) := by
      unfold LaneA.nearK; simp [hy]
    rw [he]
    have h1 : a * ‖rieszForce s y‖ ≤ b * ‖y‖ ^ (-(s + 1)) :=
      mul_le_mul hab hK (norm_nonneg _) (ha.trans hab)
    linarith [mul_nonneg hρs ha]
  · have hy' : 3 * ρ < ‖y‖ := not_le.1 hy
    have h1 : ‖y‖ ^ (-(s + 1)) ≤ ρ ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos hρ (by linarith) (by linarith)
    have h2 : a * ‖rieszForce s y‖ ≤ ρ ^ (-(s + 1)) * a := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hK.trans h1) ha
    linarith [mul_nonneg (ha.trans hab) hn]

theorem lintegral_force_le {s : ℝ} (hs : 0 ≤ s) {ρ : ℝ} (hρ : 0 < ρ) {X : Phase d → Pos d}
    (hX : Measurable X) (x : Pos d) {a b : Phase d → ℝ} (ha : ∀ w, 0 ≤ a w)
    (hab : ∀ w, a w ≤ b w) (hb : AEMeasurable b volume) :
    ∫⁻ w, ENNReal.ofReal (a w * ‖rieszForce s (x - X w)‖) ≤
      (∫⁻ w, ENNReal.ofReal (b w) * ENNReal.ofReal (LaneA.nearK s ρ (x - X w))) +
        ENNReal.ofReal (ρ ^ (-(s + 1))) * ∫⁻ w, ENNReal.ofReal (a w) := by
  have hm : AEMeasurable (fun w => ENNReal.ofReal (b w) *
      ENNReal.ofReal (LaneA.nearK s ρ (x - X w))) volume :=
    hb.ennreal_ofReal.mul (ENNReal.measurable_ofReal.comp
      ((LaneA.measurable_nearK s ρ).comp (measurable_const.sub hX))).aemeasurable
  calc ∫⁻ w, ENNReal.ofReal (a w * ‖rieszForce s (x - X w)‖)
      ≤ ∫⁻ w, (ENNReal.ofReal (b w) * ENNReal.ofReal (LaneA.nearK s ρ (x - X w)) +
          ENNReal.ofReal (ρ ^ (-(s + 1))) * ENNReal.ofReal (a w)) := lintegral_mono fun w => by
        rw [← ENNReal.ofReal_mul ((ha w).trans (hab w)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _),
          ← ENNReal.ofReal_add (mul_nonneg ((ha w).trans (hab w)) (LaneA.nearK_nonneg _ _ _))
            (mul_nonneg (Real.rpow_nonneg hρ.le _) (ha w))]
        exact ENNReal.ofReal_le_ofReal (norm_force_mul_le hs hρ _ (ha w) (hab w))
    _ = _ := by rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The near part against one density, through its pushed spatial bound. -/
theorem lintegral_density_nearK_le (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) {ρ : ℝ} (hρ : 0 < ρ)
    {f : Phase d → ℝ} (hfm : AEMeasurable f volume) {X : Phase d → Pos d} (hX : Measurable X)
    {R : ℝ≥0} (hρf : (volume.withDensity fun z => ENNReal.ofReal (f z)).map X ≤ (R : ℝ≥0∞) • volume)
    (x : Pos d) :
    ∫⁻ w, ENNReal.ofReal (f w) * ENNReal.ofReal (LaneA.nearK s ρ (x - X w)) ≤
      ENNReal.ofReal (R * (LaneA.ballConst d *
        ((3 * ρ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))))) := by
  have h := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume) hfm.ennreal_ofReal
    (g := fun w => ENNReal.ofReal (LaneA.nearK s ρ (x - X w)))
    (ENNReal.measurable_ofReal.comp
      ((LaneA.measurable_nearK s ρ).comp (measurable_const.sub hX))).aemeasurable
  simp only [Pi.mul_apply] at h
  rw [← h]
  exact LaneA.lintegral_map_nearK_le hd hρ hsd hX hρf x

theorem rieszField_map_withDensity {s : ℝ} {f : Phase d → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hfm : AEMeasurable f volume) {X : Phase d → Pos d} (hX : Measurable X) (x : Pos d) :
    rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f z)).map X) x =
      ∫ w, f w • rieszForce s (x - X w) := by
  have hK : Measurable fun y : Pos d => rieszForce s (x - y) :=
    (LaneA.measurable_rieszForce s).comp (measurable_const.sub measurable_id)
  unfold rieszField
  rw [integral_map hX.aemeasurable hK.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hfm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ENNReal.toReal_ofReal (hf w)]

theorem integrable_smul_force (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {f : Phase d → ℝ} (hf : ∀ z, 0 ≤ f z) (hfi : Integrable f) {X : Phase d → Pos d}
    (hX : Measurable X) {R : ℝ≥0}
    (hρf : (volume.withDensity fun z => ENNReal.ofReal (f z)).map X ≤ (R : ℝ≥0∞) • volume)
    (x : Pos d) : Integrable fun w => f w • rieszForce s (x - X w) := by
  refine ⟨hfi.1.smul ((LaneA.measurable_rieszForce s).comp
    (measurable_const.sub hX)).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
  have h := lintegral_force_le hs one_pos hX x hf (fun w => le_rfl) hfi.aemeasurable
  have hn : ∀ w, ‖f w • rieszForce s (x - X w)‖ = f w * ‖rieszForce s (x - X w)‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (hf w)]
  simp only [hn]
  refine lt_of_le_of_lt h (ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩)
  · exact (lintegral_density_nearK_le hd hsd one_pos hfi.aemeasurable hX hρf x).trans_lt
      ENNReal.ofReal_lt_top
  · rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun z => hf z)]
    exact ENNReal.ofReal_lt_top

theorem mass_arith {s δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (R : ℝ≥0) :
    R * (LaneA.ballConst d * ((3 * δ ^ (1 / (d : ℝ))) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) +
        R * (LaneA.ballConst d *
          ((3 * δ ^ (1 / (d : ℝ))) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) +
        (δ ^ (1 / (d : ℝ))) ^ (-(s + 1)) * δ =
      massConst d s R * δ ^ (1 - (s + 1) / d) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : (3 * δ ^ (1 / (d : ℝ))) ^ ((d : ℝ) - (s + 1)) =
      3 ^ ((d : ℝ) - (s + 1)) * δ ^ (1 - (s + 1) / d) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
    congr 2
    field_simp
  have e2 : (δ ^ (1 / (d : ℝ))) ^ (-(s + 1)) * δ = δ ^ (1 - (s + 1) / d) := by
    calc (δ ^ (1 / (d : ℝ))) ^ (-(s + 1)) * δ = δ ^ (1 / (d : ℝ) * -(s + 1)) * δ ^ (1 : ℝ) := by
          rw [← Real.rpow_mul hδ.le, Real.rpow_one]
      _ = δ ^ (1 / (d : ℝ) * -(s + 1) + 1) := (Real.rpow_add hδ _ _).symm
      _ = δ ^ (1 - (s + 1) / d) := by congr 1; ring
  rw [e1, e2, massConst]
  ring

/-- X5d.1, eq:mass (l.9216-9223). Two nonnegative integrable initial densities pushed by the same
position map, each with spatial density at most `R`, and `∫ |f - F| ≤ δ`, `δ > 0`: the two Riesz
fields differ by at most `massConst d s R · δ^{1-(s+1)/d}`. -/
theorem norm_rieszField_sub_le_mass (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {f F : Phase d → ℝ} (hf : ∀ z, 0 ≤ f z) (hF : ∀ z, 0 ≤ F z) (hfi : Integrable f)
    (hFi : Integrable F) {X : Phase d → Pos d} (hX : Measurable X) {R : ℝ≥0}
    (hρf : (volume.withDensity fun z => ENNReal.ofReal (f z)).map X ≤ (R : ℝ≥0∞) • volume)
    (hρF : (volume.withDensity fun z => ENNReal.ofReal (F z)).map X ≤ (R : ℝ≥0∞) • volume)
    {δ : ℝ} (hδ : 0 < δ) (hfF : ∫ z, |f z - F z| ≤ δ) (x : Pos d) :
    ‖rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f z)).map X) x -
        rieszField s ((volume.withDensity fun z => ENNReal.ofReal (F z)).map X) x‖ ≤
      massConst d s R * δ ^ (1 - (s + 1) / d) := by
  set ρ : ℝ := δ ^ (1 / (d : ℝ)) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hδ _
  rw [rieszField_map_withDensity hf hfi.aemeasurable hX,
    rieszField_map_withDensity hF hFi.aemeasurable hX,
    ← integral_sub (integrable_smul_force hd hs hsd hf hfi hX hρf x)
      (integrable_smul_force hd hs hsd hF hFi hX hρF x)]
  have hsm : ∀ w, f w • rieszForce s (x - X w) - F w • rieszForce s (x - X w) =
      (f w - F w) • rieszForce s (x - X w) := fun w => (sub_smul _ _ _).symm
  simp only [hsm]
  have hbound : 0 ≤ massConst d s R * δ ^ (1 - (s + 1) / d) :=
    mul_nonneg (massConst_nonneg hsd R) (Real.rpow_nonneg hδ.le _)
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hbound ?_)
  have hn : ∀ w, ‖(f w - F w) • rieszForce s (x - X w)‖ =
      |f w - F w| * ‖rieszForce s (x - X w)‖ := fun w => by
    rw [norm_smul, Real.norm_eq_abs]
  simp only [hn]
  have hab : ∀ w, |f w - F w| ≤ f w + F w := fun w => by
    rw [abs_le]; constructor <;> linarith [hf w, hF w]
  have h1 := lintegral_force_le hs hρ hX x (a := fun w => |f w - F w|) (b := fun w => f w + F w)
    (fun w => abs_nonneg _) hab (hfi.add hFi).aemeasurable
  have hNm : Measurable fun w => ENNReal.ofReal (LaneA.nearK s ρ (x - X w)) :=
    ENNReal.measurable_ofReal.comp ((LaneA.measurable_nearK s ρ).comp (measurable_const.sub hX))
  have hfNm : AEMeasurable (fun w => ENNReal.ofReal (f w) *
      ENNReal.ofReal (LaneA.nearK s ρ (x - X w))) volume :=
    hfi.aemeasurable.ennreal_ofReal.mul hNm.aemeasurable
  have h2 : ∫⁻ w, ENNReal.ofReal (f w + F w) * ENNReal.ofReal (LaneA.nearK s ρ (x - X w)) =
      (∫⁻ w, ENNReal.ofReal (f w) * ENNReal.ofReal (LaneA.nearK s ρ (x - X w))) +
        ∫⁻ w, ENNReal.ofReal (F w) * ENNReal.ofReal (LaneA.nearK s ρ (x - X w)) := by
    rw [← lintegral_add_left' hfNm]
    refine lintegral_congr fun w => ?_
    rw [ENNReal.ofReal_add (hf w) (hF w), add_mul]
  have h3 : ∫⁻ w, ENNReal.ofReal |f w - F w| ≤ ENNReal.ofReal δ := by
    have hI : Integrable (fun w => |f w - F w|) volume := (hfi.sub hFi).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun w => abs_nonneg (f w - F w))]
    exact ENNReal.ofReal_le_ofReal hfF
  have hN := lintegral_density_nearK_le hd hsd hρ hfi.aemeasurable hX hρf x
  have hN' := lintegral_density_nearK_le hd hsd hρ hFi.aemeasurable hX hρF x
  have hA : 0 ≤ R * (LaneA.ballConst d *
      ((3 * ρ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) := by
    have : 0 < (d : ℝ) - (s + 1) := by linarith
    have := LaneA.ballConst_nonneg d
    positivity
  refine h1.trans ?_
  rw [h2]
  calc _ ≤ ENNReal.ofReal (R * (LaneA.ballConst d *
          ((3 * ρ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))))) +
        ENNReal.ofReal (R * (LaneA.ballConst d *
          ((3 * ρ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))))) +
        ENNReal.ofReal (ρ ^ (-(s + 1))) * ENNReal.ofReal δ :=
        add_le_add (add_le_add hN hN') (mul_le_mul_of_nonneg_left h3 zero_le)
    _ = ENNReal.ofReal (massConst d s R * δ ^ (1 - (s + 1) / d)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), ← ENNReal.ofReal_add hA hA,
          ← ENNReal.ofReal_add (add_nonneg hA hA) (mul_nonneg (Real.rpow_nonneg hρ.le _) hδ.le),
          hρdef, mass_arith hd hδ R]

end KineticRiesz.Impl.LaneE.X5d
