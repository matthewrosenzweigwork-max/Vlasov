module

public import KineticRiesz.Impl.LaneA.RieszUniqOsgood

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneA
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Two arbitrary displacements at a fixed separating radius. The far-field difference
is linear in the actual gap, rather than in the independently chosen cutoff. -/
theorem force_gap_fixed_radius {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) {a b : Pos d}
    (hab : ‖a - b‖ ≤ δ) :
    ‖rieszForce s a - rieszForce s b‖ ≤
      nearK s δ a + nearK s δ b + ((s + 3) * 2 ^ (s + 2) * (2 * δ) ^ (-(s + 2))) * ‖a - b‖ := by
  have hc : 0 ≤ (s + 3) * 2 ^ (s + 2) * (2 * δ) ^ (-(s + 2)) := by positivity
  by_cases ha : ‖a‖ ≤ 2 * δ
  · have hb : ‖b‖ ≤ 3 * δ := by
      have := norm_le_norm_add_norm_sub' b a
      linarith [norm_sub_rev b a]
    have h1 : ‖rieszForce s a‖ ≤ nearK s δ a := by
      unfold nearK
      rw [ite_eq_left (by linarith : ‖a‖ ≤ 3 * δ)]
      exact norm_rieszForce_le_rpow s a
    have h2 : ‖rieszForce s b‖ ≤ nearK s δ b := by
      unfold nearK
      rw [ite_eq_left hb]
      exact norm_rieszForce_le_rpow s b
    exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans
      (le_add_of_nonneg_right (mul_nonneg hc (norm_nonneg _)))
  · push Not at ha
    have hapos : 0 < ‖a‖ := by linarith
    have hseg : segment ℝ b a ⊆ closedBall a δ :=
      (convex_closedBall a δ).segment_subset (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hab)
        (mem_closedBall_self hδ.le)
    have hlow : ∀ c ∈ segment ℝ b a, ‖a‖ / 2 ≤ ‖c‖ := by
      intro c hcs
      have h := hseg hcs
      rw [mem_closedBall, dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' a c
      rw [norm_sub_rev] at this
      linarith
    have hne : ∀ c ∈ segment ℝ b a, c ≠ 0 := by
      intro c hcs h0
      have := hlow c hcs; rw [h0, norm_zero] at this; linarith
    have hbound : ∀ c ∈ segment ℝ b a,
        ‖fderiv ℝ (rieszForce s) c‖ ≤ (s + 3) * 2 ^ (s + 2) * ‖a‖ ^ (-(s + 2)) := by
      intro c hcs
      refine (KineticRiesz.Impl.LaneF.norm_fderiv_rieszForce_le s hs (hne c hcs)).trans ?_
      have h2 : ‖c‖ ^ (-(s + 2)) ≤ (‖a‖ / 2) ^ (-(s + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hlow c hcs) (by linarith)
      have h3 : (‖a‖ / 2) ^ (-(s + 2)) = 2 ^ (s + 2) * ‖a‖ ^ (-(s + 2)) := by
        rw [Real.div_rpow hapos.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        field_simp
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2.trans h3.le) (by linarith)
    have hmv := (convex_segment b a).norm_image_sub_le_of_norm_fderiv_le
      (fun c hcs => ((KineticRiesz.Impl.LaneF.contDiffAt_rieszForce s (hne c hcs) (n := 1)).differentiableAt
        one_ne_zero)) hbound (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
    have hFar : ‖a‖ ^ (-(s + 2)) ≤ (2 * δ) ^ (-(s + 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) ha.le (by linarith)
    calc
      _ ≤ (s + 3) * 2 ^ (s + 2) * ‖a‖ ^ (-(s + 2)) * ‖a - b‖ := hmv
      _ ≤ (s + 3) * 2 ^ (s + 2) * (2 * δ) ^ (-(s + 2)) * ‖a - b‖ := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (add_nonneg (nearK_nonneg _ _ _) (nearK_nonneg _ _ _))

/-- The norm-integral force bound for every positive splitting radius. -/
theorem force_integral_split (hd : 1 ≤ d) {s δ : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    (hδ : 0 < δ) {ρ : Measure (Pos d)} {R M : ℝ≥0} (hρ : ρ ≤ (R : ℝ≥0∞) • volume)
    (hM : ρ univ ≤ M) (x : Pos d) :
    ∫⁻ y, ENNReal.ofReal ‖rieszForce s (x - y)‖ ∂ρ ≤
      ENNReal.ofReal (R * (ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) /
        ((d : ℝ) - (s + 1)))) + (3 * δ) ^ (-(s + 1)) * M) := by
  have hA : 0 ≤ ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))) := by
    have := ballConst_nonneg d
    have : 0 < (d : ℝ) - (s + 1) := by linarith
    positivity
  have hC : 0 ≤ (3 * δ) ^ (-(s + 1)) := by positivity
  have hm : Measurable (fun y : Pos d => ENNReal.ofReal (nearK s δ (x - y))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearK s δ).comp (measurable_const.sub measurable_id))
  have hpt : ∀ y : Pos d, ‖rieszForce s y‖ ≤ nearK s δ y + (3 * δ) ^ (-(s + 1)) := by
    intro y
    unfold nearK
    split_ifs with hy
    · exact (norm_rieszForce_le_rpow s y).trans (le_add_of_nonneg_right hC)
    · exact (norm_rieszForce_le_rpow s y).trans (by
        rw [zero_add]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (not_le.mp hy).le (by linarith))
  calc
    _ ≤ ∫⁻ y, (ENNReal.ofReal (nearK s δ (x - y)) + ENNReal.ofReal ((3 * δ) ^ (-(s + 1)))) ∂ρ := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [← ENNReal.ofReal_add (nearK_nonneg _ _ _) hC]
      exact ENNReal.ofReal_le_ofReal (hpt _)
    _ = (∫⁻ y, ENNReal.ofReal (nearK s δ (x - y)) ∂ρ) +
        ENNReal.ofReal ((3 * δ) ^ (-(s + 1))) * ρ univ := by rw [lintegral_add_left hm, lintegral_const]
    _ ≤ R * (∫⁻ y : Pos d, ENNReal.ofReal (nearK s δ y)) + ENNReal.ofReal ((3 * δ) ^ (-(s + 1))) * M :=
      add_le_add (lintegral_sub_le_of_le_smul hρ (fun y => ENNReal.ofReal (nearK s δ y)) x) (by gcongr)
    _ = _ := by
      rw [lintegral_nearK hd hδ hsd, ← ENNReal.ofReal_coe_nnreal (p := R),
        ← ENNReal.ofReal_mul R.coe_nonneg, ← ENNReal.ofReal_coe_nnreal (p := M),
        ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (mul_nonneg R.coe_nonneg hA) (mul_nonneg hC M.coe_nonneg)]

theorem integrable_force_of_domination (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {ρ : Measure (Pos d)} {R M : ℝ≥0} (hρ : ρ ≤ (R : ℝ≥0∞) • volume)
    (hM : ρ univ ≤ M) (x : Pos d) :
    Integrable (fun y => rieszForce s (x - y)) ρ := by
  refine ⟨((measurable_rieszForce s).comp (measurable_const.sub measurable_id)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).2 ?_⟩
  exact (force_integral_split hd hs hsd zero_lt_one hρ hM x).trans_lt ENNReal.ofReal_lt_top

/-- The common-law force gap, for the full locally integrable range and with moving
evaluation points. This is used only for passage to the limit, not a stability estimate
above Coulomb. -/
theorem force_map_gap_fixed_radius (hd : 1 ≤ d) {s δ a : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    (hδ : 0 < δ) (ha : 0 ≤ a) (haδ : a ≤ δ)
    {R M : ℝ≥0} {μ : Measure (Phase d)} (hM : μ univ ≤ M)
    {X X' : Phase d → Pos d} (hX : Measurable X) (hX' : Measurable X')
    (hρ : μ.map X ≤ (R : ℝ≥0∞) • volume) (hρ' : μ.map X' ≤ (R : ℝ≥0∞) • volume)
    (x x' : Pos d) (hclose : ∀ z, ‖(x - X z) - (x' - X' z)‖ ≤ a) :
    ‖rieszField s (μ.map X) x - rieszField s (μ.map X') x'‖ ≤
      (2 * R * (ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))))) +
      ((s + 3) * 2 ^ (s + 2) * (2 * δ) ^ (-(s + 2))) * a * M := by
  have hu : ∀ {Y : Phase d → Pos d}, Measurable Y → μ.map Y univ ≤ M := by
    intro Y hY
    rwa [Measure.map_apply hY MeasurableSet.univ, preimage_univ]
  have hi := integrable_force_of_domination hd hs hsd hρ (hu hX) x
  have hi' := integrable_force_of_domination hd hs hsd hρ' (hu hX') x'
  have hI : Integrable (fun z => rieszForce s (x - X z)) μ :=
    (integrable_map_measure hi.aestronglyMeasurable hX.aemeasurable).1 hi
  have hI' : Integrable (fun z => rieszForce s (x' - X' z)) μ :=
    (integrable_map_measure hi'.aestronglyMeasurable hX'.aemeasurable).1 hi'
  rw [rieszField_map_eq hX x hi, rieszField_map_eq hX' x' hi', ← integral_sub hI hI']
  set N : ℝ := R * (ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) with hN
  set C := ((s + 3) * 2 ^ (s + 2) * (2 * δ) ^ (-(s + 2))) * a with hC
  have hN0 : 0 ≤ N := by
    have := ballConst_nonneg d
    have : 0 < (d : ℝ) - (s + 1) := by linarith
    rw [hN]
    positivity
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hm : Measurable (fun z : Phase d => ENNReal.ofReal (nearK s δ (x - X z))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearK s δ).comp (measurable_const.sub hX))
  have hm' : Measurable (fun z : Phase d => ENNReal.ofReal (nearK s δ (x' - X' z))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearK s δ).comp (measurable_const.sub hX'))
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by
    have hx : 2 * R * (ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) =
        N + N := by rw [hN]; ring
    rw [hx]
    positivity) ?_)
  have hp (z : Phase d) : ‖rieszForce s (x - X z) - rieszForce s (x' - X' z)‖ ≤
      nearK s δ (x - X z) + nearK s δ (x' - X' z) + C := by
    refine (force_gap_fixed_radius hs hδ ((hclose z).trans haδ)).trans ?_
    rw [hC]
    gcongr
    exact hclose z
  calc
    _ ≤ ∫⁻ z, (ENNReal.ofReal (nearK s δ (x - X z)) +
        ENNReal.ofReal (nearK s δ (x' - X' z)) + ENNReal.ofReal C) ∂μ := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_add (nearK_nonneg _ _ _) (nearK_nonneg _ _ _),
        ← ENNReal.ofReal_add (add_nonneg (nearK_nonneg _ _ _) (nearK_nonneg _ _ _)) hC0]
      exact ENNReal.ofReal_le_ofReal (hp z)
    _ = (∫⁻ z, ENNReal.ofReal (nearK s δ (x - X z)) ∂μ) +
        (∫⁻ z, ENNReal.ofReal (nearK s δ (x' - X' z)) ∂μ) + ENNReal.ofReal C * μ univ := by
      have hmAB : Measurable (fun z : Phase d => ENNReal.ofReal (nearK s δ (x - X z)) +
          ENNReal.ofReal (nearK s δ (x' - X' z))) := hm.add hm'
      rw [lintegral_add_left hmAB, lintegral_add_left hm, lintegral_const]
    _ ≤ ENNReal.ofReal N + ENNReal.ofReal N + ENNReal.ofReal C * M :=
      add_le_add (add_le_add (lintegral_map_nearK_le hd hδ hsd hX hρ x)
        (lintegral_map_nearK_le hd hδ hsd hX' hρ' x')) (by gcongr)
    _ = _ := by
      rw [← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_mul hC0,
        ← ENNReal.ofReal_add hN0 hN0, ← ENNReal.ofReal_add (add_nonneg hN0 hN0) (mul_nonneg hC0 M.coe_nonneg)]
      congr 1
      rw [hN, hC]
      ring

end KineticRiesz.Impl.LaneF.ContinuumUltra
