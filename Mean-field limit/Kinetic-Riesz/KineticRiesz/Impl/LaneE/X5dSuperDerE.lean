module

public import KineticRiesz.Impl.LaneE.X5dConvForm
public import KineticRiesz.Impl.LaneE.X5dSuperDerK

/-!
# th:main approximation chain, X5d.7 (part G): sharp-cut Lipschitz estimate in convolution form (PRD-51)

For `σ : Pos d → ℝ` integrable, bounded by `S` and `Λ`-Lipschitz at unit scale, put
`G x = ∫ σ (x - w) • K w dw`. Above Coulomb (`d < s + 2`), for `r > 0` and `4‖x - x'‖ ≤ r`:
`‖G x - G x'‖ ≤ (Λ · innerC d s r + S · outerC d s r) ‖x - x'‖`. The kernel is cut sharply at `r`:
the inner part uses the Lipschitz bound in `w`-coordinates, and the outer part `cutR` is moved to
`y = x - w` coordinates and bounded by `norm_cutR_sub_le`. If also `‖G‖ ≤ Q`, then at unit scale
(`‖x - x'‖ ≤ 1`) the constant is `Λ · innerC + S · outerC + 8Q/r`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The kernel inside the closed ball of radius `r`. -/
noncomputable def kerIn (s r : ℝ) (y : Pos d) : Pos d := if ‖y‖ ≤ r then rieszForce s y else 0

/-- Inner constant `∫_{|w| ≤ r} |w|^{-(s+1)} dw`. -/
noncomputable def innerC (d : ℕ) (s r : ℝ) : ℝ :=
  LaneA.ballConst d * (r ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))

/-- Outer constant (tail gradient part plus annulus part, per unit `h`). -/
noncomputable def outerC (d : ℕ) (s r : ℝ) : ℝ :=
  (s + 3) * 2 ^ (s + 2) * (LaneA.ballConst d * ((r / 2) ^ ((d : ℝ) - (s + 2)) / ((s + 2) - d))) +
    (r / 2) ^ (-(s + 1)) * (LaneA.ballConst d * ((2 * r) ^ (d - 1) * 2))

theorem innerC_nonneg {s : ℝ} (hsd : s + 1 < d) {r : ℝ} (hr : 0 < r) : 0 ≤ innerC d s r := by
  have h1 : 0 < (d : ℝ) - (s + 1) := by linarith
  have := LaneA.ballConst_nonneg d
  unfold innerC; positivity

theorem outerC_nonneg {s : ℝ} (hs : 0 ≤ s) (hsd2 : (d : ℝ) < s + 2) {r : ℝ} (hr : 0 < r) :
    0 ≤ outerC d s r := by
  have h1 : 0 < (s + 2) - (d : ℝ) := by linarith
  have := LaneA.ballConst_nonneg d
  unfold outerC; positivity

theorem rieszForce_eq_kerIn_add_cutR (s r : ℝ) (y : Pos d) :
    rieszForce s y = kerIn s r y + cutR s r y := by
  unfold kerIn cutR
  by_cases h : ‖y‖ ≤ r
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (not_le.1 h), zero_add]

theorem measurable_kerIn (s r : ℝ) : Measurable (kerIn (d := d) s r) := by
  unfold kerIn
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (LaneA.measurable_rieszForce s) measurable_const

theorem measurable_cutR (s r : ℝ) : Measurable (cutR (d := d) s r) := by
  unfold cutR
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (LaneA.measurable_rieszForce s) measurable_const

theorem norm_kerIn_le {s r : ℝ} (y : Pos d) : ‖kerIn s r y‖ ≤ LaneA.nearK s (r / 3) y := by
  unfold kerIn LaneA.nearK
  rw [show 3 * (r / 3) = r by ring]
  split_ifs
  · exact LaneA.norm_rieszForce_le_rpow s y
  · rw [norm_zero]

theorem norm_cutR_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (y : Pos d) :
    ‖cutR s r y‖ ≤ r ^ (-(s + 1)) := by
  unfold cutR
  split_ifs with h
  · exact (LaneA.norm_rieszForce_le_rpow s y).trans
      (Real.rpow_le_rpow_of_nonpos hr h.le (by linarith))
  · rw [norm_zero]; exact Real.rpow_nonneg hr.le _

theorem integrable_kerIn_part (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) {σ : Pos d → ℝ}
    (hσi : Integrable σ) {S : ℝ} (hσS : ∀ y, |σ y| ≤ S) {r : ℝ} (hr : 0 < r) (x : Pos d) :
    Integrable (fun w => σ (x - w) • kerIn s r w) := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  have hρx : Integrable (fun w => σ (x - w)) := hσi.comp_sub_left x
  refine ((integrable_nearK hd (s := s) (r := r / 3) (by positivity) hsd).const_mul S).mono'
    (hρx.aestronglyMeasurable.smul (measurable_kerIn s r).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hσS _) (norm_kerIn_le w) (norm_nonneg _)
    ((abs_nonneg _).trans (hσS (x - w)))

theorem integrable_cutR_part {s : ℝ} (hs : 0 ≤ s) {σ : Pos d → ℝ} (hσi : Integrable σ) {r : ℝ}
    (hr : 0 < r) (x : Pos d) : Integrable (fun w => σ (x - w) • cutR s r w) := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  have hρx : Integrable (fun w => σ (x - w)) := hσi.comp_sub_left x
  refine (hρx.abs.const_mul (r ^ (-(s + 1)))).mono'
    (hρx.aestronglyMeasurable.smul (measurable_cutR s r).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_cutR_le hs hr w) (abs_nonneg _)

theorem integrable_cutR_part' {s : ℝ} (hs : 0 ≤ s) {σ : Pos d → ℝ} (hσi : Integrable σ) {r : ℝ}
    (hr : 0 < r) (x : Pos d) : Integrable (fun y => σ y • cutR s r (x - y)) := by
  refine (hσi.abs.const_mul (r ^ (-(s + 1)))).mono'
    (hσi.aestronglyMeasurable.smul
      ((measurable_cutR s r).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_cutR_le hs hr _) (abs_nonneg _)

/-- The outer part in `y = x - w` coordinates. -/
theorem integral_cutR_part_eq {s r : ℝ} (σ : Pos d → ℝ) (x : Pos d) :
    ∫ w, σ (x - w) • cutR s r w = ∫ y, σ y • cutR s r (x - y) := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  rw [← integral_sub_left_eq_self (fun w => σ (x - w) • cutR s r w) volume x]
  simp only [sub_sub_cancel]

/-- Splitting the convolution at radius `r`. -/
theorem conv_split (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {σ : Pos d → ℝ}
    (hσi : Integrable σ) {S : ℝ} (hσS : ∀ y, |σ y| ≤ S) {r : ℝ} (hr : 0 < r) (z : Pos d) :
    ∫ w, σ (z - w) • rieszForce s w =
      (∫ w, σ (z - w) • kerIn s r w) + ∫ y, σ y • cutR s r (z - y) := by
  rw [← integral_cutR_part_eq, ← integral_add (integrable_kerIn_part hd hsd hσi hσS hr z)
    (integrable_cutR_part hs hσi hr z)]
  congr 1; funext w; rw [rieszForce_eq_kerIn_add_cutR s r w, smul_add]

/-- Inner part. -/
theorem norm_kerIn_part_sub_le (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) {σ : Pos d → ℝ}
    (hσi : Integrable σ) {S : ℝ} (hσS : ∀ y, |σ y| ≤ S) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |σ y - σ y'| ≤ Λ * ‖y - y'‖)
    {r : ℝ} (hr : 0 < r) {x x' : Pos d} (hxx : ‖x - x'‖ ≤ 1) :
    ‖(∫ w, σ (x - w) • kerIn s r w) - ∫ w, σ (x' - w) • kerIn s r w‖ ≤
      Λ * innerC d s r * ‖x - x'‖ := by
  have hI := innerC_nonneg hsd hr
  rw [← integral_sub (integrable_kerIn_part hd hsd hσi hσS hr x)
    (integrable_kerIn_part hd hsd hσi hσS hr x')]
  simp only [← sub_smul]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have hxw : ∀ w : Pos d, ‖(x - w) - (x' - w)‖ = ‖x - x'‖ := fun w => by
    rw [sub_sub_sub_cancel_right]
  calc ∫⁻ w, ENNReal.ofReal ‖(σ (x - w) - σ (x' - w)) • kerIn s r w‖
      ≤ ∫⁻ w, ENNReal.ofReal (Λ * ‖x - x'‖) * ENNReal.ofReal (LaneA.nearK s (r / 3) w) :=
        lintegral_mono fun w => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_smul, Real.norm_eq_abs]
          have h1 := hlip (x - w) (x' - w) (by rw [hxw]; exact hxx)
          rw [hxw] at h1
          exact mul_le_mul h1 (norm_kerIn_le w) (norm_nonneg _) (by positivity)
    _ = ENNReal.ofReal (Λ * ‖x - x'‖) * ∫⁻ w, ENNReal.ofReal (LaneA.nearK s (r / 3) w) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (LaneA.measurable_nearK s _))
    _ = ENNReal.ofReal (Λ * innerC d s r * ‖x - x'‖) := by
        rw [LaneA.lintegral_nearK hd (by positivity) hsd, ← ENNReal.ofReal_mul (by positivity),
          show 3 * (r / 3) = r by ring, innerC]
        congr 1; ring

/-- Outer part (sharp cut), `4‖x - x'‖ ≤ r`. -/
theorem norm_cutR_part_sub_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd2 : (d : ℝ) < s + 2)
    {σ : Pos d → ℝ} (hσi : Integrable σ) {S : ℝ} (hσS : ∀ y, |σ y| ≤ S)
    {r : ℝ} (hr : 0 < r) {x x' : Pos d} (h4 : 4 * ‖x - x'‖ ≤ r) :
    ‖(∫ y, σ y • cutR s r (x - y)) - ∫ y, σ y • cutR s r (x' - y)‖ ≤
      S * outerC d s r * ‖x - x'‖ := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hσS 0)
  have hO := outerC_nonneg hs hsd2 hr
  rcases (norm_nonneg (x - x')).eq_or_lt with h0 | hh
  · have : x = x' := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    subst this; simp
  set h := ‖x - x'‖ with hdef
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  rw [← integral_sub (integrable_cutR_part' hs hσi hr x) (integrable_cutR_part' hs hσi hr x')]
  simp only [← smul_sub]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  set c := (s + 3) * 2 ^ (s + 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hxy : ∀ y : Pos d, ‖(x - y) - (x' - y)‖ ≤ h := fun y => by
    rw [sub_sub_sub_cancel_right]
  have hm1 : Measurable fun y : Pos d =>
      ENNReal.ofReal (S * c * h) * ENNReal.ofReal (tailK s r (x - y)) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_tailK s r).comp (measurable_const.sub measurable_id))).const_mul _
  calc ∫⁻ y, ENNReal.ofReal ‖σ y • (cutR s r (x - y) - cutR s r (x' - y))‖
      ≤ ∫⁻ y, (ENNReal.ofReal (S * c * h) * ENNReal.ofReal (tailK s r (x - y)) +
          ENNReal.ofReal S * ENNReal.ofReal (annK s r h (x - y))) :=
        lintegral_mono fun y => by
          have hT := tailK_nonneg s r (x - y)
          have hA := annK_nonneg (s := s) hr.le h (x - y)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hS0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_smul, Real.norm_eq_abs]
          have h1 := norm_cutR_sub_le hs hr hh h4 (hxy y)
          calc |σ y| * ‖cutR s r (x - y) - cutR s r (x' - y)‖
              ≤ S * (c * h * tailK s r (x - y) + annK s r h (x - y)) :=
                mul_le_mul (hσS y) h1 (norm_nonneg _) hS0
            _ = _ := by ring
    _ = ENNReal.ofReal (S * c * h) * (∫⁻ y, ENNReal.ofReal (tailK s r (x - y))) +
          ENNReal.ofReal S * ∫⁻ y, ENNReal.ofReal (annK s r h (x - y)) := by
        have hm2 : Measurable fun y : Pos d => ENNReal.ofReal (tailK s r (x - y)) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_tailK s r).comp (measurable_const.sub measurable_id))
        have hm3 : Measurable fun y : Pos d => ENNReal.ofReal (annK s r h (x - y)) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_annK s r h).comp (measurable_const.sub measurable_id))
        rw [lintegral_add_left hm1, lintegral_const_mul _ hm2, lintegral_const_mul _ hm3]
    _ = ENNReal.ofReal (S * c * h) * (∫⁻ y, ENNReal.ofReal (tailK s r y)) +
          ENNReal.ofReal S * ∫⁻ y, ENNReal.ofReal (annK s r h y) := by
        rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (tailK s r y)) x,
          lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (annK s r h y)) x]
    _ ≤ ENNReal.ofReal (S * c * h) *
          ENNReal.ofReal (LaneA.ballConst d * ((r / 2) ^ ((d : ℝ) - (s + 2)) / ((s + 2) - d))) +
        ENNReal.ofReal S * ENNReal.ofReal ((r / 2) ^ (-(s + 1)) *
          (LaneA.ballConst d * ((2 * r) ^ (d - 1) * (2 * h)))) := by
        rw [lintegral_tailK hd hr hsd2]
        gcongr
        exact lintegral_annK_le hd hh (by linarith)
    _ = ENNReal.ofReal (S * outerC d s r * h) := by
        have hb := LaneA.ballConst_nonneg d
        have h1 : 0 < (s + 2) - (d : ℝ) := by linarith
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hS0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; unfold outerC; ring

/-- X5d.7 part G: sharp-cut estimate for `4‖x - x'‖ ≤ r`. -/
theorem norm_conv_sub_le_of_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    (hsd2 : (d : ℝ) < s + 2) {σ : Pos d → ℝ} (hσi : Integrable σ) {S : ℝ} (hσS : ∀ y, |σ y| ≤ S)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlip : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |σ y - σ y'| ≤ Λ * ‖y - y'‖)
    {r : ℝ} (hr : 0 < r) {x x' : Pos d} (hxx : ‖x - x'‖ ≤ 1) (h4 : 4 * ‖x - x'‖ ≤ r) :
    ‖(∫ w, σ (x - w) • rieszForce s w) - ∫ w, σ (x' - w) • rieszForce s w‖ ≤
      (Λ * innerC d s r + S * outerC d s r) * ‖x - x'‖ := by
  rw [conv_split hd hs hsd hσi hσS hr x, conv_split hd hs hsd hσi hσS hr x', add_sub_add_comm]
  have h1 := norm_kerIn_part_sub_le hd hsd hσi hσS hΛ hlip hr hxx
  have h2 := norm_cutR_part_sub_le hd hs hsd2 hσi hσS hr h4
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Λ * innerC d s r * ‖x - x'‖ + S * outerC d s r * ‖x - x'‖ := add_le_add h1 h2
    _ = _ := by ring

/-- X5d.7 part G, unit scale: with `‖G‖ ≤ Q`, for `‖x - x'‖ ≤ 1`. -/
theorem norm_conv_sub_le_unit (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    (hsd2 : (d : ℝ) < s + 2) {σ : Pos d → ℝ} (hσi : Integrable σ) {S : ℝ} (hσS : ∀ y, |σ y| ≤ S)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlip : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |σ y - σ y'| ≤ Λ * ‖y - y'‖)
    {Q : ℝ} (hQ : ∀ z : Pos d, ‖∫ w, σ (z - w) • rieszForce s w‖ ≤ Q)
    {r : ℝ} (hr : 0 < r) {x x' : Pos d} (hxx : ‖x - x'‖ ≤ 1) :
    ‖(∫ w, σ (x - w) • rieszForce s w) - ∫ w, σ (x' - w) • rieszForce s w‖ ≤
      (Λ * innerC d s r + S * outerC d s r + 8 * Q / r) * ‖x - x'‖ := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hσS 0)
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  have hI := innerC_nonneg hsd hr
  have hO := outerC_nonneg hs hsd2 hr
  have hA : 0 ≤ (Λ * innerC d s r + S * outerC d s r) * ‖x - x'‖ := by positivity
  have hB : 0 ≤ 8 * Q / r * ‖x - x'‖ := by positivity
  rw [add_mul]
  by_cases h4 : 4 * ‖x - x'‖ ≤ r
  · linarith [norm_conv_sub_le_of_le hd hs hsd hsd2 hσi hσS hΛ hlip hr hxx h4]
  · have h4' : r < 4 * ‖x - x'‖ := not_le.1 h4
    have h2Q : 2 * Q ≤ 8 * Q / r * ‖x - x'‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith
    calc _ ≤ ‖∫ w, σ (x - w) • rieszForce s w‖ + ‖∫ w, σ (x' - w) • rieszForce s w‖ :=
          norm_sub_le _ _
      _ ≤ Q + Q := add_le_add (hQ x) (hQ x')
      _ ≤ _ := by linarith

end KineticRiesz.Impl.LaneE.X5d
