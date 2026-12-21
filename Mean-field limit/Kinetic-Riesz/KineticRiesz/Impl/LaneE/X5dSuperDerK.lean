module

public import KineticRiesz.Impl.LaneA.RieszUniqOsgood
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# th:main approximation chain, X5d.7 (part K): kernel estimates for eq:superder (source l.9321-9328)

eq:superder splits the kernel at a radius `r ∈ (0,1)`. The inner part uses eq:lipV. For the outer part
`K_r = K · 1_{|·| > r}`, this file proves a pointwise bound on the difference of two values at points
`h`-close (`4h ≤ r`). There is a gradient part `c h |a|^{-(s+2)} 1_{|a| > r/2}`, which is integrable
above Coulomb (`s + 2 > d`). There is also an annulus part `(r/2)^{-(s+1)} 1_{r-h < |a| ≤ r+h}`, whose
integral is `O_r(h)`. Both integrals are computed here.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The kernel outside the closed ball of radius `r`. -/
noncomputable def cutR (s r : ℝ) (y : Pos d) : Pos d := if r < ‖y‖ then rieszForce s y else 0

/-- Gradient-size tail `|y|^{-(s+2)}` outside radius `r/2`. -/
noncomputable def tailK (s r : ℝ) (y : Pos d) : ℝ := if r / 2 < ‖y‖ then ‖y‖ ^ (-(s + 2)) else 0

/-- Annulus term `(r/2)^{-(s+1)} 1_{r-h < |y| ≤ r+h}`. -/
noncomputable def annK (s r h : ℝ) (y : Pos d) : ℝ :=
  if r - h < ‖y‖ ∧ ‖y‖ ≤ r + h then (r / 2) ^ (-(s + 1)) else 0

theorem tailK_nonneg (s r : ℝ) (y : Pos d) : 0 ≤ tailK s r y := by
  unfold tailK; split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

theorem annK_nonneg {s r : ℝ} (hr : 0 ≤ r) (h : ℝ) (y : Pos d) : 0 ≤ annK s r h y := by
  unfold annK; split_ifs
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

theorem norm_rieszForce_le_half {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) {y : Pos d}
    (hy : r / 2 ≤ ‖y‖) : ‖rieszForce s y‖ ≤ (r / 2) ^ (-(s + 1)) :=
  (LaneA.norm_rieszForce_le_rpow s y).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith))

/-- Pointwise bound for the outer kernel at `h`-close points, `4h ≤ r`. -/
theorem norm_cutR_sub_le {s r h : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hh : 0 < h) (hhr : 4 * h ≤ r)
    {a b : Pos d} (hab : ‖a - b‖ ≤ h) :
    ‖cutR s r a - cutR s r b‖ ≤ (s + 3) * 2 ^ (s + 2) * h * tailK s r a + annK s r h a := by
  have hc : 0 ≤ (s + 3) * 2 ^ (s + 2) * h * tailK s r a :=
    mul_nonneg (by positivity) (tailK_nonneg _ _ _)
  have hA := annK_nonneg (s := s) hr.le h a
  have hba : ‖b‖ ≤ ‖a‖ + h := by
    have := norm_le_norm_add_norm_sub' b a; rw [norm_sub_rev] at hab; linarith
  have hab' : ‖a‖ ≤ ‖b‖ + h := by
    have := norm_le_norm_add_norm_sub' a b; linarith
  unfold cutR
  by_cases ha : r < ‖a‖ <;> by_cases hb : r < ‖b‖
  · rw [ite_eq_left ha, ite_eq_left hb]
    have h1 := LaneA.rieszForce_sub_le hs hh hab
    have hna : LaneA.nearK s h a = 0 := by unfold LaneA.nearK; rw [ite_eq_right (by linarith)]
    have hnb : LaneA.nearK s h b = 0 := by unfold LaneA.nearK; rw [ite_eq_right (by linarith)]
    have hfa : LaneA.farK s h a = tailK s r a := by
      unfold LaneA.farK tailK; rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
    rw [hna, hnb, hfa, zero_add, zero_add] at h1
    linarith
  · rw [ite_eq_left ha, ite_eq_right hb, sub_zero]
    have hann : annK s r h a = (r / 2) ^ (-(s + 1)) := by
      unfold annK; rw [ite_eq_left ⟨by linarith, by linarith⟩]
    rw [hann]
    have := norm_rieszForce_le_half hs hr (y := a) (by linarith)
    linarith
  · rw [ite_eq_right ha, ite_eq_left hb, zero_sub, norm_neg]
    have hann : annK s r h a = (r / 2) ^ (-(s + 1)) := by
      unfold annK; rw [ite_eq_left ⟨by linarith, by linarith⟩]
    rw [hann]
    have := norm_rieszForce_le_half hs hr (y := b) (by linarith)
    linarith
  · rw [ite_eq_right ha, ite_eq_right hb, sub_zero, norm_zero]
    linarith

theorem measurable_tailK (s r : ℝ) : Measurable (tailK (d := d) s r) := by
  unfold tailK
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (measurable_norm.pow_const _) measurable_const

theorem measurable_annK (s r h : ℝ) : Measurable (annK (d := d) s r h) := by
  unfold annK
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)) measurable_const measurable_const

/-- Radial tail integral, `β > d`. -/
theorem radial_tail (hd : 1 ≤ d) {b β : ℝ} (hb : 0 < b) (hβ : (d : ℝ) < β) :
    IntegrableOn (fun y : ℝ => y ^ (d - 1) * (if b < y then y ^ (-β) else 0)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * (if b < y then y ^ (-β) else 0) =
      b ^ ((d : ℝ) - β) / (β - d) := by
  have heq : EqOn (fun y : ℝ => y ^ (d - 1) * (if b < y then y ^ (-β) else 0))
      ((Ioi b).indicator (fun y : ℝ => y ^ ((d : ℝ) - 1 - β))) (Ioi 0) := by
    intro y hy
    simp only [mem_Ioi] at hy
    by_cases hyb : b < y
    · beta_reduce
      rw [indicator_of_mem (mem_Ioi.2 hyb), ite_eq_left hyb, ← Real.rpow_natCast,
        ← Real.rpow_add hy, Nat.cast_sub hd, Nat.cast_one]
      ring_nf
    · beta_reduce
      rw [indicator_of_notMem (by simpa using hyb), ite_eq_right hyb, mul_zero]
  have ha : (d : ℝ) - 1 - β < -1 := by linarith
  have hI : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 - β)) (Ioi b) :=
    integrableOn_Ioi_rpow_of_lt ha hb
  have hIoi : Ioi (0 : ℝ) ∩ Ioi b = Ioi b := inter_eq_right.2 (Ioi_subset_Ioi hb.le)
  constructor
  · rw [integrableOn_congr_fun heq measurableSet_Ioi]
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    show Integrable _ ((volume.restrict _).restrict _)
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, hIoi]
    exact hI
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi, hIoi,
      integral_Ioi_rpow_of_lt ha hb]
    have : (d : ℝ) - 1 - β + 1 = (d : ℝ) - β := by ring
    rw [this, neg_div, ← div_neg, neg_sub]

/-- `∫ tailK = d |B₁| (r/2)^{d-(s+2)} / ((s+2) - d)` above Coulomb. -/
theorem lintegral_tailK (hd : 1 ≤ d) {s r : ℝ} (hr : 0 < r) (hsd : (d : ℝ) < s + 2) :
    ∫⁻ y : Pos d, ENNReal.ofReal (tailK s r y) =
      ENNReal.ofReal (LaneA.ballConst d * ((r / 2) ^ ((d : ℝ) - (s + 2)) / ((s + 2) - d))) := by
  obtain ⟨hI, hv⟩ := radial_tail hd (b := r / 2) (β := s + 2) (by positivity) hsd
  have hrad := LaneA.lintegral_radial hd (fun y => if r / 2 < y then y ^ (-(s + 2)) else 0)
    (fun y hy => by split_ifs <;> first | exact Real.rpow_nonneg hy _ | exact le_rfl) hI
  have hfun : (fun y : Pos d => ENNReal.ofReal (tailK s r y)) =
      fun y => ENNReal.ofReal ((fun y : ℝ => if r / 2 < y then y ^ (-(s + 2)) else 0) ‖y‖) := by
    funext y; unfold tailK; rfl
  rw [hfun, hrad, hv, LaneA.ballConst]

/-- `∫ annK ≤ (r/2)^{-(s+1)} d |B₁| (2r)^{d-1} (2h)` for `0 < h`, `2h ≤ r`. -/
theorem lintegral_annK_le (hd : 1 ≤ d) {s r h : ℝ} (hh : 0 < h) (hhr : 2 * h ≤ r) :
    ∫⁻ y : Pos d, ENNReal.ofReal (annK s r h y) ≤
      ENNReal.ofReal ((r / 2) ^ (-(s + 1)) *
        (LaneA.ballConst d * ((2 * r) ^ (d - 1) * (2 * h)))) := by
  have hr : 0 < r := by linarith
  set A := (r / 2) ^ (-(s + 1)) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  set f : ℝ → ℝ := fun y => if r - h < y ∧ y ≤ r + h then A else 0 with hf
  have heq : EqOn (fun y : ℝ => y ^ (d - 1) * f y)
      ((Ioc (r - h) (r + h)).indicator (fun y : ℝ => A * y ^ (d - 1))) (Ioi 0) := by
    intro y _
    by_cases hy : r - h < y ∧ y ≤ r + h
    · simp only [hf, indicator_of_mem (mem_Ioc.2 hy), ite_eq_left hy]; ring
    · have hn : y ∉ Ioc (r - h) (r + h) := fun h' => hy (mem_Ioc.1 h')
      simp only [hf, indicator_of_notMem hn, ite_eq_right hy, mul_zero]
  have hpos : (0 : ℝ) < r - h := by linarith
  have hIoc : Ioi (0 : ℝ) ∩ Ioc (r - h) (r + h) = Ioc (r - h) (r + h) :=
    inter_eq_right.2 (fun y hy => hpos.trans hy.1)
  have hI : IntegrableOn (fun y : ℝ => A * y ^ (d - 1)) (Ioc (r - h) (r + h)) :=
    ((continuous_const.mul (continuous_pow (d - 1))).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0) := by
    rw [integrableOn_congr_fun heq measurableSet_Ioi]
    refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
    show Integrable _ ((volume.restrict _).restrict _)
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_comm, hIoc]
    exact hI
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y = ∫ y in (r - h)..(r + h), A * y ^ (d - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc, hIoc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hbd : ∫ y in (r - h)..(r + h), A * y ^ (d - 1) ≤ A * ((2 * r) ^ (d - 1) * (2 * h)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := r - h) (b := r + h)
      (C := A * (2 * r) ^ (d - 1)) (f := fun y : ℝ => A * y ^ (d - 1)) (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA0, abs_pow, abs_of_pos (hpos.trans hy.1)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hpos.trans hy.1).le (by linarith [hy.2]) _) hA0)
    rw [show (r + h) - (r - h) = 2 * h by ring, abs_of_pos (by linarith)] at h1
    calc _ ≤ _ := le_abs_self _
      _ = ‖∫ y in (r - h)..(r + h), A * y ^ (d - 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ A * (2 * r) ^ (d - 1) * (2 * h) := h1
      _ = _ := by ring
  have hrad := LaneA.lintegral_radial hd f (fun y _ => by simp only [hf]; split_ifs <;> linarith) hint
  have hfun : (fun y : Pos d => ENNReal.ofReal (annK s r h y)) =
      fun y => ENNReal.ofReal (f ‖y‖) := by funext y; unfold annK; rfl
  rw [hfun, hrad, hval]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb0 : 0 ≤ (d : ℝ) * volume.real (ball (0 : Pos d) 1) := by positivity
  calc (d : ℝ) * volume.real (ball (0 : Pos d) 1) * ∫ y in (r - h)..(r + h), A * y ^ (d - 1)
      ≤ (d : ℝ) * volume.real (ball (0 : Pos d) 1) * (A * ((2 * r) ^ (d - 1) * (2 * h))) :=
        mul_le_mul_of_nonneg_left hbd hb0
    _ = _ := by rw [LaneA.ballConst]; ring

end KineticRiesz.Impl.LaneE.X5d
