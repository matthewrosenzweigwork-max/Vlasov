module

public import KineticRiesz.Frozen.Shared.IsRieszCharSol
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Impl.LaneF.GridJ
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A: Osgood uniqueness for the rough Riesz class, regime `s ≤ d - 2` (l.9242-9262, l.9388-9398)

Kernel estimates: for `‖a - b‖ ≤ δ`,
`‖K a - K b‖ ≤ near_δ(a) + near_δ(b) + c δ far_δ(a)` (near: `|y|^{-(s+1)}` on `|y| ≤ 3δ`;
far: `|y|^{-(s+2)}` on `|y| > 2δ`), and the radial integrals giving the modulus
`ω(r) = r (1 - log r)` on `(0,1)`.

`norm_rieszForce` / `norm_fderiv_rieszForce_le` are reused from the staged Lane F module
`KineticRiesz.Impl.LaneF.GridJ` (provenance recorded in `Workers/A/DECLARATIONS.lean.txt`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-! ### 1. Pointwise kernel estimates -/

theorem norm_rieszForce_le_rpow {d : ℕ} (s : ℝ) (y : Pos d) :
    ‖rieszForce s y‖ ≤ ‖y‖ ^ (-(s + 1)) := by
  by_cases hy : y = 0
  · subst hy; simp [rieszForce]; exact Real.rpow_nonneg le_rfl _
  · exact (KineticRiesz.Impl.LaneF.norm_rieszForce s hy).le

/-- Near part of the kernel at scale `δ`. -/
@[expose] noncomputable def nearK {d : ℕ} (s δ : ℝ) (y : Pos d) : ℝ :=
  if ‖y‖ ≤ 3 * δ then ‖y‖ ^ (-(s + 1)) else 0

/-- Far part (gradient size) of the kernel at scale `δ`. -/
@[expose] noncomputable def farK {d : ℕ} (s δ : ℝ) (y : Pos d) : ℝ :=
  if 2 * δ < ‖y‖ then ‖y‖ ^ (-(s + 2)) else 0

theorem nearK_nonneg {d : ℕ} (s δ : ℝ) (y : Pos d) : 0 ≤ nearK s δ y := by
  unfold nearK; split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

theorem farK_nonneg {d : ℕ} (s δ : ℝ) (y : Pos d) : 0 ≤ farK s δ y := by
  unfold farK; split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

theorem rieszForce_sub_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) {a b : Pos d}
    (hab : ‖a - b‖ ≤ δ) :
    ‖rieszForce s a - rieszForce s b‖ ≤
      nearK s δ a + nearK s δ b + (s + 3) * 2 ^ (s + 2) * δ * farK s δ a := by
  have hc : 0 ≤ (s + 3) * 2 ^ (s + 2) * δ * farK s δ a :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hδ.le) (farK_nonneg _ _ _)
  by_cases ha : ‖a‖ ≤ 2 * δ
  · have hb : ‖b‖ ≤ 3 * δ := by
      have := norm_le_norm_add_norm_sub' b a
      rw [norm_sub_rev] at hab; linarith [norm_sub_rev a b]
    have h1 : ‖rieszForce s a‖ ≤ nearK s δ a := by
      unfold nearK; rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith))]; exact norm_rieszForce_le_rpow s a
    have h2 : ‖rieszForce s b‖ ≤ nearK s δ b := by
      unfold nearK; rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]; exact norm_rieszForce_le_rpow s b
    calc ‖rieszForce s a - rieszForce s b‖ ≤ ‖rieszForce s a‖ + ‖rieszForce s b‖ :=
          norm_sub_le _ _
      _ ≤ nearK s δ a + nearK s δ b := add_le_add h1 h2
      _ ≤ _ := le_add_of_nonneg_right hc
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
    have hfar : farK s δ a = ‖a‖ ^ (-(s + 2)) := by unfold farK; rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    calc ‖rieszForce s a - rieszForce s b‖ ≤ (s + 3) * 2 ^ (s + 2) * ‖a‖ ^ (-(s + 2)) * ‖a - b‖ :=
          hmv
      _ ≤ (s + 3) * 2 ^ (s + 2) * ‖a‖ ^ (-(s + 2)) * δ :=
          mul_le_mul_of_nonneg_left hab (by positivity)
      _ = (s + 3) * 2 ^ (s + 2) * δ * farK s δ a := by rw [hfar]; ring
      _ ≤ _ := le_add_of_nonneg_left (add_nonneg (nearK_nonneg _ _ _) (nearK_nonneg _ _ _))

/-! ### 2. Radial integrals -/

theorem lintegral_radial {d : ℕ} (hd : 1 ≤ d) (f : ℝ → ℝ) (hf : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0)) :
    ∫⁻ x : Pos d, ENNReal.ofReal (f ‖x‖) =
      ENNReal.ofReal (d * volume.real (ball (0 : Pos d) 1) * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y) := by
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hI : Integrable (fun x : Pos d => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume]
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hint
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => hf _ (norm_nonneg x)),
    integral_fun_norm_addHaar volume]
  simp [smul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem radial_near {d : ℕ} (hd : 1 ≤ d) {b β : ℝ} (hb : 0 < b) (hβ : β < d) :
    IntegrableOn (fun y : ℝ => y ^ (d - 1) * (if y ≤ b then y ^ (-β) else 0)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * (if y ≤ b then y ^ (-β) else 0) =
      b ^ ((d : ℝ) - β) / ((d : ℝ) - β) := by
  have heq : EqOn (fun y : ℝ => y ^ (d - 1) * (if y ≤ b then y ^ (-β) else 0))
      ((Iic b).indicator (fun y : ℝ => y ^ ((d : ℝ) - 1 - β))) (Ioi 0) := by
    intro y hy
    simp only [mem_Ioi] at hy
    by_cases hyb : y ≤ b
    · beta_reduce
      rw [indicator_of_mem (mem_Iic.2 hyb), ite_eq_left_of_eq_true _ _ (eq_true hyb), ← Real.rpow_natCast,
        ← Real.rpow_add hy, Nat.cast_sub hd, Nat.cast_one]
      ring_nf
    · beta_reduce
      rw [indicator_of_notMem (by simpa using hyb), ite_eq_right_of_eq_false _ _ (eq_false hyb), mul_zero]
  have hI : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 - β)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hIoc : Ioi (0 : ℝ) ∩ Iic b = Ioc 0 b := Ioi_inter_Iic
  constructor
  · rw [integrableOn_congr_fun heq measurableSet_Ioi]
    refine (integrable_indicator_iff measurableSet_Iic).2 ?_
    show Integrable _ ((volume.restrict _).restrict _)
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, hIoc]
    exact hI
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Iic, hIoc,
      ← intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith)]
    ring_nf

theorem radial_log {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IntegrableOn (fun y : ℝ => y ^ (d - 1) * (if a < y ∧ y ≤ 1 then y ^ (-(d : ℝ)) else 0)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * (if a < y ∧ y ≤ 1 then y ^ (-(d : ℝ)) else 0) =
      Real.log (1 / a) := by
  have heq : EqOn (fun y : ℝ => y ^ (d - 1) * (if a < y ∧ y ≤ 1 then y ^ (-(d : ℝ)) else 0))
      ((Ioc a 1).indicator (fun y : ℝ => y⁻¹)) (Ioi 0) := by
    intro y hy
    simp only [mem_Ioi] at hy
    by_cases hyb : a < y ∧ y ≤ 1
    · beta_reduce
      rw [indicator_of_mem (mem_Ioc.2 hyb), ite_eq_left_of_eq_true _ _ (eq_true hyb), ← Real.rpow_natCast,
        ← Real.rpow_add hy, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_neg_one]
      ring_nf
    · beta_reduce
      rw [indicator_of_notMem (by simpa using hyb), ite_eq_right_of_eq_false _ _ (eq_false hyb), mul_zero]
  have hI : IntegrableOn (fun y : ℝ => y⁻¹) (Ioc a 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).1
      (intervalIntegral.intervalIntegrable_inv (fun x hx => by
        rw [uIcc_of_le ha1] at hx; exact (ha.trans_le hx.1).ne') (continuousOn_id))
  have hIoc : Ioi (0 : ℝ) ∩ Ioc a 1 = Ioc a 1 := inter_eq_right.2 (fun y hy => ha.trans hy.1)
  constructor
  · rw [integrableOn_congr_fun heq measurableSet_Ioi]
    refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
    show Integrable _ ((volume.restrict _).restrict _)
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_comm, hIoc]
    exact hI
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc, hIoc,
      ← intervalIntegral.integral_of_le ha1, integral_inv_of_pos ha one_pos]

/-- The dimensional constant `d |B_1|`. -/
@[expose] noncomputable def ballConst (d : ℕ) : ℝ := d * volume.real (ball (0 : Pos d) 1)

theorem ballConst_nonneg (d : ℕ) : 0 ≤ ballConst d :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem measurable_nearK {d : ℕ} (s δ : ℝ) : Measurable (nearK (d := d) s δ) := by
  unfold nearK
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_norm.pow_const _) measurable_const

theorem measurable_farK {d : ℕ} (s δ : ℝ) : Measurable (farK (d := d) s δ) := by
  unfold farK
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (measurable_norm.pow_const _) measurable_const

theorem lintegral_nearK {d : ℕ} (hd : 1 ≤ d) {s δ : ℝ} (hδ : 0 < δ) (hsd : s + 1 < d) :
    ∫⁻ y : Pos d, ENNReal.ofReal (nearK s δ y) =
      ENNReal.ofReal (ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) := by
  obtain ⟨hI, hv⟩ := radial_near hd (b := 3 * δ) (β := s + 1) (by positivity) hsd
  have := lintegral_radial hd (fun r => if r ≤ 3 * δ then r ^ (-(s + 1)) else 0)
    (fun r hr => by split_ifs <;> [exact Real.rpow_nonneg hr _; exact le_rfl]) hI
  rw [hv] at this
  exact this


/-- Log-scale part of the far kernel. -/
@[expose] noncomputable def logK {d : ℕ} (δ : ℝ) (y : Pos d) : ℝ :=
  if 2 * δ < ‖y‖ ∧ ‖y‖ ≤ 1 then ‖y‖ ^ (-(d : ℝ)) else 0

theorem logK_nonneg {d : ℕ} (δ : ℝ) (y : Pos d) : 0 ≤ logK δ y := by
  unfold logK; split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

theorem measurable_logK {d : ℕ} (δ : ℝ) : Measurable (logK (d := d) δ) := by
  unfold logK
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)) (measurable_norm.pow_const _) measurable_const

theorem farK_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsd : s + 2 ≤ d) (δ : ℝ) (y : Pos d) :
    farK s δ y ≤ logK δ y + 1 := by
  unfold farK logK
  by_cases h1 : 2 * δ < ‖y‖
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : ‖y‖ ≤ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
      rcases (norm_nonneg y).lt_or_eq with hp | h0
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hp h2 (by linarith)) zero_le_one
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 h.2)), zero_add]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by push Not at h2; exact h2.le) (by linarith)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact add_nonneg (by split_ifs <;> [exact Real.rpow_nonneg (norm_nonneg _) _; exact le_rfl])
      zero_le_one

theorem lintegral_logK {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1) :
    ∫⁻ y : Pos d, ENNReal.ofReal (logK δ y) =
      ENNReal.ofReal (ballConst d * Real.log (1 / (2 * δ))) := by
  obtain ⟨hI, hv⟩ := radial_log hd (a := 2 * δ) (by positivity) hδ1
  have := lintegral_radial hd (fun r => if 2 * δ < r ∧ r ≤ 1 then r ^ (-(d : ℝ)) else 0)
    (fun r hr => by split_ifs <;> [exact Real.rpow_nonneg hr _; exact le_rfl]) hI
  rw [hv] at this
  exact this

/-- Translated integrals against a measure bounded by `R • volume`. -/
theorem lintegral_sub_le_of_le_smul {d : ℕ} {ρ : Measure (Pos d)} {R : ℝ≥0}
    (hρ : ρ ≤ (R : ℝ≥0∞) • volume) (g : Pos d → ℝ≥0∞) (x : Pos d) :
    ∫⁻ y, g (x - y) ∂ρ ≤ R * ∫⁻ y, g y := by
  calc ∫⁻ y, g (x - y) ∂ρ ≤ ∫⁻ y, g (x - y) ∂((R : ℝ≥0∞) • volume) := lintegral_mono' hρ le_rfl
    _ = R * ∫⁻ y, g (x - y) := by rw [lintegral_smul_measure, smul_eq_mul]
    _ = R * ∫⁻ y, g y := by
        congr 1
        have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
        have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by
          rw [Measure.neg]; exact hneg.map_eq⟩
        exact lintegral_sub_left_eq_self g x


/-! ### 3. The force gap `≤ C ω(D)` -/

/-- The constant in the force-gap estimate (depends on `d, s, R, M` only). -/
@[expose] noncomputable def gapConst (d : ℕ) (s : ℝ) (R M : ℝ≥0) : ℝ :=
  12 * R * ballConst d / ((d : ℝ) - (s + 1)) + 2 * ((s + 3) * 2 ^ (s + 2)) * (R * ballConst d + M)

theorem gapConst_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) (R M : ℝ≥0) :
    0 ≤ gapConst d s R M := by
  have := ballConst_nonneg d
  unfold gapConst
  have h1 : 0 < (d : ℝ) - (s + 1) := by linarith
  positivity

theorem measurable_rieszForce {d : ℕ} (s : ℝ) : Measurable (rieszForce (d := d) s) := by
  unfold rieszForce
  exact ((measurable_norm.pow_const _).inv).smul measurable_id

theorem rieszField_map_eq {d : ℕ} {s : ℝ} {ν : Measure (Phase d)} {X : Phase d → Pos d}
    (hX : Measurable X) (x : Pos d)
    (hi : Integrable (fun y => rieszForce s (x - y)) (ν.map X)) :
    rieszField s (ν.map X) x = ∫ w, rieszForce s (x - X w) ∂ν :=
  integral_map hX.aemeasurable hi.aestronglyMeasurable

theorem lintegral_map_nearK_le {d : ℕ} (hd : 1 ≤ d) {s δ : ℝ} (hδ : 0 < δ) (hsd : s + 1 < d)
    {ν : Measure (Phase d)} {X : Phase d → Pos d} (hX : Measurable X) {R : ℝ≥0}
    (hρ : ν.map X ≤ (R : ℝ≥0∞) • volume) (x : Pos d) :
    ∫⁻ w, ENNReal.ofReal (nearK s δ (x - X w)) ∂ν ≤
      ENNReal.ofReal (R * (ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))))) := by
  have hm : Measurable (fun y => ENNReal.ofReal (nearK s δ (x - y))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearK s δ).comp (measurable_const.sub measurable_id))
  rw [← lintegral_map hm hX]
  refine (lintegral_sub_le_of_le_smul hρ (fun y => ENNReal.ofReal (nearK s δ y)) x).trans ?_
  rw [lintegral_nearK hd hδ hsd, ENNReal.ofReal_mul R.coe_nonneg, ENNReal.ofReal_coe_nnreal]

theorem lintegral_map_farK_le {d : ℕ} (hd : 1 ≤ d) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hδ1 : 2 * δ ≤ 1) (hsd : s + 2 ≤ d)
    {ν : Measure (Phase d)} {X : Phase d → Pos d} (hX : Measurable X) {R M : ℝ≥0}
    (hρ : ν.map X ≤ (R : ℝ≥0∞) • volume) (hM : ν univ ≤ M) (x : Pos d) :
    ∫⁻ w, ENNReal.ofReal (farK s δ (x - X w)) ∂ν ≤
      ENNReal.ofReal (R * (ballConst d * Real.log (1 / (2 * δ))) + M) := by
  have hm : Measurable (fun y => ENNReal.ofReal (farK s δ (x - y))) :=
    ENNReal.measurable_ofReal.comp ((measurable_farK s δ).comp (measurable_const.sub measurable_id))
  have hml : Measurable (fun y => ENNReal.ofReal (logK δ (x - y))) :=
    ENNReal.measurable_ofReal.comp ((measurable_logK δ).comp (measurable_const.sub measurable_id))
  have hL : 0 ≤ Real.log (1 / (2 * δ)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  rw [← lintegral_map hm hX]
  calc ∫⁻ y, ENNReal.ofReal (farK s δ (x - y)) ∂ν.map X
      ≤ ∫⁻ y, (ENNReal.ofReal (logK δ (x - y)) + 1) ∂ν.map X := by
        refine lintegral_mono (fun y => ?_)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (logK_nonneg _ _) zero_le_one]
        exact ENNReal.ofReal_le_ofReal (farK_le hs hsd δ _)
    _ = ∫⁻ y, ENNReal.ofReal (logK δ (x - y)) ∂ν.map X + ν univ := by
        rw [lintegral_add_left hml, lintegral_one, Measure.map_apply hX MeasurableSet.univ,
          preimage_univ]
    _ ≤ R * (∫⁻ (y : Pos d), ENNReal.ofReal (logK δ y)) + M :=
        add_le_add (lintegral_sub_le_of_le_smul hρ (fun y => ENNReal.ofReal (logK δ y)) x) hM
    _ = _ := by
        rw [lintegral_logK hd hδ hδ1, ← ENNReal.ofReal_coe_nnreal (p := R), ← ENNReal.ofReal_mul R.coe_nonneg,
          ← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_add (mul_nonneg R.coe_nonneg (mul_nonneg (ballConst_nonneg d) hL))
            M.coe_nonneg]

/-- Force gap: two pushforwards of the same `ν` by `D`-close maps, evaluated at `D`-close points. -/
theorem field_gap {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    {R M : ℝ≥0} {ν : Measure (Phase d)} (hM : ν univ ≤ M) {X X' : Phase d → Pos d}
    (hX : Measurable X) (hX' : Measurable X') (hρ : ν.map X ≤ (R : ℝ≥0∞) • volume)
    (hρ' : ν.map X' ≤ (R : ℝ≥0∞) • volume) {x x' : Pos d}
    (hi : Integrable (fun y => rieszForce s (x - y)) (ν.map X))
    (hi' : Integrable (fun y => rieszForce s (x' - y)) (ν.map X'))
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1 / 6) (hxx : ‖x - x'‖ ≤ D) (hXX : ∀ w, ‖X w - X' w‖ ≤ D) :
    ‖rieszField s (ν.map X) x - rieszField s (ν.map X') x'‖ ≤
      gapConst d s R M * (D * (1 - Real.log D)) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hs2 : s + 2 ≤ d := by linarith
  set δ := 2 * D with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : 2 * δ ≤ 1 := by linarith
  set c := (s + 3) * 2 ^ (s + 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hI : Integrable (fun w => rieszForce s (x - X w)) ν :=
    (integrable_map_measure hi.aestronglyMeasurable hX.aemeasurable).1 hi
  have hI' : Integrable (fun w => rieszForce s (x' - X' w)) ν := (integrable_map_measure hi'.aestronglyMeasurable hX'.aemeasurable).1 hi'
  rw [rieszField_map_eq hX x hi, rieszField_map_eq hX' x' hi', ← integral_sub hI hI']
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hlogD : 0 ≤ -Real.log D := by
    have := Real.log_nonpos hD0.le (by linarith); linarith
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (gapConst_nonneg hs hs1 R M) (by nlinarith)) ?_
  have hpt : ∀ w, ENNReal.ofReal ‖rieszForce s (x - X w) - rieszForce s (x' - X' w)‖ ≤
      ENNReal.ofReal (nearK s δ (x - X w)) + ENNReal.ofReal (nearK s δ (x' - X' w)) +
        ENNReal.ofReal (c * δ) * ENNReal.ofReal (farK s δ (x - X w)) := by
    intro w
    have hab : ‖(x - X w) - (x' - X' w)‖ ≤ δ := by
      have : (x - X w) - (x' - X' w) = (x - x') - (X w - X' w) := by abel
      rw [this]; refine (norm_sub_le _ _).trans ?_; linarith [hXX w]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (nearK_nonneg _ _ _)
      (nearK_nonneg _ _ _), ← ENNReal.ofReal_add (add_nonneg (nearK_nonneg _ _ _) (nearK_nonneg _ _ _)) (mul_nonneg (by positivity) (farK_nonneg _ _ _))]
    exact ENNReal.ofReal_le_ofReal ((rieszForce_sub_le hs hδ hab).trans_eq (by ring))
  have hmA : Measurable (fun w => ENNReal.ofReal (nearK s δ (x - X w))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearK s δ).comp (measurable_const.sub hX))
  have hmB : Measurable (fun w => ENNReal.ofReal (nearK s δ (x' - X' w))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearK s δ).comp (measurable_const.sub hX'))
  have hmF : Measurable (fun w => ENNReal.ofReal (farK s δ (x - X w))) :=
    ENNReal.measurable_ofReal.comp ((measurable_farK s δ).comp (measurable_const.sub hX))
  set N := ballConst d * ((3 * δ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1))) with hN
  set L := ballConst d * Real.log (1 / (2 * δ)) with hL
  have hbc := ballConst_nonneg d
  have he : 1 ≤ (d : ℝ) - (s + 1) := by linarith
  have hN0 : 0 ≤ N := by positivity
  have hL0 : 0 ≤ L := mul_nonneg hbc (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith))
  calc ∫⁻ w, ENNReal.ofReal ‖rieszForce s (x - X w) - rieszForce s (x' - X' w)‖ ∂ν
      ≤ ∫⁻ w, (ENNReal.ofReal (nearK s δ (x - X w)) + ENNReal.ofReal (nearK s δ (x' - X' w)) +
        ENNReal.ofReal (c * δ) * ENNReal.ofReal (farK s δ (x - X w))) ∂ν := lintegral_mono hpt
    _ = ∫⁻ w, ENNReal.ofReal (nearK s δ (x - X w)) ∂ν + ∫⁻ w, ENNReal.ofReal (nearK s δ (x' - X' w)) ∂ν +
        ENNReal.ofReal (c * δ) * ∫⁻ w, ENNReal.ofReal (farK s δ (x - X w)) ∂ν := by
        have hmAB : Measurable (fun w => ENNReal.ofReal (nearK s δ (x - X w)) +
            ENNReal.ofReal (nearK s δ (x' - X' w))) := hmA.add hmB
        rw [lintegral_add_left hmAB, lintegral_add_left hmA, lintegral_const_mul _ hmF]
    _ ≤ ENNReal.ofReal (R * N) + ENNReal.ofReal (R * N) + ENNReal.ofReal (c * δ) * ENNReal.ofReal (R * L + M) := by
        gcongr
        · exact lintegral_map_nearK_le hd1 hδ hs1 hX hρ x
        · exact lintegral_map_nearK_le hd1 hδ hs1 hX' hρ' x'
        · exact lintegral_map_farK_le hd1 hs hδ hδ1 hs2 hX hρ hM x
    _ = ENNReal.ofReal (R * N + R * N + c * δ * (R * L + M)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : (3 * δ) ^ ((d : ℝ) - (s + 1)) ≤ 3 * δ := by
          calc (3 * δ) ^ ((d : ℝ) - (s + 1)) ≤ (3 * δ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) he
            _ = 3 * δ := Real.rpow_one _
        have hNle : N ≤ ballConst d * (6 * D / ((d : ℝ) - (s + 1))) := by
          rw [hN]; gcongr; linarith
        have hlog : Real.log (1 / (2 * δ)) ≤ -Real.log D := by
          rw [← Real.log_inv]
          exact Real.log_le_log (by positivity) (by
            rw [hδdef, one_div, inv_le_inv₀ (by positivity) hD0]; linarith)
        have hLle : L ≤ ballConst d * (-Real.log D) := by rw [hL]; gcongr
        have hR : (0 : ℝ) ≤ R := R.coe_nonneg
        have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
        have e0 : 0 < (d : ℝ) - (s + 1) := by linarith
        have key1 : R * N ≤ 6 * R * ballConst d / ((d : ℝ) - (s + 1)) * D := by
          calc R * N ≤ R * (ballConst d * (6 * D / ((d : ℝ) - (s + 1)))) := mul_le_mul_of_nonneg_left hNle hR
            _ = _ := by ring
        have key2 : c * δ * (R * L + M) ≤ 2 * c * D * (R * ballConst d * (-Real.log D) + M) := by
          rw [hδdef]
          have : R * L ≤ R * (ballConst d * (-Real.log D)) := mul_le_mul_of_nonneg_left hLle hR
          have h2 : 0 ≤ c * (2 * D) := by positivity
          calc c * (2 * D) * (R * L + M) ≤ c * (2 * D) * (R * (ballConst d * (-Real.log D)) + M) :=
                mul_le_mul_of_nonneg_left (by linarith) h2
            _ = _ := by ring
        set P := 12 * R * ballConst d / ((d : ℝ) - (s + 1)) with hP
        have hP0 : 0 ≤ P := by positivity
        have hPe : 6 * R * ballConst d / ((d : ℝ) - (s + 1)) * D * 2 = P * D := by rw [hP]; ring
        have hgc : gapConst d s R M = P + 2 * c * (R * ballConst d + M) := by
          rw [gapConst, hP, hc]
        rw [hgc]
        have hRb : 0 ≤ R * ballConst d := mul_nonneg hR hbc
        nlinarith [mul_nonneg (mul_nonneg hP0 hD0.le) hlogD, mul_nonneg (mul_nonneg (mul_nonneg hc0 hD0.le) hRb) zero_le_two,
          mul_nonneg (mul_nonneg (mul_nonneg hc0 hD0.le) hM0) hlogD]


/-! ### 4. Osgood lemma for `ω(r) = r (1 - log r)` -/

/-- The Osgood modulus `ω(r) = r (1 - log r)`. -/
@[expose] noncomputable def omegaLog (r : ℝ) : ℝ := r * (1 - Real.log r)

theorem continuous_omegaLog : Continuous omegaLog := by
  have : omegaLog = fun r => r - r * Real.log r := by funext r; unfold omegaLog; ring
  rw [this]; exact continuous_id.sub Real.continuous_mul_log

theorem omegaLog_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ omegaLog r :=
  mul_nonneg h0 (by linarith [Real.log_nonpos h0 h1])

theorem omegaLog_le_one {r : ℝ} (h0 : 0 ≤ r) : omegaLog r ≤ 1 := by
  rcases h0.lt_or_eq with hr | hr
  · have hl := Real.one_sub_inv_le_log_of_pos hr
    unfold omegaLog
    have h : r * (1 - Real.log r) ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hr.le
    rwa [mul_inv_cancel₀ hr.ne'] at h
  · subst hr; simp [omegaLog]

theorem self_le_omegaLog {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : r ≤ omegaLog r := by
  unfold omegaLog; nlinarith [Real.log_nonpos h0 h1]

theorem omegaLog_monotoneOn : MonotoneOn omegaLog (Icc 0 1) := by
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt omegaLog (1 * (1 - Real.log r) + r * (0 - r⁻¹)) r := by
    intro r hr
    unfold omegaLog
    exact (hasDerivAt_id' r).mul ((hasDerivAt_const r 1).sub (Real.hasDerivAt_log hr.1.ne'))
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_omegaLog.continuousOn ?_ ?_
  · intro r hr; rw [interior_Icc] at hr
    exact (hd r hr).differentiableAt.differentiableWithinAt
  · intro r hr; rw [interior_Icc] at hr
    rw [(hd r hr).deriv, zero_sub, mul_neg, mul_inv_cancel₀ hr.1.ne']
    linarith [Real.log_nonpos hr.1.le hr.2.le]

theorem osgood_local {C : ℝ} (hC : 0 ≤ C) {D : ℝ → ℝ} (hD : Continuous D) (hnn : ∀ u, 0 ≤ D u)
    {x t : ℝ} (hxt : x < t) (hsmall : C * (t - x) ≤ 1 / 2)
    (hle : ∀ u ∈ Icc x t, D u ≤ 1 / 6)
    (hineq : ∀ τ ∈ Icc x t, D τ ≤ ∫ u in x..τ, C * omegaLog (D u)) : D t = 0 := by
  by_contra hne
  have hDt : 0 < D t := lt_of_le_of_ne (hnn t) (Ne.symm hne)
  set A := Real.log (1 - Real.log (D t)) + C * (t - x) + 1 with hA
  set ε := min (1 / 4) (Real.exp (-Real.exp A)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hlogε : Real.exp A ≤ -Real.log ε := by
    have : Real.log ε ≤ -Real.exp A := by
      rw [← Real.log_exp (-Real.exp A)]; exact Real.log_le_log hε (min_le_right _ _)
    linarith
  have hf : Continuous (fun u => C * omegaLog (D u)) :=
    continuous_const.mul (continuous_omegaLog.comp hD)
  set Y : ℝ → ℝ := fun τ => ε + ∫ u in x..τ, C * omegaLog (D u) with hY
  have hYd : ∀ τ, HasDerivAt Y (C * omegaLog (D τ)) τ := fun τ =>
    ((hf.integral_hasStrictDerivAt x τ).hasDerivAt).const_add ε
  have hint_le : ∀ τ ∈ Icc x t, ∫ u in x..τ, C * omegaLog (D u) ≤ C * (τ - x) := by
    intro τ hτ
    have h := intervalIntegral.integral_mono_on (f := fun u => C * omegaLog (D u)) (g := fun _ => C)
      hτ.1 (hf.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
      (fun u _ => by
        have := mul_le_mul_of_nonneg_left (omegaLog_le_one (hnn u)) hC
        simpa using this)
    simpa [mul_comm] using h
  have hint_nn : ∀ τ ∈ Icc x t, 0 ≤ ∫ u in x..τ, C * omegaLog (D u) := fun τ hτ =>
    intervalIntegral.integral_nonneg hτ.1 (fun u hu =>
      mul_nonneg hC (omegaLog_nonneg (hnn u) ((hle u ⟨hu.1, hu.2.trans hτ.2⟩).trans (by norm_num))))
  have hYI : ∀ τ ∈ Icc x t, Y τ ∈ Ioo 0 1 := by
    intro τ hτ
    have h1 := hint_le τ hτ
    have h2 := hint_nn τ hτ
    have h3 : C * (τ - x) ≤ C * (t - x) := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hC
    constructor <;> simp only [hY] <;> linarith
  have hDY : ∀ τ ∈ Icc x t, D τ ≤ Y τ := fun τ hτ => by
    have := hineq τ hτ; simp only [hY]; linarith
  set G : ℝ → ℝ := fun y => Real.log (1 - Real.log y) with hG
  have hGd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt G (-(y⁻¹) / (1 - Real.log y)) y := by
    intro y hy
    have h1 : 0 < 1 - Real.log y := by linarith [Real.log_neg hy.1 hy.2]
    exact ((Real.hasDerivAt_log hy.1.ne').const_sub 1).log h1.ne'
  set H : ℝ → ℝ := fun τ => G (Y τ) + C * τ with hH
  have hHd : ∀ τ ∈ Icc x t, HasDerivAt H
      ((-(Y τ)⁻¹ / (1 - Real.log (Y τ))) * (C * omegaLog (D τ)) + C * 1) τ := fun τ hτ =>
    ((hGd _ (hYI τ hτ)).comp τ (hYd τ)).add ((hasDerivAt_id' τ).const_mul C)
  have key : ∀ τ ∈ Icc x t,
      0 ≤ (-(Y τ)⁻¹ / (1 - Real.log (Y τ))) * (C * omegaLog (D τ)) + C * 1 := by
    intro τ hτ
    obtain ⟨hy0, hy1⟩ := hYI τ hτ
    have hl : 0 < 1 - Real.log (Y τ) := by linarith [Real.log_neg hy0 hy1]
    set q := (Y τ)⁻¹ / (1 - Real.log (Y τ)) with hq
    have hq0 : 0 ≤ q := by positivity
    have hqω : q * omegaLog (Y τ) = 1 := by
      rw [hq]; unfold omegaLog; field_simp
    have hω : omegaLog (D τ) ≤ omegaLog (Y τ) :=
      omegaLog_monotoneOn ⟨hnn τ, (hDY τ hτ).trans hy1.le⟩ ⟨hy0.le, hy1.le⟩ (hDY τ hτ)
    have h1 : q * (C * omegaLog (D τ)) ≤ q * (C * omegaLog (Y τ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω hC) hq0
    have h2 : q * (C * omegaLog (Y τ)) = C := by rw [mul_left_comm, hqω, mul_one]
    rw [neg_div, neg_mul, ← hq]
    linarith
  have hmono : MonotoneOn H (Icc x t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x t)
      (fun τ hτ => (hHd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hHd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by rw [(hHd τ (interior_subset hτ)).deriv]; exact key τ (interior_subset hτ))
  have hHxt := hmono (left_mem_Icc.2 hxt.le) (right_mem_Icc.2 hxt.le) hxt.le
  have hYx : Y x = ε := by simp only [hY, intervalIntegral.integral_same, add_zero]
  simp only [hH, hYx] at hHxt
  have hGε : A < G ε := by
    simp only [hG]
    rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos A])]
    linarith
  have hGY : G (Y t) ≤ G (D t) := by
    obtain ⟨hy0, hy1⟩ := hYI t (right_mem_Icc.2 hxt.le)
    simp only [hG]
    refine Real.log_le_log (by linarith [Real.log_neg hy0 hy1]) ?_
    linarith [Real.log_le_log hDt (hDY t (right_mem_Icc.2 hxt.le))]
  have : G (D t) = Real.log (1 - Real.log (D t)) := rfl
  linarith

theorem osgood_zero {C T : ℝ} (hC : 0 ≤ C) {D : ℝ → ℝ} (hD : Continuous D) (hnn : ∀ u, 0 ≤ D u)
    (h0 : D 0 = 0)
    (hineq : ∀ x τ, 0 ≤ x → x ≤ τ → τ ≤ T → D x = 0 → (∀ u ∈ Icc x τ, D u ≤ 1 / 6) →
      D τ ≤ ∫ u in x..τ, C * omegaLog (D u)) :
    ∀ t ∈ Icc 0 T, D t = 0 := by
  intro t ht
  have hsub : Icc 0 T ⊆ {u | D u = 0} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_eq hD continuous_const).inter isClosed_Icc) h0 ?_
    rintro x ⟨hx0, hx⟩
    have hx0' : D x = 0 := hx0
    obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.continuous_iff.1 hD x (1 / 6) (by norm_num)
    set δ := min δ₁ (min (T - x) (1 / (2 * C + 1))) with hδdef
    have hδpos : 0 < δ := lt_min hδ₁ (lt_min (by linarith [hx.2]) (by positivity))
    have hIoo : Ioo x (x + δ) ⊆ {u | D u = 0} := by
      intro t' ht'
      have hlt : t' - x < δ := by linarith [ht'.2]
      have h1 : δ ≤ δ₁ := min_le_left _ _
      have h2 : δ ≤ T - x := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : δ ≤ 1 / (2 * C + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have hsmall : ∀ u ∈ Icc x t', D u ≤ 1 / 6 := by
        intro u hu
        have hd : dist u x < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
        have := hδ u hd
        rw [Real.dist_eq, hx0', sub_zero, abs_of_nonneg (hnn u)] at this
        exact this.le
      refine osgood_local hC hD hnn ht'.1 ?_ hsmall ?_
      · have : t' - x ≤ 1 / (2 * C + 1) := by linarith
        calc C * (t' - x) ≤ C * (1 / (2 * C + 1)) := mul_le_mul_of_nonneg_left this hC
          _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      · intro τ hτ
        exact hineq x τ hx.1 hτ.1 (by linarith [hτ.2]) hx0'
          (fun u hu => hsmall u ⟨hu.1, hu.2.trans hτ.2⟩)
    exact mem_of_superset (Ioo_mem_nhdsGT (by linarith)) hIoo
  exact hsub ht


/-! ### 5. Bounded force, flow differences, assembly -/

theorem field_bound {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {ρ : Measure (Pos d)} {R M : ℝ≥0} (hρ : ρ ≤ (R : ℝ≥0∞) • volume) (hM : ρ univ ≤ M) (x : Pos d) :
    ‖rieszField s ρ x‖ ≤ R * (ballConst d / ((d : ℝ) - (s + 1))) + M := by
  have he : 0 < (d : ℝ) - (s + 1) := by linarith
  have hbc := ballConst_nonneg d
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have hm : Measurable (fun y => ENNReal.ofReal (nearK s (1 / 3) (x - y))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearK s _).comp (measurable_const.sub measurable_id))
  have hpt : ∀ y : Pos d, ‖rieszForce s y‖ ≤ nearK s (1 / 3) y + 1 := by
    intro y
    unfold nearK
    by_cases hy : ‖y‖ ≤ 3 * (1 / 3)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
      linarith [norm_rieszForce_le_rpow s y]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), zero_add]
      refine (norm_rieszForce_le_rpow s y).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by push Not at hy; linarith) (by linarith))
  have h3 : ((3 : ℝ) * (1 / 3)) ^ ((d : ℝ) - (s + 1)) = 1 := by norm_num
  calc ∫⁻ y, ENNReal.ofReal ‖rieszForce s (x - y)‖ ∂ρ
      ≤ ∫⁻ y, (ENNReal.ofReal (nearK s (1 / 3) (x - y)) + 1) ∂ρ := by
        refine lintegral_mono (fun y => ?_)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (nearK_nonneg _ _ _) zero_le_one]
        exact ENNReal.ofReal_le_ofReal (hpt _)
    _ = ∫⁻ y, ENNReal.ofReal (nearK s (1 / 3) (x - y)) ∂ρ + ρ univ := by
        rw [lintegral_add_left hm, lintegral_one]
    _ ≤ R * (∫⁻ (y : Pos d), ENNReal.ofReal (nearK s (1 / 3) y)) + M :=
        add_le_add (lintegral_sub_le_of_le_smul hρ (fun y => ENNReal.ofReal (nearK s (1 / 3) y)) x) hM
    _ = _ := by
        rw [lintegral_nearK hd (by norm_num) hsd, h3, one_div (((d : ℝ) - (s + 1))),
          ← ENNReal.ofReal_coe_nnreal (p := R), ← ENNReal.ofReal_mul R.coe_nonneg,
          ← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_add (by positivity) M.coe_nonneg,
          div_eq_mul_inv]

theorem snd_intervalIntegral {d : ℕ} {f : ℝ → Phase d} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ u in a..b, f u).2 = ∫ u in a..b, (f u).2 := by
  simp only [intervalIntegral, Prod.snd_sub, snd_integral hf.1, snd_integral hf.2]

theorem fst_intervalIntegral {d : ℕ} {f : ℝ → Phase d} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ u in a..b, f u).1 = ∫ u in a..b, (f u).1 := by
  simp only [intervalIntegral, Prod.fst_sub, fst_integral hf.1, fst_integral hf.2]

/-- The characteristic vector field of the rough Riesz class along `Φ`. -/
@[expose] noncomputable def rieszVF {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (z : Phase d) (u : ℝ) : Phase d :=
  ((Φ u z).2, rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1)

theorem rieszCharSol_continuous_slice {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} {T : ℝ}
    {Φ : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f₀ T Φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (Φ t) :=
  h.flow_continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)

theorem pushDensity_map_fst {d : ℕ} (f₀ : Phase d → ℝ) {Φ : ℝ → Phase d → Phase d} {t : ℝ}
    (hΦ : Measurable (Φ t)) :
    (pushDensity f₀ Φ t).map Prod.fst =
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)).map (fun z => (Φ t z).1) := by
  unfold pushDensity
  rw [Measure.map_map measurable_fst hΦ]
  rfl

theorem pushDensity_congr {d : ℕ} (f₀ : Phase d → ℝ) {Φ Φ' : ℝ → Phase d → Phase d} {t : ℝ}
    (h : Φ t = Φ' t) : pushDensity f₀ Φ t = pushDensity f₀ Φ' t := by
  unfold pushDensity; rw [h]

theorem flow_sub_eq {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} {T : ℝ} {Φ Φ' : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s f₀ T Φ) (h' : IsRieszCharSol s f₀ T Φ') (z : Phase d) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    Φ t z - Φ' t z = ∫ u in (0 : ℝ)..t, (rieszVF s f₀ Φ z u - rieszVF s f₀ Φ' z u) := by
  have hI : IntervalIntegrable (rieszVF s f₀ Φ z) volume 0 t := h.field_integrable z t ht
  have hI' : IntervalIntegrable (rieszVF s f₀ Φ' z) volume 0 t := h'.field_integrable z t ht
  have hE : Φ t z = z + ∫ u in (0 : ℝ)..t, rieszVF s f₀ Φ z u := h.flow_eq z t ht
  have hE' : Φ' t z = z + ∫ u in (0 : ℝ)..t, rieszVF s f₀ Φ' z u := h'.flow_eq z t ht
  rw [hE, hE', intervalIntegral.integral_sub hI hI']
  abel

/-- **(2a)** Uniqueness in the rough Riesz class for `s ≤ d - 2` (source l.9242-9262, l.9388-9398):
two members of `IsRieszCharSol s f₀ T` with the same integrable `f₀` coincide on `[0,T]`. -/
theorem rieszCharSol_eqOn_of_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd2 : s ≤ (d : ℝ) - 2) {f₀ : Phase d → ℝ} (hf₀ : Integrable f₀) {T : ℝ}
    {Φ Φ' : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f₀ T Φ) (h' : IsRieszCharSol s f₀ T Φ') :
    ∀ t ∈ Icc (0 : ℝ) T, Φ t = Φ' t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  set ν := volume.withDensity (fun z : Phase d => ENNReal.ofReal (f₀ z)) with hν
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hf₀.hasFiniteIntegral
  set M : ℝ≥0 := (ν univ).toNNReal with hMdef
  have hM : ν univ ≤ M := by rw [hMdef, ENNReal.coe_toNNReal (measure_ne_top ν univ)]
  obtain ⟨R₁, hR₁⟩ := h.density_bound
  obtain ⟨R₂, hR₂⟩ := h'.density_bound
  set R := max R₁ R₂ with hRdef
  have hRle : ∀ R₀ : ℝ≥0, R₀ ≤ R → ∀ μ : Measure (Pos d), μ ≤ (R₀ : ℝ≥0∞) • volume →
      μ ≤ (R : ℝ≥0∞) • volume := by
    intro R₀ hR₀ μ hμ
    refine hμ.trans (Measure.le_iff'.2 (fun A => ?_))
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 hR₀) le_rfl
  have hc : ∀ u ∈ Icc 0 T, Continuous (Φ u) := fun u hu => rieszCharSol_continuous_slice h hu
  have hc' : ∀ u ∈ Icc 0 T, Continuous (Φ' u) := fun u hu => rieszCharSol_continuous_slice h' hu
  have hX : ∀ u ∈ Icc 0 T, Measurable (fun z => (Φ u z).1) := fun u hu =>
    measurable_fst.comp (hc u hu).measurable
  have hX' : ∀ u ∈ Icc 0 T, Measurable (fun z => (Φ' u z).1) := fun u hu =>
    measurable_fst.comp (hc' u hu).measurable
  have hmap : ∀ u ∈ Icc 0 T, (pushDensity f₀ Φ u).map Prod.fst = ν.map (fun z => (Φ u z).1) :=
    fun u hu => pushDensity_map_fst f₀ (hc u hu).measurable
  have hmap' : ∀ u ∈ Icc 0 T, (pushDensity f₀ Φ' u).map Prod.fst = ν.map (fun z => (Φ' u z).1) :=
    fun u hu => pushDensity_map_fst f₀ (hc' u hu).measurable
  have hρ : ∀ u ∈ Icc 0 T, ν.map (fun z => (Φ u z).1) ≤ (R : ℝ≥0∞) • volume := fun u hu => by
    rw [← hmap u hu]; exact hRle R₁ (le_max_left _ _) _ (hR₁ u hu)
  have hρ' : ∀ u ∈ Icc 0 T, ν.map (fun z => (Φ' u z).1) ≤ (R : ℝ≥0∞) • volume := fun u hu => by
    rw [← hmap' u hu]; exact hRle R₂ (le_max_right _ _) _ (hR₂ u hu)
  have hmass : ∀ u ∈ Icc 0 T, ((pushDensity f₀ Φ u).map Prod.fst) univ ≤ M := fun u hu => by
    rw [hmap u hu, Measure.map_apply (hX u hu) MeasurableSet.univ, preimage_univ]; exact hM
  have hmass' : ∀ u ∈ Icc 0 T, ((pushDensity f₀ Φ' u).map Prod.fst) univ ≤ M := fun u hu => by
    rw [hmap' u hu, Measure.map_apply (hX' u hu) MeasurableSet.univ, preimage_univ]; exact hM
  set B := (R : ℝ) * (ballConst d / ((d : ℝ) - (s + 1))) + M with hBdef
  have hB : ∀ u ∈ Icc 0 T, ∀ x, ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) x‖ ≤ B :=
    fun u hu x => field_bound hd1 hs0 hs1 (by rw [hmap u hu]; exact hρ u hu) (hmass u hu) x
  have hB' : ∀ u ∈ Icc 0 T, ∀ x, ‖rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) x‖ ≤ B :=
    fun u hu x => field_bound hd1 hs0 hs1 (by rw [hmap' u hu]; exact hρ' u hu) (hmass' u hu) x
  set e : ℝ → Phase d → Phase d := fun u z => Φ u z - Φ' u z with he
  set w : Phase d → ℝ → Phase d := fun z u => rieszVF s f₀ Φ z u - rieszVF s f₀ Φ' z u with hw
  have hw1 : ∀ z u, (w z u).1 = (e u z).2 := fun z u => rfl
  have hw2 : ∀ z, ∀ u ∈ Icc 0 T, ‖(w z u).2‖ ≤ 2 * B := fun z u hu => by
    have h1 := hB u hu (Φ u z).1
    have h2 := hB' u hu (Φ' u z).1
    show ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1 -
      rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1‖ ≤ 2 * B
    linarith [norm_sub_le (rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1)
      (rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1)]
  have hwi : ∀ z, ∀ τ ∈ Icc 0 T, IntervalIntegrable (w z) volume 0 τ := fun z τ hτ =>
    (h.field_integrable z τ hτ).sub (h'.field_integrable z τ hτ)
  have he_int : ∀ z, ∀ τ ∈ Icc 0 T, e τ z = ∫ u in (0 : ℝ)..τ, w z u := fun z τ hτ =>
    flow_sub_eq h h' z hτ
  have hsubI : ∀ x ∈ Icc 0 T, ∀ τ ∈ Icc 0 T, ∀ u ∈ uIoc x τ, u ∈ Icc 0 T := fun x hx τ hτ u hu =>
    uIcc_subset_Icc hx hτ (uIoc_subset_uIcc hu)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, hT⟩ 0)
  have he2 : ∀ z, ∀ τ ∈ Icc 0 T, ‖(e τ z).2‖ ≤ 2 * B * T := by
    intro z τ hτ
    rw [he_int z τ hτ, snd_intervalIntegral (hwi z τ hτ)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hw2 z u (hsubI 0 ⟨le_rfl, hT⟩ τ hτ u hu))).trans ?_
    rw [sub_zero, abs_of_nonneg hτ.1]
    exact mul_le_mul_of_nonneg_left hτ.2 (by linarith [hB0])
  have he1 : ∀ z, ∀ τ ∈ Icc 0 T, ‖(e τ z).1‖ ≤ 2 * B * T * T := by
    intro z τ hτ
    rw [he_int z τ hτ, fst_intervalIntegral (hwi z τ hτ)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => (hw1 z u).symm ▸ he2 z u (hsubI 0 ⟨le_rfl, hT⟩ τ hτ u hu))).trans ?_
    rw [sub_zero, abs_of_nonneg hτ.1]
    exact mul_le_mul_of_nonneg_left hτ.2 (by positivity)
  set E := max (2 * B * T * T) (2 * B * T) with hEdef
  have heE : ∀ z, ∀ τ ∈ Icc 0 T, ‖e τ z‖ ≤ E := fun z τ hτ => by
    rw [Prod.norm_def]; exact max_le_max (he1 z τ hτ) (he2 z τ hτ)
  set K₀ := max E (2 * B) with hK₀
  have hK₀0 : 0 ≤ K₀ := le_max_of_le_right (by positivity)
  have hwK : ∀ z, ∀ u ∈ Icc 0 T, ‖w z u‖ ≤ K₀ := fun z u hu => by
    rw [Prod.norm_def, hw1]
    exact max_le_max ((norm_snd_le _).trans (heE z u hu)) (hw2 z u hu)
  set D0 : ℝ → ℝ := fun τ => ⨆ z, ‖e τ z‖ with hD0def
  have hbdd : ∀ τ ∈ Icc 0 T, BddAbove (range fun z => ‖e τ z‖) := fun τ hτ =>
    ⟨E, by rintro _ ⟨z, rfl⟩; exact heE z τ hτ⟩
  have hle_D : ∀ τ ∈ Icc 0 T, ∀ z, ‖e τ z‖ ≤ D0 τ := fun τ hτ z => le_ciSup (hbdd τ hτ) z
  have hD_le : ∀ τ, ∀ c, (∀ z, ‖e τ z‖ ≤ c) → D0 τ ≤ c := fun τ c hc => ciSup_le hc
  have hD_nn : ∀ τ ∈ Icc 0 T, 0 ≤ D0 τ := fun τ hτ => (norm_nonneg _).trans (hle_D τ hτ 0)
  have hshift : ∀ z, ∀ x ∈ Icc 0 T, ∀ τ ∈ Icc 0 T, e τ z = e x z + ∫ u in x..τ, w z u := by
    intro z x hx τ hτ
    have hxτ : IntervalIntegrable (w z) volume x τ :=
      (hwi z T ⟨hT, le_rfl⟩).mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hx.1 hx.2)
        (mem_uIcc_of_le hτ.1 hτ.2))
    rw [he_int z τ hτ, he_int z x hx,
      intervalIntegral.integral_add_adjacent_intervals (hwi z x hx) hxτ]
  have hlip : ∀ x ∈ Icc 0 T, ∀ τ ∈ Icc 0 T, D0 τ ≤ D0 x + K₀ * |τ - x| := by
    intro x hx τ hτ
    refine hD_le τ _ (fun z => ?_)
    rw [hshift z x hx τ hτ]
    refine (norm_add_le _ _).trans (add_le_add (hle_D x hx z) ?_)
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hwK z u (hsubI x hx τ hτ u hu))
  have hDcont : ContinuousOn D0 (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / (K₀ + 1), by positivity, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    have h1 := hlip b hb a ha
    have h2 := hlip a ha b hb
    rw [abs_sub_comm] at h2
    have h3 : K₀ * |a - b| < ε := by
      calc K₀ * |a - b| ≤ K₀ * (ε / (K₀ + 1)) := mul_le_mul_of_nonneg_left hab.le hK₀0
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    rw [abs_sub_lt_iff]; constructor <;> linarith
  set Dt : ℝ → ℝ := fun τ => D0 (projIcc 0 T hT τ) with hDtdef
  have hDt_cont : Continuous Dt :=
    hDcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun τ => (projIcc 0 T hT τ).2)
  have hDt_eq : ∀ τ ∈ Icc 0 T, Dt τ = D0 τ := fun τ hτ => by
    simp only [hDtdef, projIcc_of_mem hT hτ]
  have hDt_nn : ∀ τ, 0 ≤ Dt τ := fun τ => hD_nn _ (projIcc 0 T hT τ).2
  have hDt0 : Dt 0 = 0 := by
    rw [hDt_eq 0 ⟨le_rfl, hT⟩]
    refine le_antisymm (hD_le 0 0 (fun z => ?_)) (hD_nn 0 ⟨le_rfl, hT⟩)
    rw [he_int z 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, norm_zero]
  set C₁ := max 1 (gapConst d s R M) with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_of_le_left zero_le_one
  have hgapw : ∀ z, ∀ u ∈ Icc 0 T, D0 u ≤ 1 / 6 → ‖w z u‖ ≤ C₁ * omegaLog (D0 u) := by
    intro z u hu hsm
    have hω0 : 0 ≤ omegaLog (D0 u) := omegaLog_nonneg (hD_nn u hu) (by linarith)
    rcases (hD_nn u hu).lt_or_eq with hpos | hzero
    · rw [Prod.norm_def, hw1]
      refine max_le ?_ ?_
      · calc ‖(e u z).2‖ ≤ ‖e u z‖ := norm_snd_le _
          _ ≤ D0 u := hle_D u hu z
          _ ≤ omegaLog (D0 u) := self_le_omegaLog (hD_nn u hu) (by linarith)
          _ ≤ C₁ * omegaLog (D0 u) := le_mul_of_one_le_left hω0 (le_max_left _ _)
      · show ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1 -
          rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1‖ ≤ _
        have hi := h.force_integrable u hu (Φ u z).1
        have hi' := h'.force_integrable u hu (Φ' u z).1
        rw [hmap u hu] at hi ⊢
        rw [hmap' u hu] at hi' ⊢
        have hxx : ‖(Φ u z).1 - (Φ' u z).1‖ ≤ D0 u :=
          (norm_fst_le (e u z)).trans (hle_D u hu z)
        have hXX : ∀ v, ‖(Φ u v).1 - (Φ' u v).1‖ ≤ D0 u := fun v =>
          (norm_fst_le (e u v)).trans (hle_D u hu v)
        refine (field_gap hd hs0 hsd2 hM (hX u hu) (hX' u hu) (hρ u hu) (hρ' u hu) hi hi' hpos hsm
          hxx hXX).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hω0
    · have hΦeq : Φ u = Φ' u := funext fun v =>
        sub_eq_zero.1 (norm_le_zero_iff.1 (hzero ▸ hle_D u hu v))
      have hw0 : w z u = 0 := by
        simp only [hw, rieszVF, pushDensity_congr f₀ hΦeq, hΦeq, sub_self]
      rw [hw0, norm_zero]
      exact mul_nonneg hC₁0 hω0
  have hineq : ∀ x τ, 0 ≤ x → x ≤ τ → τ ≤ T → Dt x = 0 → (∀ u ∈ Icc x τ, Dt u ≤ 1 / 6) →
      Dt τ ≤ ∫ u in x..τ, C₁ * omegaLog (Dt u) := by
    intro x τ hx0 hxτ hτT hDx hsm
    have hx : x ∈ Icc 0 T := ⟨hx0, hxτ.trans hτT⟩
    have hτ : τ ∈ Icc 0 T := ⟨hx0.trans hxτ, hτT⟩
    rw [hDt_eq τ hτ]
    refine hD_le τ _ (fun z => ?_)
    rw [hshift z x hx τ hτ]
    have hex : e x z = 0 := norm_le_zero_iff.1 (by
      have := hle_D x hx z; rwa [← hDt_eq x hx, hDx] at this)
    rw [hex, zero_add]
    refine intervalIntegral.norm_integral_le_of_norm_le hxτ (ae_of_all _ fun u hu => ?_)
      ((continuous_const.mul (continuous_omegaLog.comp hDt_cont)).intervalIntegrable _ _)
    have hu' : u ∈ Icc 0 T := ⟨hx0.trans hu.1.le, hu.2.trans hτT⟩
    have hsmu := hsm u ⟨hu.1.le, hu.2⟩
    rw [hDt_eq u hu'] at hsmu ⊢
    exact hgapw z u hu' hsmu
  have hzero := osgood_zero hC₁0 hDt_cont hDt_nn hDt0 hineq t ht
  funext z
  have := hle_D t ht z
  rw [← hDt_eq t ht, hzero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)


end KineticRiesz.LaneA
