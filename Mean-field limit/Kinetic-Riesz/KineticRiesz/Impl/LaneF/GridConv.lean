module

public import KineticRiesz.Impl.LaneF.GridJ
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# lem:est, LE-7: eq:gridconv (l.3990-3995)

For `s + 1 < d` and `g ∈ C²` supported in a fixed ball, `K_s ⋆ g ∈ C²` with
`‖D^k (K_s ⋆ g)‖_∞ ≤ C_R ‖D^k g‖_∞`, `k ≤ 2` ("moving derivatives onto the density"). Here
`(K_s ⋆ g)(x) = ∫ g(x - t) K_s(t) dt = ∫ K_s(x - y) g(y) dy`, written with Mathlib's convolution.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal Convolution

namespace KineticRiesz.Impl.LaneF

open KineticRiesz

variable {d : ℕ}

/-- The bilinear map `(v, c) ↦ c • v` used for `K_s ⋆ g`. -/
@[expose] noncomputable def smulBil (d : ℕ) : Pos d →L[ℝ] ℝ →L[ℝ] Pos d :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

theorem norm_smulBil_le : ‖smulBil d‖ ≤ 1 := by
  unfold smulBil; rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.opNorm_lsmul_le

theorem norm_rieszForce_le (s : ℝ) (t : Pos d) : ‖rieszForce s t‖ ≤ ‖t‖ ^ (-(s + 1)) := by
  by_cases ht : t = 0
  · subst ht; simp only [rieszForce, smul_zero, norm_zero]; exact Real.rpow_nonneg le_rfl _
  · rw [norm_rieszForce s ht]

theorem measurable_rieszForce (s : ℝ) : Measurable (rieszForce (d := d) s) := by
  unfold rieszForce; fun_prop

theorem locallyIntegrable_rieszForce (hd : 1 ≤ d) (s : ℝ) (hsd : s + 1 < d) :
    LocallyIntegrable (rieszForce (d := d) s) := by
  have hfin : Module.finrank ℝ (Pos d) = d := by simp
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := s + 1) (by rw [hfin]; exact hd)
    (by rw [hfin]; exact hsd) (Filter.Eventually.of_forall fun t => ?_)
    (measurable_rieszForce s).aestronglyMeasurable
  rw [one_mul]; exact norm_rieszForce_le s t

/-- The constant `C_R = ∫_{|t|<1} |t|^{-s-1} + |B_R|`. -/
@[expose] noncomputable def convConst (d : ℕ) (s R : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in ball (0 : Pos d) 1, ENNReal.ofReal (‖t‖ ^ (-(s + 1)))) + volume (closedBall (0 : Pos d) R)

theorem convConst_lt_top (hd : 1 ≤ d) (s R : ℝ) (hsd : s + 1 < d) : convConst d s R < ⊤ := by
  unfold convConst
  refine ENNReal.add_lt_top.2 ⟨?_, measure_closedBall_lt_top⟩
  have : Nontrivial (Pos d) := by
    have : 0 < Module.finrank ℝ (Pos d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hI : IntegrableOn (fun W : Pos d => ‖W‖ ^ (-(s + 1))) (ball (0 : Pos d) 1) := by
    rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (Pos d)))
      (f := fun y => y ^ (-(s + 1)))]
    have hfin : Module.finrank ℝ (Pos d) = d := by simp
    rw [hfin]
    have h1 : IntervalIntegrable (fun y : ℝ => y ^ ((d : ℝ) - 1 - (s + 1))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 - (s + 1))) (Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1).mono_set
        Ioo_subset_Ioc_self
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioo
    rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1]
    push_cast [Nat.cast_sub hd]
    ring_nf
  exact hI.setLIntegral_lt_top

/-- Sup bound for `K_s ⋆[L'] h` with `‖L'‖ ≤ 1`, `‖h‖ ≤ B`, `h = 0` off the ball of radius `R`. -/
theorem norm_rieszConv_le {E' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (hsd : s + 1 < d)
    (L' : Pos d →L[ℝ] E' →L[ℝ] F) (hL' : ‖L'‖ ≤ 1) {h : Pos d → E'} {B R : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖h y‖ ≤ B) (hR : ∀ y, R < ‖y‖ → h y = 0) (x : Pos d) :
    ‖(rieszForce s ⋆[L', volume] h) x‖ ≤ B * (convConst d s R).toReal := by
  rw [convolution_def]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hpt : ∀ t : Pos d, ENNReal.ofReal ‖L' (rieszForce s t) (h (x - t))‖ ≤
      ENNReal.ofReal B * ((ball (0 : Pos d) 1).indicator (fun t => ENNReal.ofReal (‖t‖ ^ (-(s + 1)))) t +
        (closedBall x R).indicator (fun _ => (1 : ℝ≥0∞)) t) := by
    intro t
    have h1 : ‖L' (rieszForce s t) (h (x - t))‖ ≤ ‖rieszForce s t‖ * ‖h (x - t)‖ := by
      refine (L'.le_opNorm₂ _ _).trans ?_
      calc ‖L'‖ * ‖rieszForce s t‖ * ‖h (x - t)‖ ≤ 1 * ‖rieszForce s t‖ * ‖h (x - t)‖ := by
            gcongr
        _ = _ := by ring
    have hK := norm_rieszForce_le s t
    by_cases hx : ‖x - t‖ ≤ R
    · have htc : t ∈ closedBall x R := by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hx
      by_cases ht : t ∈ ball (0 : Pos d) 1
      · rw [indicator_of_mem ht, indicator_of_mem htc]
        calc ENNReal.ofReal ‖L' (rieszForce s t) (h (x - t))‖
            ≤ ENNReal.ofReal (B * ‖t‖ ^ (-(s + 1))) := by
              refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
              rw [mul_comm B]
              exact mul_le_mul hK (hB _) (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (‖t‖ ^ (-(s + 1))) + 1) := by
              rw [ENNReal.ofReal_mul hB0]
              gcongr
              exact le_self_add
      · rw [indicator_of_notMem ht, indicator_of_mem htc, zero_add, mul_one]
        have ht1 : 1 ≤ ‖t‖ := by
          rw [mem_ball, dist_zero_right, not_lt] at ht; exact ht
        have hK1 : ‖t‖ ^ (-(s + 1)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
        refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
        calc ‖rieszForce s t‖ * ‖h (x - t)‖ ≤ 1 * B :=
              mul_le_mul (hK.trans hK1) (hB _) (norm_nonneg _) zero_le_one
          _ = B := one_mul B
    · rw [hR (x - t) (lt_of_not_ge hx), map_zero, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hm1 : Measurable ((ball (0 : Pos d) 1).indicator
      (fun t : Pos d => ENNReal.ofReal (‖t‖ ^ (-(s + 1))))) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_ball
  have hint : ∫⁻ t, ENNReal.ofReal ‖L' (rieszForce s t) (h (x - t))‖ ≤
      ENNReal.ofReal B * convConst d s R := by
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1, lintegral_indicator measurableSet_ball,
      lintegral_indicator_const measurableSet_closedBall, one_mul,
      Measure.addHaar_closedBall_center volume x R]
    rfl
  calc (∫⁻ t, ENNReal.ofReal ‖L' (rieszForce s t) (h (x - t))‖).toReal
      ≤ (ENNReal.ofReal B * convConst d s R).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (convConst_lt_top hd s R hsd).ne) hint
    _ = B * (convConst d s R).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]

/-- A function vanishing outside the ball of radius `R` has derivative vanishing there too. -/
theorem fderiv_eq_zero_of_far {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {g : Pos d → E'} {R : ℝ} (hR : ∀ y, R < ‖y‖ → g y = 0) (y : Pos d) (hy : R < ‖y‖) :
    fderiv ℝ g y = 0 := by
  have hev : g =ᶠ[nhds y] fun _ => 0 := by
    have hopen : IsOpen {z : Pos d | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hy] with z hz using hR z hz
  rw [hev.fderiv_eq, fderiv_const_apply]

theorem hasCompactSupport_of_far {E' : Type*} [NormedAddCommGroup E'] {g : Pos d → E'} {R : ℝ}
    (hR : ∀ y, R < ‖y‖ → g y = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) (fun y hy => hR y (by
    rw [mem_closedBall, dist_zero_right, not_le] at hy; exact hy))

/-- Typed differentiation of the density in a right convolution. The codomain
instances are ordinary parameters, so the use at a nested operator type does not
re-elaborate the convolution differentiation proof. -/
private theorem gridConv_fderiv_right {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Pos d → Pos d} {g : Pos d → E}
    (L : Pos d →L[ℝ] E →L[ℝ] F) (hK : LocallyIntegrable f (volume : Measure (Pos d)))
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 1 g) :
    fderiv ℝ (f ⋆[L, volume] g) = f ⋆[L.precompR (Pos d), volume] fderiv ℝ g := by
  funext x
  exact (hcg.hasFDerivAt_convolution_right L (μ := (volume : Measure (Pos d))) hK hg x).fderiv

private theorem gridConv_norm_order_one
    (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (hsd : s + 1 < d) {g : Pos d → ℝ}
    (hg : ContDiff ℝ 2 g) {R B : ℝ} (hR : ∀ y, R < ‖y‖ → g y = 0)
    (hB0 : 0 ≤ B) (x : Pos d)
    (hB : ∀ y, ‖iteratedFDeriv ℝ 1 g y‖ ≤ B) :
    ‖iteratedFDeriv ℝ 1 (rieszForce s ⋆[smulBil d, volume] g) x‖ ≤
      B * (convConst d s R).toReal := by
  letI : NormedAddCommGroup (Pos d →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Pos d →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Pos d →L[ℝ] Pos d) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Pos d →L[ℝ] Pos d) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup ((Pos d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] Pos d)) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((Pos d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] Pos d)) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Pos d →L[ℝ] ((Pos d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] Pos d))) := ContinuousLinearMap.toNormedAddCommGroup
  have hK : LocallyIntegrable (rieszForce (d := d) s) (volume : Measure (Pos d)) :=
    locallyIntegrable_rieszForce hd s hsd
  have hcg : HasCompactSupport g := hasCompactSupport_of_far hR
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let L1 := (smulBil d).precompR (Pos d)
  have hL1 : ‖L1‖ ≤ 1 := (ContinuousLinearMap.norm_precompR_le (Pos d) (smulBil d)).trans norm_smulBil_le
  have hF : fderiv ℝ (rieszForce s ⋆[smulBil d, volume] g) =
      rieszForce s ⋆[L1, volume] fderiv ℝ g :=
    gridConv_fderiv_right (smulBil d) hK hcg hg1
  rw [norm_iteratedFDeriv_one,hF]
  exact norm_rieszConv_le hd s hs hsd L1 hL1 hB0
    (fun y => by have h := hB y; rwa [norm_iteratedFDeriv_one] at h) (fderiv_eq_zero_of_far hR) x

private theorem gridConv_norm_order_two
    (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (hsd : s + 1 < d) {g : Pos d → ℝ}
    (hg : ContDiff ℝ 2 g) {R B : ℝ} (hR : ∀ y, R < ‖y‖ → g y = 0)
    (hB0 : 0 ≤ B) (x : Pos d)
    (hB : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ B) :
    ‖iteratedFDeriv ℝ 2 (rieszForce s ⋆[smulBil d, volume] g) x‖ ≤
      B * (convConst d s R).toReal := by
  letI : NormedAddCommGroup (Pos d →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Pos d →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Pos d →L[ℝ] Pos d) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Pos d →L[ℝ] Pos d) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Pos d →L[ℝ] (Pos d →L[ℝ] ℝ)) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Pos d →L[ℝ] (Pos d →L[ℝ] ℝ)) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Pos d →L[ℝ] (Pos d →L[ℝ] Pos d)) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Pos d →L[ℝ] (Pos d →L[ℝ] Pos d)) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup ((Pos d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] Pos d)) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((Pos d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] Pos d)) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup ((Pos d →L[ℝ] (Pos d →L[ℝ] ℝ)) →L[ℝ] (Pos d →L[ℝ] (Pos d →L[ℝ] Pos d))) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((Pos d →L[ℝ] (Pos d →L[ℝ] ℝ)) →L[ℝ] (Pos d →L[ℝ] (Pos d →L[ℝ] Pos d))) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Pos d →L[ℝ] ((Pos d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] Pos d))) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Pos d →L[ℝ] ((Pos d →L[ℝ] (Pos d →L[ℝ] ℝ)) →L[ℝ] (Pos d →L[ℝ] (Pos d →L[ℝ] Pos d)))) := ContinuousLinearMap.toNormedAddCommGroup
  have hK : LocallyIntegrable (rieszForce (d := d) s) (volume : Measure (Pos d)) :=
    locallyIntegrable_rieszForce hd s hsd
  have hcg : HasCompactSupport g := hasCompactSupport_of_far hR
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hR1 : ∀ y, R < ‖y‖ → fderiv ℝ g y = 0 := fderiv_eq_zero_of_far hR
  have hR2 : ∀ y, R < ‖y‖ → fderiv ℝ (fderiv ℝ g) y = 0 := fderiv_eq_zero_of_far hR1
  let L1 := (smulBil d).precompR (Pos d)
  let L2 := L1.precompR (Pos d)
  have hL1 : ‖L1‖ ≤ 1 := (ContinuousLinearMap.norm_precompR_le (Pos d) (smulBil d)).trans norm_smulBil_le
  have hL2 : ‖L2‖ ≤ 1 := (ContinuousLinearMap.norm_precompR_le (Pos d) L1).trans hL1
  have hF1 : fderiv ℝ (rieszForce s ⋆[smulBil d, volume] g) =
      rieszForce s ⋆[L1, volume] fderiv ℝ g :=
    gridConv_fderiv_right (smulBil d) hK hcg hg1
  have hF2 : fderiv ℝ (rieszForce s ⋆[L1, volume] fderiv ℝ g) =
      rieszForce s ⋆[L2, volume] fderiv ℝ (fderiv ℝ g) :=
    gridConv_fderiv_right (E := Pos d →L[ℝ] ℝ) (F := Pos d →L[ℝ] Pos d)
      L1 hK (hasCompactSupport_of_far hR1) hdg
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,hF1,hF2]
  refine norm_rieszConv_le hd s hs hsd L2 hL2 hB0 (fun y => ?_) hR2 x
  have hh := hB y
  rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh

/-- LE-7 (eq:gridconv, `k ≤ 2`): `K_s ⋆ g ∈ C²` and `‖D^k(K_s ⋆ g)‖_∞ ≤ C_R B` when
`‖D^k g‖_∞ ≤ B` for `k ≤ 2` and `g` vanishes outside the ball of radius `R`. -/
theorem rieszConv_C2 (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (hsd : s + 1 < d) {g : Pos d → ℝ}
    (hg : ContDiff ℝ 2 g) {R B : ℝ} (hR : ∀ y, R < ‖y‖ → g y = 0)
    (hB : ∀ k ≤ 2, ∀ y, ‖iteratedFDeriv ℝ k g y‖ ≤ B) :
    ContDiff ℝ 2 (rieszForce s ⋆[smulBil d, volume] g) ∧
      ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (rieszForce s ⋆[smulBil d, volume] g) x‖ ≤
        B * (convConst d s R).toReal := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  have hK : LocallyIntegrable (rieszForce (d := d) s) (volume : Measure (Pos d)) :=
    locallyIntegrable_rieszForce hd s hsd
  have hcg : HasCompactSupport g := hasCompactSupport_of_far hR
  have hcont : ContDiff ℝ 2 (rieszForce s ⋆[smulBil d, volume] g) :=
    hcg.contDiff_convolution_right (smulBil d) (μ := (volume : Measure (Pos d))) hK hg
  refine ⟨hcont,fun k hk x => ?_⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact norm_rieszConv_le hd s hs hsd (smulBil d) norm_smulBil_le hB0
      (fun y => by have hh := hB 0 (by norm_num) y; rwa [norm_iteratedFDeriv_zero] at hh) hR x
  · exact gridConv_norm_order_one hd s hs hsd hg hR hB0 x (hB 1 (by norm_num))
  · exact gridConv_norm_order_two hd s hs hsd hg hR hB0 x (hB 2 (by norm_num))


end KineticRiesz.Impl.LaneF
