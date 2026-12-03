import Mathlib
import TerminalFieldCoulomb.Banuelos.EuclideanStrong
import TerminalFieldCoulomb.Banuelos.KernelRegularity
import TerminalFieldCoulomb.Banuelos.ConvolutionDuality

open MeasureTheory Set Metric Convolution ContinuousLinearMap
open scoped ENNReal

/-!
# Strong `(p,p)` bounds for all `p ≥ 2` on the class `L¹ ∩ L^p` (decision-independent part of Thm 7.2)

The `A16` G1 chain, on `EuclideanSpace ℝ (Fin n)` and for the Bochner convolution:
strong `(q,q)`, `1<q<2` for `K` and `K̃` (`strong_p_lt_two_euclid`) → strong `(p,p)`, `p ≥ 3`, by the
duality transfer `strong_of_dual` → strong `(3,3)` for `K̃` → weak `(3,3)` by Chebyshev →
Marcinkiewicz (class variant, `r = 3`) for `K̃` with a bound uniform on `q ∈ [3/2,2]` → duality back
for `p ∈ (2,3)`; `p = 2` from the `L²` hypothesis.
-/

namespace TerminalFieldCoulomb.Banuelos
variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The hypotheses on the kernel used by `weak_one_one_euclid` / `strong_p_lt_two_euclid`. -/
structure CZKernel (n : ℕ) (K : EuclideanSpace ℝ (Fin n) → ℝ) (A B : ℝ) : Prop where
  meas : Measurable K
  l2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞
  hA : 0 ≤ A
  hB : 0 ≤ B
  hL2 : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g volume → MemLp g 2 volume →
    eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume ≤ ENNReal.ofReal A * eLpNorm g 2 volume
  diff : ∀ X, X ≠ 0 → DifferentiableAt ℝ K X
  grad : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹

/-- A test function: bounded, measurable, supported in a ball. -/
def IsTest (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable g ∧ ∃ N : ℝ, ∀ x, |g x| ≤ N ∧ (N < ‖x‖ → g x = 0)

/-- Reflection preserves the kernel hypotheses (with the same constants); the `L²` bound for `K̃`
comes from the one for `K` by the duality transfer at `p = q = 2`. -/
theorem CZKernel.reflected {K : 𝔼 → ℝ} {A B : ℝ} (h : CZKernel n K A B) : CZKernel n (reflect K) A B where
  meas := measurable_reflect h.meas
  l2 := by rw [lintegral_enorm_sq_reflect]; exact h.l2
  hA := h.hA
  hB := h.hB
  hL2 := by
    intro g hg1 hg2
    have hdual : ∀ g' : 𝔼 → ℝ, Measurable g' →
        (∃ N : ℝ, ∀ x, |g' x| ≤ N ∧ (N < ‖x‖ → g' x = 0)) →
        eLpNorm (reflect (reflect K) ⋆[mul ℝ ℝ] g') (ENNReal.ofReal 2) volume ≤
          ENNReal.ofReal A * eLpNorm g' (ENNReal.ofReal 2) volume := by
      intro g' hg'm ⟨N, hN⟩
      rw [reflect_reflect]
      simpa using h.hL2 g' (memLp_one_iff_integrable.1 (memLp_of_test hg'm hN 1))
        (memLp_of_test hg'm hN 2)
    have := strong_of_dual (measurable_reflect h.meas) (by rw [lintegral_enorm_sq_reflect]; exact h.l2)
      Real.HolderConjugate.two_two h.hA hdual hg1.aestronglyMeasurable (memLp_one_iff_integrable.2 hg1)
      (by simpa using hg2)
    simpa using this
  diff := differentiableAt_reflect h.diff
  grad := reflect_grad_bound h.diff h.grad

theorem isTest_memLp {g : 𝔼 → ℝ} (hg : IsTest g) (r : ℝ≥0∞) : MemLp g r volume := by
  obtain ⟨hm, N, hN⟩ := hg
  exact memLp_of_test hm hN r

/-- The strong-type constant of `strong_p_lt_two_euclid`. -/
noncomputable def cLt (n : ℕ) (A B q : ℝ) : ℝ :=
  (q * (2 * weakConst n A B / (q - 1) + (2 * A) ^ (2:ℝ) / (2 - q))) ^ (1 / q)

theorem cLt_nonneg (n : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    0 ≤ cLt n A B q := by
  unfold cLt
  have := weakConst_nonneg n (A := A) hB
  have h1 : 0 < q - 1 := by linarith
  have h2 : 0 < 2 - q := by linarith
  exact Real.rpow_nonneg (by positivity) _

/-- Strong `(q,q)`, `1 < q < 2`, on test functions. -/
theorem test_bound_lt_two (hn : 0 < n) {K : 𝔼 → ℝ} {A B : ℝ} (h : CZKernel n K A B) {q : ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) {g : 𝔼 → ℝ} (hg : IsTest g) :
    eLpNorm (K ⋆[mul ℝ ℝ] g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (cLt n A B q) * eLpNorm g (ENNReal.ofReal q) volume :=
  strong_p_lt_two_euclid hn h.meas h.l2 h.hA h.hB h.hL2 h.diff h.grad hq1 hq2 hg.1
    (isTest_memLp hg 1) (isTest_memLp hg 2) (isTest_memLp hg _)

/-- Strong `(p,p)` for `K` from strong `(q,q)`, `q<2`, for `K̃` (duality transfer). -/
theorem strong_of_reflect_lt_two (hn : 0 < n) {K : 𝔼 → ℝ} {A B : ℝ} (hK : Measurable K)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) (hr : CZKernel n (reflect K) A B) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hq2 : q < 2) {f : 𝔼 → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hf1 : MemLp f 1 volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (cLt n A B q) * eLpNorm f (ENNReal.ofReal p) volume :=
  strong_of_dual hK hK2 hpq (cLt_nonneg n hr.hA hr.hB hpq.symm.lt hq2)
    (fun g hgm hgN => test_bound_lt_two hn hr hpq.symm.lt hq2 ⟨hgm, hgN⟩) hfm hf1 hfp

theorem holder_three : (3 : ℝ).HolderConjugate (3 / 2) := by
  have := Real.HolderConjugate.conjExponent (p := 3) (by norm_num)
  convert this using 1
  unfold Real.conjExponent
  norm_num

/-- Strong `(3,3)` for `K` on `L¹ ∩ L³` (constant `cLt n A B (3/2)`), from strong `(3/2,3/2)` for `K̃`. -/
theorem strong_three (hn : 0 < n) {K : 𝔼 → ℝ} {A B : ℝ} (hK : Measurable K)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) (hr : CZKernel n (reflect K) A B) {f : 𝔼 → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hf1 : MemLp f 1 volume)
    (hfp : MemLp f (ENNReal.ofReal 3) volume) :
    eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal 3) volume ≤
      ENNReal.ofReal (cLt n A B (3 / 2)) * eLpNorm f (ENNReal.ofReal 3) volume :=
  strong_of_reflect_lt_two hn hK hK2 hr holder_three (by norm_num) hfm hf1 hfp

/-- Chebyshev: a strong `(r,r)` bound gives the weak `(r,r)` bound. -/
theorem weak_of_strong {X : Type*} [MeasurableSpace X] {μ : Measure X} {F f : X → ℝ}
    (hF : AEStronglyMeasurable F μ) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : eLpNorm F (ENNReal.ofReal r) μ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal r) μ)
    (hf : AEStronglyMeasurable f μ) {t : ℝ} (ht : 0 < t) :
    μ {x | t < |F x|} ≤ ENNReal.ofReal ((C / t) ^ r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have key : ∀ g : X → ℝ, AEStronglyMeasurable g μ →
      ∫⁻ x, ‖g x‖ₑ ^ r ∂μ = eLpNorm g (ENNReal.ofReal r) μ ^ r := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 (by simp) hg, ENNReal.toReal_ofReal hr.le,
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  have hε0 : ENNReal.ofReal t ^ r ≠ 0 := (ENNReal.rpow_pos (by simpa using ht) (by simp)).ne'
  have hεtop : ENNReal.ofReal t ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top
  have h1 : μ {x | t < |F x|} ≤ (ENNReal.ofReal t ^ r)⁻¹ * ∫⁻ x, ‖F x‖ₑ ^ r ∂μ := by
    refine le_trans (measure_mono fun x hx => ?_)
      (meas_ge_le_inv_mul_lintegral μ (hF.enorm.pow_const r) hε0 hεtop)
    simp only [mem_setOf_eq] at hx ⊢
    refine ENNReal.rpow_le_rpow ?_ hr.le
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx.le
  refine h1.trans ?_
  rw [key F hF]
  have h2 : eLpNorm F (ENNReal.ofReal r) μ ^ r ≤ ENNReal.ofReal C ^ r * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
    rw [key f hf, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    exact ENNReal.rpow_le_rpow h hr.le
  calc (ENNReal.ofReal t ^ r)⁻¹ * eLpNorm F (ENNReal.ofReal r) μ ^ r
      ≤ (ENNReal.ofReal t ^ r)⁻¹ * (ENNReal.ofReal C ^ r * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ) := by gcongr
    _ = ENNReal.ofReal ((C / t) ^ r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ENNReal.ofReal_div_of_pos ht,
          ENNReal.div_rpow_of_nonneg _ _ hr.le, div_eq_mul_inv]
        ring

/-- The Marcinkiewicz constant for interpolation between weak `(1,1)` and weak `(3,3)`. -/
noncomputable def cMar3 (n : ℕ) (A B C3 q : ℝ) : ℝ :=
  (q * (2 * weakConst n A B / (q - 1) + (2 * C3) ^ (3:ℝ) / (3 - q))) ^ (1 / q)

/-- **Marcinkiewicz interpolation with `r = 3`** on the class `L¹ ∩ L³` (measurable), for a kernel with
weak `(1,1)` (from the hypotheses) and a strong `(3,3)` bound `C3` on `L¹ ∩ L³`; evaluated on test functions. -/
theorem marc_three_test (hn : 0 < n) {K : 𝔼 → ℝ} {A B C3 : ℝ} (h : CZKernel n K A B) (hC3 : 0 ≤ C3)
    (h3 : ∀ f : 𝔼 → ℝ, AEStronglyMeasurable f volume → MemLp f 1 volume →
      MemLp f (ENNReal.ofReal 3) volume →
      eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal 3) volume ≤
        ENNReal.ofReal C3 * eLpNorm f (ENNReal.ofReal 3) volume)
    {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) {g : 𝔼 → ℝ} (hg : IsTest g) :
    eLpNorm (K ⋆[mul ℝ ℝ] g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (cMar3 n A B C3 q) * eLpNorm g (ENNReal.ofReal q) volume := by
  have hint : ∀ g : 𝔼 → ℝ, MemLp g 1 volume → Integrable g volume :=
    fun g hg => memLp_one_iff_integrable.1 hg
  have hconv : ∀ g : 𝔼 → ℝ, Measurable g → AEStronglyMeasurable (K ⋆[mul ℝ ℝ] g) volume :=
    fun g hgm => h.meas.aestronglyMeasurable.convolution (mul ℝ ℝ) hgm.aestronglyMeasurable
  refine marcinkiewicz_interpolation_class
    (fun g : 𝔼 → ℝ => Measurable g ∧ MemLp g 1 volume ∧ MemLp g (ENNReal.ofReal 3) volume)
    ?_ volume volume (fun g => K ⋆[mul ℝ ℝ] g) (weakConst n A B) C3 q 3 (weakConst_nonneg n h.hB) hC3 hq1 hq3
    ?_ ?_ ?_ g ⟨hg.1, isTest_memLp hg 1, isTest_memLp hg _⟩ hg.1 (isTest_memLp hg _)
    (hconv g hg.1).aemeasurable
  · intro g ⟨hgm, hg1, hg2⟩ t ht
    have hm1 : Measurable fun x => if t < |g x| then g x else 0 :=
      Measurable.ite (measurableSet_lt measurable_const hgm.abs) hgm measurable_const
    have hm2 : Measurable fun x => if t < |g x| then 0 else g x :=
      Measurable.ite (measurableSet_lt measurable_const hgm.abs) measurable_const hgm
    have hle1 : ∀ x, ‖(if t < |g x| then g x else 0)‖ ≤ ‖g x‖ := fun x => by
      split_ifs <;> simp
    have hle2 : ∀ x, ‖(if t < |g x| then 0 else g x)‖ ≤ ‖g x‖ := fun x => by
      split_ifs <;> simp
    exact ⟨⟨hm1, hg1.of_le hm1.aestronglyMeasurable (Filter.Eventually.of_forall hle1),
        hg2.of_le hm1.aestronglyMeasurable (Filter.Eventually.of_forall hle1)⟩,
      ⟨hm2, hg1.of_le hm2.aestronglyMeasurable (Filter.Eventually.of_forall hle2),
        hg2.of_le hm2.aestronglyMeasurable (Filter.Eventually.of_forall hle2)⟩⟩
  · intro g g₁ g₂ ⟨hgm, hg1, hg2⟩ ⟨hm1, h11, h12⟩ ⟨hm2, h21, h22⟩ hsum _ _
    have i1 := hint g₁ h11
    have i2 := hint g₂ h21
    filter_upwards [ae_integrable_kernel_mul_euclid h.meas.aestronglyMeasurable h.l2 i1.1 i1.2.ne,
      ae_integrable_kernel_mul_euclid h.meas.aestronglyMeasurable h.l2 i2.1 i2.2.ne] with x hx1 hx2
    simp only [conv_eq_integral_euclid]
    have : ∫ y, K (x - y) * g y = (∫ y, K (x - y) * g₁ y) + ∫ y, K (x - y) * g₂ y := by
      rw [← integral_add hx1 hx2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hsum y]; ring
    rw [this]; exact abs_add_le _ _
  · intro g ⟨hgm, hg1, hg2⟩ _ α hα
    exact weak_one_one_euclid hn h.meas h.l2 h.hA h.hB h.hL2 h.diff h.grad (hint g hg1) hα
  · intro g ⟨hgm, hg1, hg2⟩ hgr α hα
    have hw := weak_of_strong (hconv g hgm) (r := 3) (C := C3) (by norm_num) hC3
      (by simpa using h3 g hgm.aestronglyMeasurable hg1 hg2) hgm.aestronglyMeasurable hα
    exact hw

theorem conj_eq {p : ℝ} : p.conjExponent = p / (p - 1) := rfl

theorem rpow_inv_le_one_add {X q : ℝ} (hX : 0 ≤ X) (hq : 1 ≤ q) : X ^ (1 / q) ≤ 1 + X := by
  have hs : 0 ≤ 1 / q := by positivity
  have hs1 : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
  by_cases hX1 : X ≤ 1
  · linarith [Real.rpow_le_one hX hX1 hs]
  · push_neg at hX1
    have := Real.rpow_le_rpow_of_exponent_le hX1.le hs1
    rw [Real.rpow_one] at this
    linarith

/-- Strong `(p,p)` for `2 < p < 3` on `L¹ ∩ L^p`: duality for `K̃` at `q = p' ∈ (3/2,2)`, where `K̃` is
interpolated between weak `(1,1)` and weak `(3,3)`. -/
theorem strong_mid (hn : 0 < n) {K : 𝔼 → ℝ} {A B : ℝ} (h : CZKernel n K A B) {p : ℝ}
    (hp2 : 2 < p) (hp3 : p < 3) {f : 𝔼 → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hf1 : MemLp f 1 volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (cMar3 n A B (cLt n A B (3 / 2)) (p.conjExponent)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent (by linarith)
  have hp1 : 0 < p - 1 := by linarith
  have hq : p.conjExponent = p / (p - 1) := conj_eq
  have hq1 : 1 < p.conjExponent := hpq.symm.lt
  have hq3 : p.conjExponent < 3 := by
    rw [hq, div_lt_iff₀ hp1]; linarith
  have hC3 : 0 ≤ cLt n A B (3 / 2) := cLt_nonneg n h.hA h.hB (by norm_num) (by norm_num)
  have hr := h.reflected
  have hrr : CZKernel n (reflect (reflect K)) A B := by rw [reflect_reflect]; exact h
  have h3 : ∀ g : 𝔼 → ℝ, AEStronglyMeasurable g volume → MemLp g 1 volume →
      MemLp g (ENNReal.ofReal 3) volume →
      eLpNorm (reflect K ⋆[mul ℝ ℝ] g) (ENNReal.ofReal 3) volume ≤
        ENNReal.ofReal (cLt n A B (3 / 2)) * eLpNorm g (ENNReal.ofReal 3) volume :=
    fun g hgm hg1 hg3 => strong_three hn hr.meas hr.l2 hrr hgm hg1 hg3
  have hnn : 0 ≤ cMar3 n A B (cLt n A B (3 / 2)) p.conjExponent := by
    unfold cMar3
    have := weakConst_nonneg n (A := A) h.hB
    have h1 : 0 < p.conjExponent - 1 := by linarith
    have h2 : 0 < 3 - p.conjExponent := by linarith
    exact Real.rpow_nonneg (by positivity) _
  exact strong_of_dual h.meas h.l2 hpq hnn
    (fun g hgm hgN => marc_three_test hn hr hC3 h3 hq1 hq3 ⟨hgm, hgN⟩) hfm hf1 hfp

/-- Uniformity of the interpolation constant on `q ∈ [3/2, 2]`. -/
theorem cMar3_le {n : ℕ} {A B C3 q : ℝ} (hB : 0 ≤ B) (hC3 : 0 ≤ C3) (hq1 : 3 / 2 ≤ q) (hq2 : q ≤ 2) :
    cMar3 n A B C3 q ≤ 1 + 2 * (4 * weakConst n A B + (2 * C3) ^ 3) := by
  have hW : 0 ≤ weakConst n A B := weakConst_nonneg n (A := A) hB
  unfold cMar3
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 0 < q - 1 := by linarith
  have h2 : 0 < 3 - q := by linarith
  have hC : 0 ≤ (2 * C3) ^ 3 := by positivity
  have e1 : 2 * weakConst n A B / (q - 1) ≤ 4 * weakConst n A B := by
    rw [div_le_iff₀ h1]; nlinarith
  have e2 : (2 * C3) ^ 3 / (3 - q) ≤ (2 * C3) ^ 3 := by
    rw [div_le_iff₀ h2]; nlinarith
  refine (rpow_inv_le_one_add (by positivity) (by linarith)).trans ?_
  have : q * (2 * weakConst n A B / (q - 1) + (2 * C3) ^ 3 / (3 - q)) ≤
      2 * (4 * weakConst n A B + (2 * C3) ^ 3) := by
    have hs : 0 ≤ 2 * weakConst n A B / (q - 1) + (2 * C3) ^ 3 / (3 - q) := by positivity
    calc q * _ ≤ 2 * (2 * weakConst n A B / (q - 1) + (2 * C3) ^ 3 / (3 - q)) :=
          mul_le_mul_of_nonneg_right hq2 hs
      _ ≤ _ := by linarith
  linarith

/-- Linear growth of the `p ≥ 3` constant: `q = p' ≤ 3/2`, `1/(q-1) = p - 1`. -/
theorem cLt_le {n : ℕ} {A B p : ℝ} (hB : 0 ≤ B) (hp : 3 ≤ p) :
    cLt n A B p.conjExponent ≤ 1 + (3 * weakConst n A B + 6 * A ^ 2) * (p - 1) := by
  have hW : 0 ≤ weakConst n A B := weakConst_nonneg n (A := A) hB
  have hp1 : 0 < p - 1 := by linarith
  have hq : p.conjExponent = p / (p - 1) := conj_eq
  have hq1 : p.conjExponent - 1 = 1 / (p - 1) := by rw [hq]; field_simp; ring
  have hq2 : p.conjExponent ≤ 3 / 2 := by rw [hq, div_le_iff₀ hp1]; linarith
  have hq0 : 1 < p.conjExponent := by rw [hq, lt_div_iff₀ hp1]; linarith
  unfold cLt
  rw [Real.rpow_two]
  have hA2 : 0 ≤ (2 * A) ^ 2 := by positivity
  have e1 : 2 * weakConst n A B / (p.conjExponent - 1) = 2 * weakConst n A B * (p - 1) := by
    rw [hq1]; field_simp
  have h2 : 0 < 2 - p.conjExponent := by linarith
  have e2 : (2 * A) ^ 2 / (2 - p.conjExponent) ≤ 2 * (2 * A) ^ 2 := by
    rw [div_le_iff₀ h2]; nlinarith
  refine (rpow_inv_le_one_add (by positivity) hq0.le).trans ?_
  have hs : 0 ≤ 2 * weakConst n A B * (p - 1) + (2 * A) ^ 2 / (2 - p.conjExponent) := by positivity
  have : p.conjExponent * (2 * weakConst n A B / (p.conjExponent - 1) + (2 * A) ^ 2 / (2 - p.conjExponent)) ≤
      (3 * weakConst n A B + 6 * A ^ 2) * (p - 1) := by
    rw [e1]
    calc _ ≤ (3 / 2) * (2 * weakConst n A B * (p - 1) + (2 * A) ^ 2 / (2 - p.conjExponent)) :=
          mul_le_mul_of_nonneg_right hq2 hs
      _ ≤ (3 / 2) * (2 * weakConst n A B * (p - 1) + 2 * (2 * A) ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg A, mul_nonneg hW hp1.le]
  linarith

/-- The final class constant, depending only on `n`, `A` (Fourier bound) and `B` (gradient bound). -/
noncomputable def cFin (n : ℕ) (A B : ℝ) : ℝ :=
  A + 1 + 2 * (4 * weakConst n A B + (2 * cLt n A B (3 / 2)) ^ 3) + 3 * weakConst n A B + 6 * A ^ 2

/-- **Class-level strong bound for all `p ≥ 2`**: `‖K ⋆ f‖_p ≤ C (p-1) ‖f‖_p` for `f ∈ L¹ ∩ L^p`
(Bochner convolution; `f` a.e.-strongly measurable), `C = cFin n A B`. -/
theorem strong_class_ge_two (hn : 0 < n) {K : 𝔼 → ℝ} {A B : ℝ} (h : CZKernel n K A B) {p : ℝ}
    (hp : 2 ≤ p) {f : 𝔼 → ℝ} (hfm : AEStronglyMeasurable f volume) (hf1 : MemLp f 1 volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (cFin n A B * (p - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hW : 0 ≤ weakConst n A B := weakConst_nonneg n (A := A) h.hB
  have hC3 : 0 ≤ cLt n A B (3 / 2) := cLt_nonneg n h.hA h.hB (by norm_num) (by norm_num)
  have hX : 0 ≤ (2 * cLt n A B (3 / 2)) ^ 3 := by positivity
  have hA2 : 0 ≤ A ^ 2 := by positivity
  have hA0 := h.hA
  have hF1 : 1 ≤ cFin n A B := by unfold cFin; linarith
  have hF0 : 0 ≤ cFin n A B := by linarith
  rcases hp.eq_or_lt with hp2 | hp2
  · subst hp2
    have := h.hL2 f (memLp_one_iff_integrable.1 hf1) (by simpa using hfp)
    simp only [ENNReal.ofReal_ofNat] at hfp ⊢
    refine this.trans ?_
    gcongr
    have : A ≤ cFin n A B := by unfold cFin; linarith
    linarith
  · rcases lt_or_ge p 3 with hp3 | hp3
    · refine (strong_mid hn h hp2 hp3 hfm hf1 hfp).trans ?_
      gcongr
      have hq2 : p.conjExponent < 2 := by
        rw [conj_eq, div_lt_iff₀ (by linarith)]; linarith
      have hq3 : 3 / 2 < p.conjExponent := by
        rw [conj_eq, lt_div_iff₀ (by linarith)]; linarith
      refine (cMar3_le h.hB hC3 hq3.le hq2.le).trans ?_
      have : 1 + 2 * (4 * weakConst n A B + (2 * cLt n A B (3 / 2)) ^ 3) ≤ cFin n A B := by
        unfold cFin; linarith
      nlinarith
    · have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent (by linarith)
      have hq2 : p.conjExponent < 2 := by
        rw [conj_eq, div_lt_iff₀ (by linarith)]; linarith
      refine (strong_of_reflect_lt_two hn h.meas h.l2 h.reflected hpq hq2 hfm hf1 hfp).trans ?_
      gcongr
      refine (cLt_le h.hB hp3).trans ?_
      have : 1 + 3 * weakConst n A B + 6 * A ^ 2 ≤ cFin n A B := by
        unfold cFin; linarith
      have hs : 0 ≤ 3 * weakConst n A B + 6 * A ^ 2 := by positivity
      nlinarith

end TerminalFieldCoulomb.Banuelos
