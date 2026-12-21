module

public import KineticRiesz.Impl.LaneG.FailEntLowerTriple
public import KineticRiesz.LaneG.FailureDataReg

/-!
# th:failure (iv), node Fiv2 (part d5-4): the `d = 1` lower-bound assembly under `IsFailData1Reg`

Source: sec:jointentropy, l.6434-6469, for triples (`m = 3`, `d = 1`, `0 < s < 1`), with
`f° = law(C, P + U₋)` (eq:fixed, l.6139-6144): `f°(x, v) = r_C(|x|) · (1/3) Σ_a ∫ r_P(|v - U_a(Y)|) χ(Y) dY`.

* `tripleKernel_eq`, `measurable_tripleKernel`, `integrable_tripleKernel`: the kernel
  `(v, Y) ↦ r_P(|v - U_a(Y)|) χ(Y)` is measurable and integrable, given that `U_a` is continuous on
  `tsupport χ` (`IsFailData1Reg`, LANES 37; this is where the predicate enters);
* `integral_tripleVel`: each velocity factor integrates to `1` (Fubini + translation invariance);
* `failF_triple_isProbDensity_of_reg`: `IsProbDensity (failF δ s)` for `d = 1`;
* `klDiv_failLaw_ge_triple_of_reg`: the lower half of I4-J+ for `d = 1` at `f = failF δ s`
  (instance of the unconditional `klDiv_failLaw_ge_triple`).

Distinct names (`_of_reg`): the premise `IsFailData1Reg d s δ` is the accepted `d = 1` regularity
predicate (STATEMENT_DECISIONS §IsFailData1Reg; burden on F5 / sub-chain (i), D). Never a provider;
not counted (LANES 36). No other premise beyond the theorem's range and `IsFailData`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- The kernel only sees `U_a` on `tsupport χ`. -/
theorem tripleKernel_eq {s : ℝ} (δ : FailData d) (a : Fin 3) :
    (fun q : Pos d × Config d 2 => δ.rP ‖q.1 - tripleU s (meanZeroLift q.2) a‖ * δ.χ q.2) =
      fun q => δ.rP ‖q.1 - (open Classical in (tsupport δ.χ).piecewise
        (fun Y => tripleU s (meanZeroLift Y) a) (fun _ => (0 : Pos d))) q.2‖ * δ.χ q.2 := by
  classical
  funext q
  by_cases hq : q.2 ∈ tsupport δ.χ
  · simp only [Set.piecewise_eq_of_mem _ _ _ hq]
  · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, mul_zero]

theorem measurable_tripleKernel {s : ℝ} {δ : FailData d} (hd1 : d = 1) (hδ : IsFailData d s δ)
    (hreg : IsFailData1Reg d s δ) (a : Fin 3) :
    Measurable (fun q : Pos d × Config d 2 =>
      δ.rP ‖q.1 - tripleU s (meanZeroLift q.2) a‖ * δ.χ q.2) := by
  classical
  obtain ⟨hχc, -, -, -⟩ := chi_facts hd1 hδ
  obtain ⟨-, -, -, hPs, -⟩ := hδ
  have hU : Measurable ((tsupport δ.χ).piecewise (fun Y => tripleU s (meanZeroLift Y) a)
      (fun _ => (0 : Pos d))) :=
    (hreg a).measurable_piecewise continuousOn_const (isClosed_tsupport _).measurableSet
  rw [tripleKernel_eq δ a]
  exact (hPs.continuous.measurable.comp (measurable_fst.sub (hU.comp measurable_snd))).mul
    (hχc.measurable.comp measurable_snd)

theorem integrable_tripleKernel {s : ℝ} {δ : FailData d} (hd1 : d = 1) (hδ : IsFailData d s δ)
    (hreg : IsFailData1Reg d s δ) (a : Fin 3) :
    Integrable (fun q : Pos d × Config d 2 =>
      δ.rP ‖q.1 - tripleU s (meanZeroLift q.2) a‖ * δ.χ q.2)
      ((volume : Measure (Pos d)).prod (volume : Measure (Config d 2))) := by
  obtain ⟨hχc, hχ0, -, hχcs⟩ := chi_facts hd1 hδ
  obtain ⟨Mc, Mp, -, hMp0, -, hMp⟩ := exists_bound_rC_rP hδ
  have := isFiniteMeasureOnCompacts_config (d := d) 2
  have hχi : Integrable δ.χ := hχc.integrable_of_hasCompactSupport hχcs
  obtain ⟨CU, hCU⟩ := hχcs.isCompact.exists_bound_of_continuousOn (hreg a)
  have hP0 : ∀ v : Pos d, δ.ρP ≤ ‖v‖ → δ.rP ‖v‖ = 0 := hδ.2.2.2.2.2.2.2.1
  set R := δ.ρP + CU with hR
  have hball : Integrable ((Metric.closedBall (0 : Pos d) R).indicator fun _ => Mp) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall (0 : Pos d) R).measure_lt_top.ne)
  refine (hball.mul_prod hχi).mono' (measurable_tripleKernel hd1 hδ hreg a).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rP_nonneg hδ _) (hχ0 _))]
  by_cases hq : q.2 ∈ tsupport δ.χ
  · refine mul_le_mul_of_nonneg_right ?_ (hχ0 _)
    by_cases hv : ‖q.1‖ ≤ R
    · rw [Set.indicator_of_mem (by rwa [Metric.mem_closedBall, dist_zero_right])]
      exact hMp _
    · rw [Set.indicator_of_notMem (by rwa [Metric.mem_closedBall, dist_zero_right]), hP0]
      have h1 := hCU q.2 hq
      have h2 := norm_sub_norm_le q.1 (tripleU s (meanZeroLift q.2) a)
      push Not at hv
      linarith
  · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, mul_zero]

/-- Each velocity factor of `f°` integrates to `1`. -/
theorem integral_tripleVel {s : ℝ} {δ : FailData d} (hd1 : d = 1) (hδ : IsFailData d s δ)
    (hreg : IsFailData1Reg d s δ) (a : Fin 3) :
    Integrable (fun v : Pos d => ∫ Y, δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) ∧
      ∫ v : Pos d, (∫ Y, δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) = 1 := by
  obtain ⟨-, -, hχ1, -⟩ := chi_facts hd1 hδ
  have hP1 : (∫ v : Pos d, δ.rP ‖v‖) = 1 := hδ.2.2.2.2.2.2.2.2.2.1
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have hK := integrable_tripleKernel hd1 hδ hreg a
  refine ⟨hK.integral_prod_left, ?_⟩
  have hsw := integral_integral_swap (f := fun (v : Pos d) (Y : Config d 2) =>
    δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) hK
  rw [hsw]
  have hin : ∀ Y : Config d 2,
      (∫ v : Pos d, δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) = δ.χ Y := by
    intro Y
    rw [integral_mul_const,
      integral_sub_right_eq_self (fun v : Pos d => δ.rP ‖v‖) (tripleU s (meanZeroLift Y) a),
      hP1, one_mul]
  simp_rw [hin]
  exact hχ1

/-- `f°` is a probability density for `d = 1`, given `IsFailData1Reg`. -/
theorem failF_triple_isProbDensity_of_reg {s : ℝ} {δ : FailData d} (hd1 : d = 1)
    (hδ : IsFailData d s δ) (hreg : IsFailData1Reg d s δ) : IsProbDensity (failF δ s) := by
  have hd : ¬ 2 ≤ d := by omega
  obtain ⟨-, hχ0, -, -⟩ := chi_facts hd1 hδ
  have hCs := hδ.2.2.1
  have hC0 := hδ.2.2.2.2.2.1
  have hC1 : (∫ x : Pos d, δ.rC ‖x‖) = 1 := hδ.2.2.2.2.2.2.2.2.1
  have hrCi : Integrable (fun x : Pos d => δ.rC ‖x‖) :=
    hCs.continuous.integrable_of_hasCompactSupport (hasCompactSupport_rad_norm hC0)
  set J : Pos d → ℝ := fun v =>
    (3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ * δ.χ Y with hJ
  have hJi : Integrable J :=
    (integrable_finsetSum _ fun a _ => (integral_tripleVel hd1 hδ hreg a).1).const_mul _
  have hJ1 : ∫ v, J v = 1 := by
    rw [hJ, integral_const_mul, integral_finsetSum _ fun a _ => (integral_tripleVel hd1 hδ hreg a).1]
    simp only [(integral_tripleVel hd1 hδ hreg _).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hF : failF δ s = fun z : Phase d => δ.rC ‖z.1‖ * J z.2 := by
    funext z; simp only [failF, hd, ite_false, hJ]
  refine ⟨fun z => ?_, ?_, ?_⟩
  · rw [hF]
    exact mul_nonneg (rC_nonneg hδ _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ => integral_nonneg fun Y => mul_nonneg (rP_nonneg hδ _) (hχ0 Y)))
  · rw [hF, Measure.volume_eq_prod]
    exact hrCi.mul_prod hJi
  · rw [hF, Measure.volume_eq_prod]
    beta_reduce
    rw [integral_prod_mul (fun x : Pos d => δ.rC ‖x‖) J, hC1, hJ1, one_mul]

/-- The lower half of I4-J+ for triples (`d = 1`) at `f = failF δ s`, under `IsFailData1Reg`
(distinct name; never a provider; LANES 36/37). -/
theorem klDiv_failLaw_ge_triple_of_reg (δ : FailData d) {s lam : ℝ} (hd : ¬ 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ) (hreg : IsFailData1Reg d s δ) :
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) - ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) ≤
        klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) := by
  have hd1 := eq_one_of_triple hd hs hsd
  exact klDiv_failLaw_ge_triple δ hd hs hsd hlam hδ
    (failF_triple_isProbDensity_of_reg hd1 hδ hreg) (exists_failF_le_triple hd1 hδ)

end KineticRiesz.Impl.LaneG.FailEnt
