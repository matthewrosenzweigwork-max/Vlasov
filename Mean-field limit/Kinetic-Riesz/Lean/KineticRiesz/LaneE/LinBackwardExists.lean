module

public import KineticRiesz.LaneE.BC1
public import KineticRiesz.LaneE.SourceMeas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# linBackward#exists (l.3257-3266): Neumann series in `C_b^1`

Iterates `V₀(a,z) = g(Z_{t,a} z)`, `V_{n+1}(a,z) = ∫_a^t (B_b V_n(b))(Z_{b,a} z) db` (times clamped).
`B_b` is `linSource K (f b)`. By linBackward_BC1 it maps `C_b^1` to `C_b^1` with constant `C1`, and
`Z_{b,a}` has derivative bounded by `CZ` (linBackward_flowC1). Hence
`‖V_n(a)‖_{C_b^1} ≤ N (C1 max(1,CZ) (t-a))^n / n!`. Differentiation under the integral uses
`hasFDerivAt_integral_of_dominated_of_fderiv_le`. Measurability in time of the derivative uses
Carathéodory joint measurability plus difference quotients and a basis. The sum `G = Σ V_n` is
`C^1` (`hasFDerivAt_tsum`), and the Duhamel identity passes to the limit by dominated convergence.
`linSource` commutes with uniformly summable series (dominated convergence, linBackward_B0).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Interval

namespace KineticRiesz.LaneE.Ex

/-- Derivatives of a Carathéodory family of differentiable maps are jointly measurable. -/
theorem measurable_fderiv_of_jointly {α : Type*} [MeasurableSpace α] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {Φ : α → E → F}
    (hm : Measurable fun p : α × E => Φ p.1 p.2) (hd : ∀ b, Differentiable ℝ (Φ b)) :
    Measurable fun p : α × E => fderiv ℝ (Φ p.1) p.2 := by
  set bs := Module.finBasis ℝ E with hbs
  set c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (bs.coord i) with hc
  have hrep : ∀ L : E →L[ℝ] F, L = ∑ i, (c i).smulRight (L (bs i)) := by
    intro L
    ext v
    rw [sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, hc, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    nth_rewrite 1 [← bs.sum_repr v]
    rw [map_sum]
    simp only [map_smul]
  have happ : ∀ v : E, Measurable fun p : α × E => fderiv ℝ (Φ p.1) p.2 v := by
    intro v
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : α × E) =>
      ((n : ℝ) + 1) • (Φ p.1 (p.2 + ((n : ℝ) + 1)⁻¹ • v) - Φ p.1 p.2)) (fun n => ?_) ?_
    · exact ((hm.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hm).const_smul _
    · refine tendsto_pi_nhds.2 fun p => ?_
      refine ((hd p.1 p.2).hasFDerivAt.lim v ?_)
      refine tendsto_norm_atTop_atTop.comp ?_
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have : (fun p : α × E => fderiv ℝ (Φ p.1) p.2) =
      fun p => ∑ i, (c i).smulRight (fderiv ℝ (Φ p.1) p.2 (bs i)) := funext fun p => hrep _
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E F (c i)).continuous.measurable.comp (happ (bs i))

/-- The clamp to `[0,t]`. -/
def clp (t : ℝ) (b : ℝ) : ℝ := max 0 (min t b)

theorem clp_mem {t : ℝ} (ht : 0 ≤ t) (b : ℝ) : clp t b ∈ Icc (0 : ℝ) t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

theorem clp_of_mem {t b : ℝ} (hb : b ∈ Icc (0 : ℝ) t) : clp t b = b := by
  unfold clp; rw [min_eq_right hb.2, max_eq_right hb.1]

theorem continuous_clp (t : ℝ) : Continuous (clp t) :=
  continuous_const.max (continuous_const.min continuous_id)

section Step

variable {d : ℕ} {t : ℝ} {S : ℝ → (Phase d → ℝ) → Phase d → ℝ}
  {Z : ℝ → ℝ → Phase d → Phase d} {C1 CZ : ℝ}

/-- The Duhamel operator `(𝒱H)(a,z) = ∫_a^t S_b H_b (Z_{b,a} z) db` (times clamped to `[0,t]`). -/
def opV (t : ℝ) (S : ℝ → (Phase d → ℝ) → Phase d → ℝ) (Z : ℝ → ℝ → Phase d → Phase d)
    (H : ℝ → Phase d → ℝ) (a : ℝ) (z : Phase d) : ℝ :=
  ∫ b in a..t, S (clp t b) (H (clp t b)) (Z (clp t b) a z)

theorem jointly_S (ht : 0 ≤ t)
    (hS1 : ∀ b ∈ Icc (0 : ℝ) t, ∀ h : Phase d → ℝ, ContDiff ℝ 1 h → ∀ M : ℝ,
      (∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) → ContDiff ℝ 1 (S b h) ∧
        ∀ z, |S b h z| ≤ C1 * M ∧ ‖fderiv ℝ (S b h) z‖ ≤ C1 * M)
    (hSm : ∀ H : ℝ → Phase d → ℝ, Measurable (Function.uncurry H) → ∀ y,
      Measurable fun b => S b (H b) y)
    {H : ℝ → Phase d → ℝ} (hHm : Measurable (Function.uncurry H)) {ψ : ℝ → ℝ}
    (hH : ∀ b ∈ Icc (0 : ℝ) t, ContDiff ℝ 1 (H b) ∧
      ∀ z, |H b z| ≤ ψ b ∧ ‖fderiv ℝ (H b) z‖ ≤ ψ b) :
    (∀ b, ContDiff ℝ 1 (S (clp t b) (H (clp t b)))) ∧
    Measurable (fun p : ℝ × Phase d => S (clp t p.1) (H (clp t p.1)) p.2) ∧
    Measurable (fun p : ℝ × Phase d => fderiv ℝ (S (clp t p.1) (H (clp t p.1))) p.2) := by
  have hC : ∀ b, ContDiff ℝ 1 (S (clp t b) (H (clp t b))) := fun b =>
    (hS1 _ (clp_mem ht b) _ (hH _ (clp_mem ht b)).1 _ (hH _ (clp_mem ht b)).2).1
  have hHc : Measurable (Function.uncurry fun b => H (clp t b)) :=
    hHm.comp (((continuous_clp t).measurable.comp measurable_fst).prodMk measurable_snd)
  have hm1 : ∀ y, Measurable fun b => S (clp t b) (H (clp t b)) y := fun y =>
    (hSm H hHm y).comp (continuous_clp t).measurable
  have hJ : Measurable (fun p : ℝ × Phase d => S (clp t p.1) (H (clp t p.1)) p.2) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun (y : Phase d) (b : ℝ) => S (clp t b) (H (clp t b)) y)
      (fun b => (hC b).continuous) hm1
    exact h.comp measurable_swap
  refine ⟨hC, hJ, ?_⟩
  exact measurable_fderiv_of_jointly (Φ := fun b y => S (clp t b) (H (clp t b)) y) hJ
    fun b => (hC b).differentiable one_ne_zero

/-- Joint measurability of `(a, z) ↦ ∫_a^t F(a,z,b) db` for jointly measurable `F`. -/
theorem measurable_intervalIntegral_param {X : Type*} [MeasurableSpace X] {t : ℝ}
    {F : ℝ × X → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable fun p : ℝ × X => ∫ b in p.1..t, F p b := by
  have hA : Measurable fun p : ℝ × X => ∫ b in Ioc p.1 t, F p b := by
    have hset : MeasurableSet {q : (ℝ × X) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ t} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have h1 : StronglyMeasurable fun q : (ℝ × X) × ℝ =>
        {q : (ℝ × X) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ t}.indicator (Function.uncurry F) q :=
      (hF.indicator hset).stronglyMeasurable
    have h2 := h1.integral_prod_right' (ν := volume)
    convert h2.measurable using 1
    funext p
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  have hB : Measurable fun p : ℝ × X => ∫ b in Ioc t p.1, F p b := by
    have hset : MeasurableSet {q : (ℝ × X) × ℝ | t < q.2 ∧ q.2 ≤ q.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have h1 : StronglyMeasurable fun q : (ℝ × X) × ℝ =>
        {q : (ℝ × X) × ℝ | t < q.2 ∧ q.2 ≤ q.1.1}.indicator (Function.uncurry F) q :=
      (hF.indicator hset).stronglyMeasurable
    have h2 := h1.integral_prod_right' (ν := volume)
    convert h2.measurable using 1
    funext p
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact hA.sub hB


/-- Algebra of the Neumann bound: `∫_a^t C·N(C(t-b))^n/n! db = N(C(t-a))^{n+1}/(n+1)!`. -/
theorem integral_neumann (t a C N : ℝ) (n : ℕ) :
    ∫ b in a..t, C * (N * (C * (t - b)) ^ n / n.factorial) =
      N * (C * (t - a)) ^ (n + 1) / (n + 1).factorial := by
  have h := integral_const_mul_sub_pow t a (C * N * C ^ n / n.factorial) 1 n
  have e : ∀ b : ℝ, C * (N * (C * (t - b)) ^ n / n.factorial) =
      C * N * C ^ n / n.factorial * (1 * (t - b) ^ n) := fun b => by rw [mul_pow]; ring
  simp_rw [e, h]
  rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem step (ht : 0 ≤ t) (hC1 : 0 ≤ C1)
    (hS1 : ∀ b ∈ Icc (0 : ℝ) t, ∀ h : Phase d → ℝ, ContDiff ℝ 1 h → ∀ M : ℝ,
      (∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) → ContDiff ℝ 1 (S b h) ∧
        ∀ z, |S b h z| ≤ C1 * M ∧ ‖fderiv ℝ (S b h) z‖ ≤ C1 * M)
    (hSm : ∀ H : ℝ → Phase d → ℝ, Measurable (Function.uncurry H) → ∀ y,
      Measurable fun b => S b (H b) y)
    (hZ1 : ∀ b a, ContDiff ℝ 1 (Z b a) ∧ ∀ z, ‖fderiv ℝ (Z b a) z‖ ≤ CZ)
    (hZc : Continuous fun p : ℝ × ℝ × Phase d => Z p.1 p.2.1 p.2.2)
    {H : ℝ → Phase d → ℝ} (hHm : Measurable (Function.uncurry H)) {N : ℝ} (hN : 0 ≤ N) (n : ℕ)
    (hH : ∀ b ∈ Icc (0 : ℝ) t, ContDiff ℝ 1 (H b) ∧ ∀ z,
      |H b z| ≤ N * (C1 * max 1 CZ * (t - b)) ^ n / n.factorial ∧
      ‖fderiv ℝ (H b) z‖ ≤ N * (C1 * max 1 CZ * (t - b)) ^ n / n.factorial) :
    Measurable (Function.uncurry (opV t S Z H)) ∧ ∀ a ∈ Icc (0 : ℝ) t,
      ContDiff ℝ 1 (opV t S Z H a) ∧ ∀ z,
        |opV t S Z H a z| ≤ N * (C1 * max 1 CZ * (t - a)) ^ (n + 1) / (n + 1).factorial ∧
        ‖fderiv ℝ (opV t S Z H a) z‖ ≤
          N * (C1 * max 1 CZ * (t - a)) ^ (n + 1) / (n + 1).factorial := by
  set C : ℝ := C1 * max 1 CZ with hCdef
  have hC0 : 0 ≤ C := mul_nonneg hC1 (le_trans zero_le_one (le_max_left _ _))
  set ψ : ℝ → ℝ := fun b => N * (C * (t - b)) ^ n / n.factorial with hψ
  have hψc : Continuous ψ := by
    simp only [hψ]; fun_prop
  have hψ0 : ∀ b ∈ Icc (0 : ℝ) t, 0 ≤ ψ b := fun b hb => by
    simp only [hψ]
    have : 0 ≤ C * (t - b) := mul_nonneg hC0 (by linarith [hb.2])
    positivity
  obtain ⟨hSC, hJ, hJD⟩ := jointly_S ht hS1 hSm hHm hH
  have hZcl : ∀ a : ℝ, Continuous fun p : ℝ × Phase d => Z (clp t p.1) a p.2 := fun a =>
    hZc.comp (((continuous_clp t).comp continuous_fst).prodMk (continuous_const.prodMk
      continuous_snd))
  -- bounds for the clamped integrand
  have hbd : ∀ b (y : Phase d), |S (clp t b) (H (clp t b)) y| ≤ C1 * ψ (clp t b) ∧
      ‖fderiv ℝ (S (clp t b) (H (clp t b))) y‖ ≤ C1 * ψ (clp t b) := fun b y =>
    (hS1 _ (clp_mem ht b) _ (hH _ (clp_mem ht b)).1 _ (hH _ (clp_mem ht b)).2).2 y
  -- measurability of `uncurry (opV H)`
  have hmeas : Measurable (Function.uncurry (opV t S Z H)) := by
    have hF : Measurable (Function.uncurry fun (p : ℝ × Phase d) (b : ℝ) =>
        S (clp t b) (H (clp t b)) (Z (clp t b) p.1 p.2)) :=
      hJ.comp (measurable_snd.prodMk (hZc.comp (((continuous_clp t).comp continuous_snd).prodMk
        ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)))).measurable)
    exact measurable_intervalIntegral_param (t := t) hF
  refine ⟨hmeas, fun a ha => ?_⟩
  have hat : a ≤ t := ha.2
  set F : Phase d → ℝ → ℝ := fun z b => S (clp t b) (H (clp t b)) (Z (clp t b) a z) with hF
  set F' : Phase d → ℝ → Phase d →L[ℝ] ℝ := fun z b =>
    (fderiv ℝ (S (clp t b) (H (clp t b))) (Z (clp t b) a z)).comp (fderiv ℝ (Z (clp t b) a) z)
    with hF'
  have hDZm : Measurable fun p : ℝ × Phase d => fderiv ℝ (Z (clp t p.1) a) p.2 :=
    measurable_fderiv_of_jointly (Φ := fun b z => Z (clp t b) a z) (hZcl a).measurable
      fun b => (hZ1 _ a).1.differentiable one_ne_zero
  have hFm : ∀ z, Measurable (F z) := fun z =>
    hJ.comp (measurable_id.prodMk ((hZcl a).comp (continuous_id.prodMk continuous_const)).measurable)
  have hF'm : ∀ z, Measurable (F' z) := fun z =>
    (continuous_fst.clm_comp continuous_snd).measurable.comp
      ((hJD.comp (measurable_id.prodMk
        ((hZcl a).comp (continuous_id.prodMk continuous_const)).measurable)).prodMk
        (hDZm.comp (measurable_id.prodMk measurable_const)))
  set bound : ℝ → ℝ := fun b => C1 * ψ (clp t b) * CZ with hbound
  have hbound_int : IntervalIntegrable bound volume a t :=
    ((continuous_const.mul (hψc.comp (continuous_clp t))).mul continuous_const).intervalIntegrable _ _
  have hF'b : ∀ z b, ‖F' z b‖ ≤ bound b := fun z b =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hbd b _).2 ((hZ1 _ a).2 z)
      (norm_nonneg _) (mul_nonneg hC1 (hψ0 _ (clp_mem ht b))))
  have hdiff : ∀ z b, HasFDerivAt (fun z => F z b) (F' z b) z := fun z b =>
    ((hSC b).differentiable one_ne_zero _).hasFDerivAt.comp z
      ((hZ1 _ a).1.differentiable one_ne_zero z).hasFDerivAt
  have hFint : ∀ z, IntervalIntegrable (F z) volume a t := fun z => by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hat).2 ?_
    refine Measure.integrableOn_of_bounded (M := C1 * (N * (C * t) ^ n / n.factorial))
      measure_Icc_lt_top.ne (hFm z).aestronglyMeasurable (Eventually.of_forall fun b => ?_)
    rw [Real.norm_eq_abs]
    refine (hbd b _).1.trans (mul_le_mul_of_nonneg_left ?_ hC1)
    have h0 : 0 ≤ C * (t - clp t b) := mul_nonneg hC0 (by linarith [(clp_mem ht b).2])
    have h1 : C * (t - clp t b) ≤ C * t :=
      mul_le_mul_of_nonneg_left (by linarith [(clp_mem ht b).1]) hC0
    have h2 := pow_le_pow_left₀ h0 h1 n
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hN) (by positivity)
  have hD : ∀ z, HasFDerivAt (opV t S Z H a) (∫ b in a..t, F' z b) z := fun z =>
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
      (Eventually.of_forall fun z => (hFm z).aestronglyMeasurable) (hFint z)
      (hF'm z).aestronglyMeasurable (Eventually.of_forall fun b _ x _ => hF'b x b) hbound_int
      (Eventually.of_forall fun b _ x _ => hdiff x b)
  have hfd : fderiv ℝ (opV t S Z H a) = fun z => ∫ b in a..t, F' z b :=
    funext fun z => (hD z).fderiv
  have hcont : Continuous fun z => ∫ b in a..t, F' z b :=
    intervalIntegral.continuous_of_dominated_interval
      (fun z => (hF'm z).aestronglyMeasurable) (fun z => Eventually.of_forall fun b _ => hF'b z b)
      hbound_int (Eventually.of_forall fun b _ =>
        (((hSC b).continuous_fderiv one_ne_zero).comp
          ((hZ1 _ a).1.continuous)).clm_comp ((hZ1 _ a).1.continuous_fderiv one_ne_zero))
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun z => (hD z).differentiableAt, hfd ▸ hcont⟩,
    fun z => ⟨?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs, ← integral_neumann t a C N n]
    refine intervalIntegral.norm_integral_le_of_norm_le hat
      (Eventually.of_forall fun b hb => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hb' : b ∈ Icc (0 : ℝ) t := ⟨ha.1.trans hb.1.le, hb.2⟩
    have := (hbd b (Z (clp t b) a z)).1
    rw [clp_of_mem hb'] at this ⊢
    rw [Real.norm_eq_abs]
    show _ ≤ C * ψ b
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (hψ0 b hb'))
    exact le_mul_of_one_le_right hC1 (le_max_left _ _)
  · rw [hfd, ← integral_neumann t a C N n]
    refine intervalIntegral.norm_integral_le_of_norm_le hat
      (Eventually.of_forall fun b hb => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hb' : b ∈ Icc (0 : ℝ) t := ⟨ha.1.trans hb.1.le, hb.2⟩
    refine (hF'b z b).trans ?_
    simp only [hbound, clp_of_mem hb']
    have h1 : C1 * CZ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) hC1
    nlinarith [hψ0 b hb']

/-- Neumann iterates `V₀ = g ∘ Z_{t,·}`, `V_{n+1} = 𝒱 V_n`. -/
def iter (t : ℝ) (S : ℝ → (Phase d → ℝ) → Phase d → ℝ) (Z : ℝ → ℝ → Phase d → Phase d)
    (g : Phase d → ℝ) : ℕ → ℝ → Phase d → ℝ
  | 0 => fun a z => g (Z t a z)
  | n + 1 => opV t S Z (iter t S Z g n)

theorem iter_props (ht : 0 ≤ t) (hC1 : 0 ≤ C1)
    (hS1 : ∀ b ∈ Icc (0 : ℝ) t, ∀ h : Phase d → ℝ, ContDiff ℝ 1 h → ∀ M : ℝ,
      (∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) → ContDiff ℝ 1 (S b h) ∧
        ∀ z, |S b h z| ≤ C1 * M ∧ ‖fderiv ℝ (S b h) z‖ ≤ C1 * M)
    (hSm : ∀ H : ℝ → Phase d → ℝ, Measurable (Function.uncurry H) → ∀ y,
      Measurable fun b => S b (H b) y)
    (hZ1 : ∀ b a, ContDiff ℝ 1 (Z b a) ∧ ∀ z, ‖fderiv ℝ (Z b a) z‖ ≤ CZ)
    (hZc : Continuous fun p : ℝ × ℝ × Phase d => Z p.1 p.2.1 p.2.2)
    {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) {Ng : ℝ}
    (hgb : ∀ z, |g z| ≤ Ng ∧ ‖fderiv ℝ g z‖ ≤ Ng) (n : ℕ) :
    Measurable (Function.uncurry (iter t S Z g n)) ∧ ∀ a ∈ Icc (0 : ℝ) t,
      ContDiff ℝ 1 (iter t S Z g n a) ∧ ∀ z,
        |iter t S Z g n a z| ≤ Ng * max 1 CZ * (C1 * max 1 CZ * (t - a)) ^ n / n.factorial ∧
        ‖fderiv ℝ (iter t S Z g n a) z‖ ≤
          Ng * max 1 CZ * (C1 * max 1 CZ * (t - a)) ^ n / n.factorial := by
  have hNg : 0 ≤ Ng := (abs_nonneg _).trans (hgb 0).1
  have hN : 0 ≤ Ng * max 1 CZ := mul_nonneg hNg (le_trans zero_le_one (le_max_left _ _))
  induction n with
  | zero =>
    refine ⟨(hg.continuous.comp (hZc.comp (continuous_const.prodMk
      (continuous_fst.prodMk continuous_snd)))).measurable, fun a ha => ⟨?_, fun z => ⟨?_, ?_⟩⟩⟩
    · exact hg.comp (hZ1 t a).1
    · simp only [iter, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact (hgb _).1.trans (le_mul_of_one_le_right hNg (le_max_left _ _))
    · simp only [iter, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      show ‖fderiv ℝ (g ∘ Z t a) z‖ ≤ _
      rw [fderiv_comp z ((hg.differentiable one_ne_zero) _) (((hZ1 t a).1.differentiable one_ne_zero) z)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul (hgb _).2 (((hZ1 t a).2 z).trans (le_max_right _ _)) (norm_nonneg _) hNg
  | succ n ih =>
    exact step ht hC1 hS1 hSm hZ1 hZc ih.1 hN n ih.2

/-- Abstract existence: the Neumann series converges in `C_b^1` to a Duhamel solution. -/
theorem exists_duhamel (ht : 0 ≤ t) (hC1 : 0 ≤ C1)
    (hS1 : ∀ b ∈ Icc (0 : ℝ) t, ∀ h : Phase d → ℝ, ContDiff ℝ 1 h → ∀ M : ℝ,
      (∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) → ContDiff ℝ 1 (S b h) ∧
        ∀ z, |S b h z| ≤ C1 * M ∧ ‖fderiv ℝ (S b h) z‖ ≤ C1 * M)
    (hSm : ∀ H : ℝ → Phase d → ℝ, Measurable (Function.uncurry H) → ∀ y,
      Measurable fun b => S b (H b) y)
    (hSsum : ∀ b ∈ Icc (0 : ℝ) t, ∀ (h : ℕ → Phase d → ℝ) (u : ℕ → ℝ), (∀ n, Measurable (h n)) →
      Summable u → (∀ n z, |h n z| ≤ u n) → ∀ y,
        HasSum (fun n => S b (h n) y) (S b (fun z => ∑' n, h n z) y))
    (hZ1 : ∀ b a, ContDiff ℝ 1 (Z b a) ∧ ∀ z, ‖fderiv ℝ (Z b a) z‖ ≤ CZ)
    (hZc : Continuous fun p : ℝ × ℝ × Phase d => Z p.1 p.2.1 p.2.2)
    {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) {Ng : ℝ}
    (hgb : ∀ z, |g z| ≤ Ng ∧ ‖fderiv ℝ g z‖ ≤ Ng) :
    ∃ G : ℝ → Phase d → ℝ, (∀ a ∈ Icc (0 : ℝ) t, ContDiff ℝ 1 (G a)) ∧
      (∃ C : ℝ, ∀ a ∈ Icc (0 : ℝ) t, ∀ z, |G a z| ≤ C ∧ ‖fderiv ℝ (G a) z‖ ≤ C) ∧
      Measurable (fun p : Icc (0 : ℝ) t × Phase d => G p.1 p.2) ∧
      (∀ a ∈ Icc (0 : ℝ) t, ∀ z, IntervalIntegrable
        (fun b => S (clp t b) (G (clp t b)) (Z (clp t b) a z)) volume a t) ∧
      ∀ a ∈ Icc (0 : ℝ) t, ∀ z,
        G a z = g (Z t a z) + ∫ b in a..t, S (clp t b) (G (clp t b)) (Z (clp t b) a z) := by
  set C : ℝ := C1 * max 1 CZ with hCdef
  have hC0 : 0 ≤ C := mul_nonneg hC1 (le_trans zero_le_one (le_max_left _ _))
  have hNg : 0 ≤ Ng := (abs_nonneg _).trans (hgb 0).1
  set N : ℝ := Ng * max 1 CZ with hNdef
  have hN : 0 ≤ N := mul_nonneg hNg (le_trans zero_le_one (le_max_left _ _))
  have hP := iter_props ht hC1 hS1 hSm hZ1 hZc hg hgb (S := S)
  set V := iter t S Z g with hV
  set u : ℕ → ℝ := fun n => N * (C * t) ^ n / n.factorial with hu
  have hus : Summable u := by
    have := (Real.summable_pow_div_factorial (C * t)).mul_left N
    refine this.congr fun n => ?_
    simp only [hu]; ring
  have hub : ∀ n, ∀ a ∈ Icc (0 : ℝ) t,
      N * (C * (t - a)) ^ n / n.factorial ≤ u n := by
    intro n a ha
    have h0 : 0 ≤ C * (t - a) := mul_nonneg hC0 (by linarith [ha.2])
    have h1 : C * (t - a) ≤ C * t := mul_le_mul_of_nonneg_left (by linarith [ha.1]) hC0
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) hN)
      (by positivity)
  have hVb : ∀ n, ∀ a ∈ Icc (0 : ℝ) t, ∀ z, |V n a z| ≤ u n ∧ ‖fderiv ℝ (V n a) z‖ ≤ u n :=
    fun n a ha z => ⟨((hP n).2 a ha).2 z |>.1.trans (hub n a ha),
      ((hP n).2 a ha).2 z |>.2.trans (hub n a ha)⟩
  have hsum : ∀ a ∈ Icc (0 : ℝ) t, ∀ z, Summable fun n => V n a z := fun a ha z =>
    Summable.of_norm_bounded hus fun n => by rw [Real.norm_eq_abs]; exact (hVb n a ha z).1
  set G : ℝ → Phase d → ℝ := fun a z => ∑' n, V n a z with hGdef
  have hGd : ∀ a ∈ Icc (0 : ℝ) t, ∀ z,
      HasFDerivAt (G a) (∑' n, fderiv ℝ (V n a) z) z := fun a ha z =>
    hasFDerivAt_tsum hus (fun n x => (((hP n).2 a ha).1.differentiable one_ne_zero x).hasFDerivAt)
      (fun n x => (hVb n a ha x).2) (hsum a ha z) z
  have hGb : ∀ a ∈ Icc (0 : ℝ) t, ∀ z, |G a z| ≤ ∑' n, u n ∧ ‖fderiv ℝ (G a) z‖ ≤ ∑' n, u n :=
    fun a ha z => ⟨by
      rw [← Real.norm_eq_abs]
      exact tsum_of_norm_bounded hus.hasSum fun n => by
        rw [Real.norm_eq_abs]; exact (hVb n a ha z).1, by
      rw [(hGd a ha z).fderiv]
      exact tsum_of_norm_bounded hus.hasSum fun n => (hVb n a ha z).2⟩
  have hGC : ∀ a ∈ Icc (0 : ℝ) t, ContDiff ℝ 1 (G a) := by
    intro a ha
    refine contDiff_one_iff_fderiv.2 ⟨fun z => (hGd a ha z).differentiableAt, ?_⟩
    have : fderiv ℝ (G a) = fun z => ∑' n, fderiv ℝ (V n a) z := funext fun z => (hGd a ha z).fderiv
    rw [this]
    exact continuous_tsum (fun n => ((hP n).2 a ha).1.continuous_fderiv one_ne_zero) hus
      (fun n x => (hVb n a ha x).2)
  have hFm : ∀ a z n, Measurable fun b => S (clp t b) (V n (clp t b)) (Z (clp t b) a z) := by
    intro a z n
    obtain ⟨-, hJ, -⟩ := jointly_S ht hS1 hSm (hP n).1 (ψ := fun b =>
      N * (C * (t - b)) ^ n / n.factorial) (hP n).2
    exact hJ.comp (measurable_id.prodMk (hZc.comp ((continuous_clp t).prodMk
      (continuous_const.prodMk continuous_const))).measurable)
  have hbd : ∀ a z n b, ‖S (clp t b) (V n (clp t b)) (Z (clp t b) a z)‖ ≤ C1 * u n := by
    intro a z n b
    rw [Real.norm_eq_abs]
    exact ((hS1 _ (clp_mem ht b) _ ((hP n).2 _ (clp_mem ht b)).1 (u n)
      (hVb n _ (clp_mem ht b))).2 _).1
  have hlim : ∀ a z b, HasSum (fun n => S (clp t b) (V n (clp t b)) (Z (clp t b) a z))
      (S (clp t b) (G (clp t b)) (Z (clp t b) a z)) := fun a z b =>
    hSsum _ (clp_mem ht b) (fun n => V n (clp t b)) u
      (fun n => (hP n).1.comp measurable_prodMk_left) hus
      (fun n z' => (hVb n _ (clp_mem ht b) z').1) _
  have hII : ∀ a ∈ Icc (0 : ℝ) t, ∀ z, IntervalIntegrable
      (fun b => S (clp t b) (G (clp t b)) (Z (clp t b) a z)) volume a t := by
    intro a ha z
    have hm : Measurable fun b => S (clp t b) (G (clp t b)) (Z (clp t b) a z) :=
      measurable_of_tendsto_metrizable (f := fun (m : ℕ) b =>
        ∑ n ∈ Finset.range m, S (clp t b) (V n (clp t b)) (Z (clp t b) a z))
        (fun m => Finset.measurable_sum _ fun n _ => hFm a z n)
        (tendsto_pi_nhds.2 fun b => (hlim a z b).tendsto_sum_nat)
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ha.2).2 ?_
    refine Measure.integrableOn_of_bounded (M := C1 * ∑' n, u n) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (Eventually.of_forall fun b => ?_)
    rw [Real.norm_eq_abs]
    exact ((hS1 _ (clp_mem ht b) _ (hGC _ (clp_mem ht b)) _ (hGb _ (clp_mem ht b))).2 _).1
  refine ⟨G, hGC, ⟨∑' n, u n, hGb⟩, ?_, hII, fun a ha z => ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun (m : ℕ) (p : Icc (0 : ℝ) t × Phase d) =>
      ∑ n ∈ Finset.range m, V n p.1 p.2) (fun m => ?_) ?_
    · exact Finset.measurable_sum _ fun n _ =>
        (hP n).1.comp (measurable_subtype_coe.prodMap measurable_id)
    · exact tendsto_pi_nhds.2 fun p => (hsum p.1 p.1.2 p.2).hasSum.tendsto_sum_nat
  · -- Duhamel identity
    have h1 : G a z = V 0 a z + ∑' n, V (n + 1) a z := (hsum a ha z).tsum_eq_zero_add
    have hHS := intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n b => S (clp t b) (V n (clp t b)) (Z (clp t b) a z))
      (f := fun b => S (clp t b) (G (clp t b)) (Z (clp t b) a z)) (μ := volume) (a := a) (b := t)
      (fun n _ => C1 * u n) (fun n => (hFm a z n).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun b _ => hbd a z n b)
      (Eventually.of_forall fun _ _ => hus.mul_left C1) intervalIntegrable_const
      (Eventually.of_forall fun b _ => hlim a z b)
    rw [h1, hHS.tsum_eq.symm]
    rfl

end Step

end KineticRiesz.LaneE.Ex

namespace KineticRiesz.LaneE

open KineticRiesz.Fluct

/-- linBackward#exists (l.3257-3266): the Neumann series gives a solution of (A9) in the
`C_b^1`-bounded class. -/
theorem linBackward_exists {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) (t : Icc (0 : ℝ) T) (g : Phase d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    ∃ G : Icc (0 : ℝ) t → Phase d → ℝ, BackwardSolves K T (fun t => f t) Zf t g G := by
  obtain ⟨CB, hCB⟩ := linBackward_BC1 hd hK2 hs hKb hr hw hf hT hsol
  obtain ⟨C0B, hC0B⟩ := linBackward_B0 hd hK2 hs hKb hr hw hf hT hsol
  obtain ⟨CZ, hCZ⟩ := linBackward_flowC1 hd hK2 hs hKb hr hw hf hT hsol hZ
  have hcont := linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hcT : Continuous (clampT T) :=
    show Continuous (projIcc (0 : ℝ) (T : ℝ) T.2) from continuous_projIcc
  -- transport representation `f_u = f₀ ∘ Z_{0,u}` (as in SourceMeas)
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  have hmeas := KineticRiesz.LaneA.weightedCharSol_force_meas hKm hsol hL
  set z0 : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.2 T.2⟩ with hz0
  have hf0 := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.f_zero_eq hf hsol T.2
  have hft : ∀ (u : Icc (0 : ℝ) T) y, f u y = f₀ (Zf z0 u y) := by
    intro u y
    have hinv := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.twoTime_inverse
      (F := fun r => vlasovForce K (f r)) hL hsol.flow_zero hsol.flow_ode hZ u y
    have h1 := KineticRiesz.LaneA.charFlow_transport_eq hL hB hmeas hsol.flow_zero hsol.flow_ode
      (fun t ht => (hsol.regular t ht).1.continuous) hsol.nonneg hsol.pushforward u u.2
      (Zf z0 u y)
    rw [hinv.2, hf0] at h1
    exact h1
  have hfj : Continuous (Function.uncurry fun (b : ℝ) (y : Phase d) => f (clampT T b) y) := by
    have : (Function.uncurry fun (b : ℝ) (y : Phase d) => f (clampT T b) y) =
        fun p : ℝ × Phase d => f₀ (Zf z0 (clampT T p.1) p.2) := by
      funext p; exact hft _ _
    rw [this]
    exact hf.2.1.continuous.comp (hcont.comp (continuous_const.prodMk
      ((hcT.comp continuous_fst).prodMk continuous_snd)))
  have hD : StronglyMeasurable fun p : ℝ × Phase d => fderiv ℝ (f (clampT T p.1)) p.2 :=
    (measurable_fderiv_with_param ℝ hfj).stronglyMeasurable
  -- the abstract data
  set S : ℝ → (Phase d → ℝ) → Phase d → ℝ := fun b h y => linSource K (f (clampT T b)) h y
    with hSdef
  set Z : ℝ → ℝ → Phase d → Phase d := fun b a z => Zf (clampT T b) (clampT T a) z with hZdef
  set C1 : ℝ := max CB 0 with hC1def
  have hC1 : 0 ≤ C1 := le_max_right _ _
  have hS1 : ∀ b ∈ Icc (0 : ℝ) t, ∀ h : Phase d → ℝ, ContDiff ℝ 1 h → ∀ M : ℝ,
      (∀ z, |h z| ≤ M ∧ ‖fderiv ℝ h z‖ ≤ M) → ContDiff ℝ 1 (S b h) ∧
        ∀ z, |S b h z| ≤ C1 * M ∧ ‖fderiv ℝ (S b h) z‖ ≤ C1 * M := by
    intro b _ h hh M hM
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
    obtain ⟨h1, h2⟩ := hCB _ (clampT T b).2 h hh M hM
    refine ⟨h1, fun z => ⟨(h2 z).1.trans ?_, (h2 z).2.trans ?_⟩⟩ <;>
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
  have hSm : ∀ H : ℝ → Phase d → ℝ, Measurable (Function.uncurry H) → ∀ y,
      Measurable fun b => S b (H b) y := by
    intro H hH y
    have hV : StronglyMeasurable fun p : ℝ × Phase d => ((0 : Pos d), K (p.2.1 - y.1)) :=
      (measurable_const.prodMk (hKm.comp ((measurable_fst.comp measurable_snd).sub_const _))).stronglyMeasurable
    have hInt : StronglyMeasurable fun p : ℝ × Phase d =>
        fderiv ℝ (f (clampT T p.1)) p.2 (0, K (p.2.1 - y.1)) * H p.1 p.2 :=
      ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hD.prodMk hV)).mul
        hH.stronglyMeasurable
    exact hInt.integral_prod_right'.neg.measurable
  have hSsum : ∀ b ∈ Icc (0 : ℝ) t, ∀ (h : ℕ → Phase d → ℝ) (u : ℕ → ℝ),
      (∀ n, Measurable (h n)) → Summable u → (∀ n z, |h n z| ≤ u n) → ∀ y,
        HasSum (fun n => S b (h n) y) (S b (fun z => ∑' n, h n z) y) := by
    intro b _ h u hm hu hb y
    have hw1 := (hC0B _ (clampT T b).2 (fun _ => (1 : ℝ)) measurable_const 1
      (fun _ => by simp) y).1
    have hwi : Integrable fun z' => ‖fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1))‖ := by
      simpa using hw1.norm
    have hDc : Continuous (fderiv ℝ (f (clampT T b))) :=
      (hsol.regular _ (clampT T b).2).1.continuous_fderiv one_ne_zero
    have hFm : ∀ n, AEStronglyMeasurable (fun z' =>
        fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1)) * h n z') volume := fun n =>
      (((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (hDc.stronglyMeasurable.prodMk (measurable_const.prodMk
          (hKm.comp (measurable_fst.sub_const _))).stronglyMeasurable)).aestronglyMeasurable).mul
        (hm n).aestronglyMeasurable
    have hlim : ∀ z', HasSum (fun n => fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1)) * h n z')
        (fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1)) * ∑' n, h n z') := by
      intro z'
      have hs : Summable fun n => h n z' :=
        Summable.of_norm_bounded hu fun n => by rw [Real.norm_eq_abs]; exact hb n z'
      exact hs.hasSum.mul_left _
    have hbd : ∀ n z', ‖fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1)) * h n z'‖ ≤
        u n * ‖fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1))‖ := by
      intro n z'
      rw [norm_mul, mul_comm, Real.norm_eq_abs (h n z')]
      exact mul_le_mul_of_nonneg_right (hb n z') (norm_nonneg _)
    have hint : Integrable (fun z' => ∑' n,
        u n * ‖fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1))‖) := by
      simp_rw [tsum_mul_right]
      exact hwi.const_mul _
    have hHS := hasSum_integral_of_dominated_convergence
      (fun n z' => u n * ‖fderiv ℝ (f (clampT T b)) z' (0, K (z'.1 - y.1))‖) hFm
      (fun n => Eventually.of_forall (hbd n))
      (Eventually.of_forall fun z' => hu.mul_right _) hint (Eventually.of_forall hlim)
    exact hHS.neg
  have hZ1 : ∀ b a, ContDiff ℝ 1 (Z b a) ∧ ∀ z, ‖fderiv ℝ (Z b a) z‖ ≤ CZ := fun b a =>
    ⟨(hCZ (clampT T a) (clampT T b)).1, (hCZ (clampT T a) (clampT T b)).2.1⟩
  have hZc : Continuous fun p : ℝ × ℝ × Phase d => Z p.1 p.2.1 p.2.2 :=
    hcont.comp ((hcT.comp continuous_fst).prodMk ((hcT.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  obtain ⟨Cg0, hCg0⟩ := hgc.exists_bound_of_continuous hg1.continuous
  obtain ⟨Cg1, hCg1⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg1.continuous_fderiv one_ne_zero)
  have hgb : ∀ z, |g z| ≤ max Cg0 Cg1 ∧ ‖fderiv ℝ g z‖ ≤ max Cg0 Cg1 := fun z =>
    ⟨(Real.norm_eq_abs _ ▸ hCg0 z).trans (le_max_left _ _), (hCg1 z).trans (le_max_right _ _)⟩
  obtain ⟨G, hGC, ⟨CG, hCG⟩, hGm, hGI, hGD⟩ := Ex.exists_duhamel (t := (t : ℝ)) t.2.1 hC1 hS1 hSm
    hSsum hZ1 hZc hg1 hgb
  have hcl : ∀ b : ℝ, ((clampSub t b : Icc (0 : ℝ) t) : ℝ) = Ex.clp t b := fun b => by
    simp [clampSub, Ex.clp, coe_projIcc]
  have hGs : ∀ b, (fun a : Icc (0 : ℝ) t => G a) (clampSub t b) = G (Ex.clp t b) := fun b => by
    simp only [hcl]
  have hEq : ∀ a : Icc (0 : ℝ) t, ∀ z, ∀ b ∈ Icc (a : ℝ) t,
      S (Ex.clp t b) (G (Ex.clp t b)) (Z (Ex.clp t b) a z) =
        linSource K (f (clampT T b)) ((fun a : Icc (0 : ℝ) t => G a) (clampSub t b))
          (Zf (clampT T b) (clampT T a) z) := by
    intro a z b hb
    have hb' : b ∈ Icc (0 : ℝ) t := ⟨a.2.1.trans hb.1, hb.2⟩
    rw [hGs, Ex.clp_of_mem hb']
  refine ⟨fun a => G a, fun a => hGC a a.2, ⟨CG, fun a z => hCG a a.2 z⟩, hGm,
    fun a z => ⟨fun b hb => ?_, ?_, ?_⟩⟩
  · have hb' : b ∈ Icc (0 : ℝ) t := ⟨a.2.1.trans hb.1, hb.2⟩
    have hm : Measurable ((fun a : Icc (0 : ℝ) t => G a) (clampSub t b)) :=
      hGm.comp (measurable_const.prodMk measurable_id)
    exact (hC0B _ (clampT T b).2 _ hm CG (fun z' => (hCG _ (clampSub t b).2 z').1)
      (Zf (clampT T b) (clampT T a) z)).1
  · refine (hGI a a.2 z).congr fun b hb => ?_
    rw [uIoc_of_le a.2.2] at hb
    exact hEq a z b ⟨hb.1.le, hb.2⟩
  · show G a z = _
    rw [hGD a a.2 z]
    have htT : clampT T (t : ℝ) = t := by
      simp only [clampT]; exact projIcc_val _ t
    congr 1
    · simp only [hZdef, htT]
    exact intervalIntegral.integral_congr fun b hb => by
      rw [uIcc_of_le a.2.2] at hb
      exact hEq a z b hb

end KineticRiesz.LaneE
