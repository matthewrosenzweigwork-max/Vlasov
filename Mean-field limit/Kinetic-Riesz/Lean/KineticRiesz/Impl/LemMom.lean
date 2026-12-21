module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import KineticRiesz.Frozen.LemMom.IsCentered
public import KineticRiesz.Frozen.LemMom.UstatNonident
public import KineticRiesz.Frozen.LemMom.KernelB
public import KineticRiesz.Frozen.LemMom.KernelM
public import KineticRiesz.Frozen.LemMom.KernelL

/-!
# Provider for `KineticRiesz.lem_mom` (lane B)

Proof of lem:mom (source l.701-711) following the source route (decoupling, two
symmetrizations, Khintchine, and reverse-order integration of the sum of squares), with the
Khintchine constant obtained through `cosh` (constant `16 e ≤ 48`) and the kernels first
replaced by almost-everywhere equal bounded measurable versions that are centered everywhere.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KineticRiesz.Impl.LemMom

-- from P1.lean
theorem map_pair {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {n : ℕ} (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z ℙ) (hmap : ∀ i, ℙ.map (Z i) = μ i)
    {i k : Fin n} (hik : i ≠ k) :
    ℙ.map (fun ω => (Z i ω, Z k ω)) = (μ i).prod (μ k) := by
  rw [← hmap i, ← hmap k]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hZ i).aemeasurable (hZ k).aemeasurable).1
    (hind.indepFun hik)

theorem hmeas {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
    (b : Fin n → Fin n → E → E → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z ℙ) (hmap : ∀ i, ℙ.map (Z i) = μ i)
    (hc : ∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) :
    AEStronglyMeasurable (ustatNonident b Z) ℙ := by
  unfold ustatNonident
  refine AEStronglyMeasurable.const_mul ?_ _
  refine Finset.aestronglyMeasurable_fun_sum _ fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
  have h1 : AEStronglyMeasurable (Function.uncurry (b p.1 p.2))
      (ℙ.map (fun ω => (Z p.1 ω, Z p.2 ω))) := by
    rw [map_pair ℙ Z μ hZ hind hmap hlt.ne]
    exact (hc _ _ hlt).1.aestronglyMeasurable
  exact h1.comp_aemeasurable ((hZ p.1).prodMk (hZ p.2)).aemeasurable

-- from P2.lean
theorem tail_bound {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (X : Ω → ℝ) (K M : ℝ) (hK : 0 < K)
    (hmom : ∀ j : ℕ, Even j → 2 ≤ j → (j : ℝ) ≤ M / (2 * K) → eLpNorm X j ℙ ≤ ENNReal.ofReal (K * j))
    (u : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ M) :
    ℙ {ω | u < |X ω|} ≤ ENNReal.ofReal (48 * Real.exp (-(Real.log 2 / 2) * u / K)) := by
  have hu0 : 0 < u := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set q : ℕ := ⌊u / (4 * K)⌋₊ with hq
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · -- small `u`: the bound exceeds one
    have hlt : u / (4 * K) < 1 := by
      have := Nat.lt_floor_add_one (u / (4 * K)); rw [← hq, h0] at this; simpa using this
    have hu4 : u / K < 4 := by
      rw [div_lt_iff₀ (by positivity)] at hlt; rw [div_lt_iff₀ hK]; linarith
    calc ℙ {ω | u < |X ω|} ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (48 * Real.exp (-(Real.log 2 / 2) * u / K)) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have h1 : Real.exp (-(2 * Real.log 2)) ≤ Real.exp (-(Real.log 2 / 2) * u / K) := by
          apply Real.exp_le_exp.2
          have : -(Real.log 2 / 2) * u / K = -(Real.log 2 / 2) * (u / K) := by ring
          rw [this]; nlinarith
        have h2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
          rw [Real.exp_neg, show 2 * Real.log 2 = Real.log 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
            Real.exp_log (by norm_num)]; norm_num
        linarith
  · set j : ℕ := 2 * q with hj
    have hj2 : 2 ≤ j := by omega
    have hjeven : Even j := even_two_mul q
    have hqle : (q : ℝ) ≤ u / (4 * K) := Nat.floor_le (by positivity)
    have hqgt : u / (4 * K) < q + 1 := Nat.lt_floor_add_one _
    have hjle : (j : ℝ) ≤ u / (2 * K) := by
      rw [hj]; push_cast
      have : u / (2 * K) = 2 * (u / (4 * K)) := by field_simp; ring
      rw [this]; linarith
    have hjM : (j : ℝ) ≤ M / (2 * K) :=
      hjle.trans (div_le_div_of_nonneg_right hu2 (by positivity))
    have hmj := hmom j hjeven hj2 hjM
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    -- Markov
    have hsub : {ω | u < |X ω|} ⊆ {ω | ENNReal.ofReal u ≤ ‖X ω‖ₑ} := by
      intro ω hω
      simp only [Real.enorm_eq_ofReal_abs] at hω ⊢
      exact ENNReal.ofReal_le_ofReal hω.le
    have hmk := meas_ge_le_mul_pow_eLpNorm_enorm ℙ (p := (j : ℝ≥0∞)) (f := X)
      (by exact_mod_cast hjpos.ne') (ENNReal.natCast_ne_top j)
      (ε := ENNReal.ofReal u) (by simpa using hu0) (fun h => absurd h ENNReal.ofReal_ne_top)
    simp only [ENNReal.toReal_natCast] at hmk
    have hstep : (ENNReal.ofReal u)⁻¹ ^ (j : ℝ) * eLpNorm X j ℙ ^ (j : ℝ) ≤
        ENNReal.ofReal ((K * j / u) ^ (j : ℝ)) := by
      calc (ENNReal.ofReal u)⁻¹ ^ (j : ℝ) * eLpNorm X j ℙ ^ (j : ℝ)
          ≤ (ENNReal.ofReal u)⁻¹ ^ (j : ℝ) * ENNReal.ofReal (K * j) ^ (j : ℝ) := by
            gcongr
        _ = ENNReal.ofReal ((K * j / u) ^ (j : ℝ)) := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hjpos.le, ← ENNReal.ofReal_inv_of_pos hu0,
              ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
              hjpos.le]
            congr 2; field_simp
    have hratio : K * j / u ≤ 1 / 2 := by
      rw [div_le_iff₀ hu0]
      have := hjle; rw [le_div_iff₀ (by positivity)] at this; linarith
    have hfinal : (K * j / u) ^ (j : ℝ) ≤ 48 * Real.exp (-(Real.log 2 / 2) * u / K) := by
      calc (K * j / u) ^ (j : ℝ) ≤ (1 / 2 : ℝ) ^ (j : ℝ) := by
            gcongr
        _ = Real.exp (-(j * Real.log 2)) := by
            rw [Real.rpow_def_of_pos (by norm_num)]
            congr 1; rw [one_div, Real.log_inv]; ring
        _ ≤ Real.exp (2 * Real.log 2 - (Real.log 2 / 2) * (u / K)) := by
            apply Real.exp_le_exp.2
            have h4 : u / K = 4 * (u / (4 * K)) := by field_simp
            have : (j : ℝ) = 2 * q := by rw [hj]; push_cast; ring
            rw [this, h4]; nlinarith
        _ = 4 * Real.exp (-(Real.log 2 / 2) * u / K) := by
            rw [show 2 * Real.log 2 - Real.log 2 / 2 * (u / K) =
              Real.log 4 + (-(Real.log 2 / 2) * u / K) by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
              Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ 48 * Real.exp (-(Real.log 2 / 2) * u / K) := by
            have := Real.exp_pos (-(Real.log 2 / 2) * u / K); linarith
    calc ℙ {ω | u < |X ω|} ≤ ℙ {ω | ENNReal.ofReal u ≤ ‖X ω‖ₑ} := measure_mono hsub
      _ ≤ _ := hmk
      _ ≤ _ := hstep
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

-- from P3.lean
theorem shell_pointwise (l M x : ℝ) (hl : 0 ≤ l) (hx0 : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (l * x)) * {y : ℝ | y ≤ M}.indicator 1 x ≤
      ENNReal.ofReal (Real.exp l) + ∑ m ∈ Finset.Icc 1 ⌊M⌋₊,
        ENNReal.ofReal (Real.exp (l * (m + 1))) * {y : ℝ | (m : ℝ) < y}.indicator 1 x := by
  by_cases hxM : x ≤ M
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | y ≤ M} from hxM), Pi.one_apply, mul_one]
    by_cases hx1 : x ≤ 1
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      exact Real.exp_le_exp.2 (by nlinarith)
    · push Not at hx1
      refine le_add_left ?_
      set m : ℕ := ⌈x⌉₊ - 1 with hm
      have hc1 : 2 ≤ ⌈x⌉₊ := by
        have : (1 : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hx1 (Nat.le_ceil x)
        exact_mod_cast this
      have hmx : (m : ℝ) < x := by
        have := Nat.ceil_lt_add_one hx0
        rw [hm, Nat.cast_sub (by omega)]; push_cast; linarith
      have hxm : x ≤ (m : ℝ) + 1 := by
        rw [hm, Nat.cast_sub (by omega)]; push_cast; linarith [Nat.le_ceil x]
      have hmmem : m ∈ Finset.Icc 1 ⌊M⌋₊ := by
        rw [Finset.mem_Icc]; refine ⟨by omega, ?_⟩
        exact Nat.le_floor (by linarith)
      refine le_trans ?_ (Finset.single_le_sum (f := fun m : ℕ =>
        ENNReal.ofReal (Real.exp (l * (m + 1))) * {y : ℝ | (m : ℝ) < y}.indicator 1 x)
        (fun _ _ => by positivity) hmmem)
      rw [Set.indicator_of_mem (show x ∈ {y : ℝ | (m : ℝ) < y} from hmx), Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | y ≤ M} from hxM), mul_zero]
    positivity

theorem expmoment {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (X : Ω → ℝ) (hX : AEStronglyMeasurable X ℙ) (K M : ℝ) (hK : 0 < K)
    (htail : ∀ u : ℝ, 1 ≤ u → u ≤ M →
      ℙ {ω | u < |X ω|} ≤ ENNReal.ofReal (48 * Real.exp (-(Real.log 2 / 2) * u / K))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((Real.log 2 / 4) / K * |X ω|)) *
        {ω | |X ω| ≤ M}.indicator 1 ω ∂ℙ ≤
      ENNReal.ofReal (Real.exp ((Real.log 2 / 4) / K) +
        48 * Real.exp ((Real.log 2 / 4) / K) / (1 - Real.exp (-((Real.log 2 / 4) / K)))) := by
  set l : ℝ := (Real.log 2 / 4) / K with hl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl0 : 0 < l := by positivity
  set r : ℝ := Real.exp (-l) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set N : ℕ := ⌊M⌋₊
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (l * |X ω|)) * {ω | |X ω| ≤ M}.indicator 1 ω ≤
      ENNReal.ofReal (Real.exp l) + ∑ m ∈ Finset.Icc 1 N,
        ENNReal.ofReal (Real.exp (l * (m + 1))) * {ω | (m : ℝ) < |X ω|}.indicator 1 ω := by
    intro ω
    have := shell_pointwise l M |X ω| hl0.le (abs_nonneg _)
    simpa [Set.indicator] using this
  have hnm : ∀ m : ℕ, NullMeasurableSet {ω | (m : ℝ) < |X ω|} ℙ := fun m =>
    AEStronglyMeasurable.nullMeasurableSet_lt aestronglyMeasurable_const (continuous_abs.comp_aestronglyMeasurable hX)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |X ω|)) * {ω | |X ω| ≤ M}.indicator 1 ω ∂ℙ
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp l) + ∑ m ∈ Finset.Icc 1 N,
        ENNReal.ofReal (Real.exp (l * (m + 1))) * {ω | (m : ℝ) < |X ω|}.indicator 1 ω) ∂ℙ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp l) + ∑ m ∈ Finset.Icc 1 N,
        ENNReal.ofReal (Real.exp (l * (m + 1))) * ℙ {ω | (m : ℝ) < |X ω|} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum']
        · congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [lintegral_const_mul'' _ (show AEMeasurable ({ω | (m : ℝ) < |X ω|}.indicator
              (1 : Ω → ℝ≥0∞)) ℙ from aemeasurable_one.indicator₀ (hnm m)),
            lintegral_indicator_one₀ (hnm m)]
        · intro m _
          exact (aemeasurable_one.indicator₀ (hnm m)).const_mul _
    _ ≤ ENNReal.ofReal (Real.exp l) + ∑ m ∈ Finset.Icc 1 N,
        ENNReal.ofReal (48 * Real.exp l * r ^ m) := by
        gcongr with m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
        have hmM : (m : ℝ) ≤ M := by
          have h := (Finset.mem_Icc.1 hm).2
          have h1 := (Finset.mem_Icc.1 hm).1
          have hM : 0 ≤ M := by
            by_contra hneg; push Not at hneg
            have : N = 0 := Nat.floor_eq_zero.2 (by linarith)
            omega
          exact (Nat.cast_le.2 h).trans (Nat.floor_le hM)
        refine (mul_le_mul_right (htail m hm1 hmM) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [hr, ← Real.exp_nat_mul]
        have : -(Real.log 2 / 2) * m / K = -(2 * l * m) := by rw [hl]; field_simp; ring
        rw [this]
        have e1 : Real.exp (l * (m + 1)) * (48 * Real.exp (-(2 * l * m))) =
            48 * Real.exp (l * (m + 1) + -(2 * l * m)) := by rw [Real.exp_add]; ring
        rw [e1, show l * (m + 1) + -(2 * l * m) = l + m * -l by ring, Real.exp_add]; ring
    _ = ENNReal.ofReal (Real.exp l + 48 * Real.exp l * ∑ m ∈ Finset.Icc 1 N, r ^ m) := by
        rw [ENNReal.ofReal_add (Real.exp_pos _).le
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => pow_nonneg hr0 m)),
          Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          (fun m _ => mul_nonneg (by positivity) (pow_nonneg hr0 m))]
    _ ≤ ENNReal.ofReal (Real.exp l + 48 * Real.exp l / (1 - r)) := by
        apply ENNReal.ofReal_le_ofReal
        have hs : ∑ m ∈ Finset.Icc 1 N, r ^ m ≤ 1 / (1 - r) := by
          have h1 := geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) hr0 hr1
          have h2 : r ^ 1 / (1 - r) ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right (by simpa using hr1.le) (by linarith)
          have : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
          rw [this]; linarith
        have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 48 * Real.exp l)
        rw [mul_one_div] at this
        linarith

-- from P4.lean
theorem eventually_rpow_neg_le (γ Cst ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Cst * (n : ℝ) ^ (-γ) ≤ ε := by
  have h : Tendsto (fun n : ℕ => Cst * (n : ℝ) ^ (-γ)) atTop (𝓝 (Cst * 0)) :=
    ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul Cst
  rw [mul_zero] at h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 ε hε)
  exact ⟨n₀, fun n hn => (hn₀ n hn).le⟩

theorem one_add_log_le (δ x : ℝ) (hδ : 0 < δ) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
  have h1 : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
  have h2 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have : x ^ δ / δ = 1 / δ * x ^ δ := by ring
  nlinarith [one_div_pos.2 hδ]

theorem ennreal_term (c y x j : ℝ) (hc : 0 ≤ c) (hy : 0 ≤ y) (hx : 0 < x) (hj : 0 ≤ j) (k : ℕ) :
    ENNReal.ofReal c * ENNReal.ofReal j ^ k * ENNReal.ofReal y ^ 2 / ENNReal.ofReal x ^ k =
      ENNReal.ofReal (c * j ^ k * y ^ 2 / x ^ k) := by
  rw [← ENNReal.ofReal_pow hy, ← ENNReal.ofReal_pow hj, ← ENNReal.ofReal_pow hx.le,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]

theorem small_terms (B₀ : ℝ) (hB₀ : 0 < B₀) (C_L c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ j : ℕ, (j : ℝ) ≤ Real.log n ^ 2 / (2 * (68 * B₀)) →
      2 * (j : ℝ≥0∞) * ENNReal.ofReal (C_L * (1 + Real.log n) ^ C_L) ^ 2 / n ≤
          ENNReal.ofReal (B₀ ^ 2 / 2) ∧
        (j : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((n : ℝ) ^ (1 - c₀)) ^ 2 / n ^ 2 ≤
          ENNReal.ofReal (B₀ ^ 2 / 2) := by
  set A : ℝ := 1 / (2 * (68 * B₀)) with hA
  have hA0 : 0 < A := by positivity
  set a : ℝ := |C_L| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set δ : ℝ := 1 / (4 * (a + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set Q : ℝ := a * (1 + 1 / δ) ^ a with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set δ' : ℝ := c₀ / 4 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hε : 0 < B₀ ^ 2 / 2 := by positivity
  obtain ⟨n₁, hn₁⟩ := eventually_rpow_neg_le (1 / 2) (2 * A * Q ^ 2 / δ ^ 2) _ (by norm_num) hε
  obtain ⟨n₂, hn₂⟩ := eventually_rpow_neg_le c₀ (A ^ 2 / δ' ^ 4) _ hc₀ hε
  refine ⟨max 1 (max n₁ n₂), fun n hn j hj => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnn₁ : n₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hnn₂ : n₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  set x : ℝ := (n : ℝ) with hxdef
  have hx1 : 1 ≤ x := by rw [hxdef]; exact_mod_cast hn1
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjA : (j : ℝ) ≤ A * Real.log x ^ 2 := by
    have e : Real.log x ^ 2 / (2 * (68 * B₀)) = A * Real.log x ^ 2 := by rw [hA]; ring
    rw [← e]; exact hj
  have hcastj : (j : ℝ≥0∞) = ENNReal.ofReal j := (ENNReal.ofReal_natCast j).symm
  have hcastn : (n : ℝ≥0∞) = ENNReal.ofReal x := (ENNReal.ofReal_natCast n).symm
  constructor
  · -- first lower-order term
    set P : ℝ := a * (1 + Real.log x) ^ a with hP
    have hb1 : 1 ≤ 1 + Real.log x := by linarith
    have hP0 : 0 ≤ P := by positivity
    have hvP : C_L * (1 + Real.log x) ^ C_L ≤ P := by
      have h1 : (1 + Real.log x) ^ C_L ≤ (1 + Real.log x) ^ a :=
        Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self C_L)
      have h2 : 0 ≤ (1 + Real.log x) ^ C_L := by positivity
      calc C_L * (1 + Real.log x) ^ C_L ≤ a * (1 + Real.log x) ^ C_L :=
            mul_le_mul_of_nonneg_right (le_abs_self C_L) h2
        _ ≤ P := mul_le_mul_of_nonneg_left h1 ha0
    have hPQ : P ≤ Q * x ^ (a * δ) := by
      have h1 : (1 + Real.log x) ^ a ≤ ((1 + 1 / δ) * x ^ δ) ^ a :=
        Real.rpow_le_rpow (by linarith) (one_add_log_le δ x hδ0 hx1) ha0
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le, mul_comm δ a]
        at h1
      rw [hP, hQ, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 ha0
    have hlogδ : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ0
    have hreal : 2 * (j : ℝ) ^ 1 * P ^ 2 / x ^ 1 ≤ B₀ ^ 2 / 2 := by
      have hxe : x ^ (a * δ) * x ^ (a * δ) * (x ^ δ * x ^ δ) / x = x ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
          ← Real.rpow_sub_one hx0.ne']
        congr 1
        rw [hδ]; field_simp; ring
      have hlog2 : Real.log x ^ 2 ≤ (x ^ δ / δ) ^ 2 := pow_le_pow_left₀ hlog0 hlogδ 2
      have hP2 : P ^ 2 ≤ (Q * x ^ (a * δ)) ^ 2 := pow_le_pow_left₀ hP0 hPQ 2
      calc 2 * (j : ℝ) ^ 1 * P ^ 2 / x ^ 1
          ≤ 2 * (A * (x ^ δ / δ) ^ 2) * (Q * x ^ (a * δ)) ^ 2 / x := by
            rw [pow_one, pow_one]
            gcongr
            exact hjA.trans (mul_le_mul_of_nonneg_left hlog2 hA0.le)
        _ = 2 * A * Q ^ 2 / δ ^ 2 *
            (x ^ (a * δ) * x ^ (a * δ) * (x ^ δ * x ^ δ) / x) := by
            field_simp
        _ = 2 * A * Q ^ 2 / δ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hxe]
        _ ≤ B₀ ^ 2 / 2 := hn₁ n hnn₁
    calc 2 * (j : ℝ≥0∞) * ENNReal.ofReal (C_L * (1 + Real.log n) ^ C_L) ^ 2 / n
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal j ^ 1 * ENNReal.ofReal P ^ 2 /
            ENNReal.ofReal x ^ 1 := by
          rw [pow_one, pow_one, ENNReal.ofReal_ofNat, hcastj, hcastn]
          gcongr
    _ = ENNReal.ofReal (2 * (j : ℝ) ^ 1 * P ^ 2 / x ^ 1) :=
          ennreal_term 2 P x j (by norm_num) hP0 hx0 hj0 1
    _ ≤ ENNReal.ofReal (B₀ ^ 2 / 2) := ENNReal.ofReal_le_ofReal hreal
  · -- second lower-order term
    have hy0 : 0 ≤ x ^ (1 - c₀) := by positivity
    have hlogδ : Real.log x ≤ x ^ δ' / δ' := Real.log_le_rpow_div hx0.le hδ'0
    have hreal : 1 * (j : ℝ) ^ 2 * (x ^ (1 - c₀)) ^ 2 / x ^ 2 ≤ B₀ ^ 2 / 2 := by
      have hj2 : (j : ℝ) ^ 2 ≤ (A * (x ^ δ' / δ') ^ 2) ^ 2 := by
        refine pow_le_pow_left₀ hj0 (hjA.trans ?_) 2
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogδ 2) hA0.le
      have hxe : (x ^ δ' * x ^ δ' * (x ^ δ' * x ^ δ')) * (x ^ (1 - c₀) * x ^ (1 - c₀)) /
          (x * x) = x ^ (-c₀) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
          ← Real.rpow_add hx0]
        rw [div_eq_iff (by positivity), show x * x = x ^ (1 : ℝ) * x ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        rw [hδ']; ring
      calc 1 * (j : ℝ) ^ 2 * (x ^ (1 - c₀)) ^ 2 / x ^ 2
          ≤ 1 * (A * (x ^ δ' / δ') ^ 2) ^ 2 * (x ^ (1 - c₀)) ^ 2 / x ^ 2 := by gcongr
        _ = A ^ 2 / δ' ^ 4 * ((x ^ δ' * x ^ δ' * (x ^ δ' * x ^ δ')) *
            (x ^ (1 - c₀) * x ^ (1 - c₀)) / (x * x)) := by
            field_simp
        _ = A ^ 2 / δ' ^ 4 * (n : ℝ) ^ (-c₀) := by rw [hxe]
        _ ≤ B₀ ^ 2 / 2 := hn₂ n hnn₂
    calc (j : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((n : ℝ) ^ (1 - c₀)) ^ 2 / n ^ 2
        = ENNReal.ofReal 1 * ENNReal.ofReal j ^ 2 * ENNReal.ofReal (x ^ (1 - c₀)) ^ 2 /
            ENNReal.ofReal x ^ 2 := by
          rw [ENNReal.ofReal_one, one_mul, hcastj, hcastn]
    _ = ENNReal.ofReal (1 * (j : ℝ) ^ 2 * (x ^ (1 - c₀)) ^ 2 / x ^ 2) :=
          ennreal_term 1 _ x j (by norm_num) hy0 hx0 hj0 2
    _ ≤ ENNReal.ofReal (B₀ ^ 2 / 2) := ENNReal.ofReal_le_ofReal hreal

-- from P5.lean
/-- The sign attached to a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

lemma pow_div_factorial_le_cosh (x : ℝ) (m : ℕ) : x ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.cosh x :=
  le_hasSum (Real.hasSum_cosh x) m
    (fun i _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))

lemma avg_exp_eq_prod_cosh {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) :
    ((Fintype.card (ι → Bool) : ℝ))⁻¹ * ∑ ε : ι → Bool, Real.exp (t * ∑ i, sgn (ε i) * a i) =
      ∏ i, Real.cosh (t * a i) := by
  have h1 : ∀ ε : ι → Bool, Real.exp (t * ∑ i, sgn (ε i) * a i) =
      ∏ i, Real.exp (t * (sgn (ε i) * a i)) := by
    intro ε; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (b : Bool) => Real.exp (t * (sgn b * a i)))]
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp [sgn]; ring

lemma khintchine {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ((Fintype.card (ι → Bool) : ℝ))⁻¹ * ∑ ε : ι → Bool, (∑ i, sgn (ε i) * a i) ^ (2 * m) ≤
      (Real.exp 1 * (2 * m) * ∑ i, a i ^ 2) ^ m := by
  set σ2 : ℝ := ∑ i, a i ^ 2 with hσ2
  have hσ0 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcard : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
  rcases hσ0.eq_or_lt with h0 | hpos
  · -- all coefficients vanish
    have ha : ∀ i, a i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h0.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    simp [ha, ← h0, show 2 * m ≠ 0 by omega, show m ≠ 0 by omega]
  · set j : ℕ := 2 * m with hj
    have hjpos : (0 : ℝ) < j := by rw [hj]; push_cast; positivity
    set t : ℝ := Real.sqrt (j / σ2) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 = j / σ2 := Real.sq_sqrt (by positivity)
    have htj : t ^ j = (j / σ2) ^ m := by rw [hj, pow_mul, ht2]
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    -- pointwise bound
    have hpt : ∀ x : ℝ, x ^ j ≤ (j.factorial : ℝ) / t ^ j *
        ((Real.exp (t * x) + Real.exp (-(t * x))) / 2) := by
      intro x
      have h := pow_div_factorial_le_cosh (t * x) m
      rw [← hj, Real.cosh_eq, mul_pow] at h
      rw [div_le_iff₀ hfac] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hsum : ∑ ε : ι → Bool, (∑ i, sgn (ε i) * a i) ^ j ≤
        (j.factorial : ℝ) / t ^ j * ((∑ ε : ι → Bool, Real.exp (t * ∑ i, sgn (ε i) * a i) +
          ∑ ε : ι → Bool, Real.exp (t * ∑ i, sgn (ε i) * (-a i))) / 2) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun ε _ => ?_
      have : t * ∑ i, sgn (ε i) * (-a i) = -(t * ∑ i, sgn (ε i) * a i) := by
        simp [Finset.sum_neg_distrib]
      rw [this]; exact hpt _
    have hE : t ^ 2 * σ2 / 2 = j / 2 := by rw [ht2]; field_simp
    have hcosh : ∀ b : ι → ℝ, ∑ i, b i ^ 2 = σ2 → ∏ i, Real.cosh (t * b i) ≤ Real.exp (j / 2) := by
      intro b hb
      rw [← hE, ← hb, Finset.mul_sum, Finset.sum_div, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => ?_
      refine (Real.cosh_le_exp_half_sq _).trans_eq ?_
      congr 1; ring
    have e1 := avg_exp_eq_prod_cosh a t
    have e2 := avg_exp_eq_prod_cosh (fun i => -a i) t
    have hc1 := hcosh a hσ2.symm
    have hc2 := hcosh (fun i => -a i) (by simp [hσ2])
    set c : ℝ := (Fintype.card (ι → Bool) : ℝ)
    have hmain : c⁻¹ * ∑ ε : ι → Bool, (∑ i, sgn (ε i) * a i) ^ j ≤
        (j.factorial : ℝ) / t ^ j * Real.exp (j / 2) := by
      have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard.le)
      refine this.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (show (c⁻¹ * ∑ ε : ι → Bool, Real.exp (t * ∑ i, sgn (ε i) * a i) +
          c⁻¹ * ∑ ε : ι → Bool, Real.exp (t * ∑ i, sgn (ε i) * -a i)) / 2 ≤ Real.exp (j / 2) by
            rw [e1, e2]; linarith) (by positivity)))
      ring
    refine hmain.trans ?_
    rw [htj, show Real.exp (j / 2) = Real.exp 1 ^ m by
      rw [← Real.exp_nat_mul, hj]; push_cast; ring_nf]
    have hjf : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    rw [hj] at hjf ⊢
    rw [pow_mul] at hjf
    calc ((2 * m).factorial : ℝ) / ((↑(2 * m) : ℝ) / σ2) ^ m * Real.exp 1 ^ m
        ≤ (((2 * m : ℕ) : ℝ) ^ 2) ^ m / ((↑(2 * m) : ℝ) / σ2) ^ m * Real.exp 1 ^ m := by
          gcongr
      _ = (Real.exp 1 * (2 * m) * σ2) ^ m := by
          rw [div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow, ← mul_pow]
          congr 1
          push_cast
          field_simp

-- from P6.lean
lemma minkowski_two {T : Type*} [Fintype T] (m : ℕ) (hm : 1 ≤ m) (K : ℝ) (hK : 0 < K)
    (f g : T → ℝ) (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfA : ∑ t, f t ^ m ≤ K * A ^ m) (hgC : ∑ t, g t ^ m ≤ K * C ^ m) :
    ∑ t, (f t + g t) ^ m ≤ K * (A + C) ^ m := by
  set p : ℝ := (m : ℝ) with hp
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  have cast : ∀ x : ℝ, x ^ p = x ^ m := fun x => by rw [hp, Real.rpow_natCast]
  have hmin := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := f) (g := g) hp1
    (fun t _ => hf t) (fun t _ => hg t)
  simp only [cast] at hmin
  have hroot : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → x ≤ K * y ^ m →
      x ^ (1 / p) ≤ K ^ (1 / p) * y := by
    intro x hx y hy hxy
    calc x ^ (1 / p) ≤ (K * y ^ m) ^ (1 / p) := Real.rpow_le_rpow hx hxy (by positivity)
      _ = K ^ (1 / p) * y := by
        rw [Real.mul_rpow hK.le (by positivity), ← cast, ← Real.rpow_mul hy,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h1 := hroot _ (Finset.sum_nonneg fun t _ => pow_nonneg (hf t) m) A hA hfA
  have h2 := hroot _ (Finset.sum_nonneg fun t _ => pow_nonneg (hg t) m) C hC hgC
  have hS : 0 ≤ ∑ t, (f t + g t) ^ m :=
    Finset.sum_nonneg fun t _ => pow_nonneg (add_nonneg (hf t) (hg t)) m
  have h3 : (∑ t, (f t + g t) ^ m) ^ (1 / p) ≤ K ^ (1 / p) * (A + C) := by linarith
  have h4 := Real.rpow_le_rpow (by positivity) h3 hp0.le
  rw [← Real.rpow_mul hS, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK.le,
    one_div_mul_cancel hp0.ne', Real.rpow_one, cast] at h4
  exact h4

lemma minkowski_sum {T ι : Type*} [Fintype T] (m : ℕ) (hm : 1 ≤ m) (K : ℝ) (hK : 0 < K)
    (s : Finset ι) (x : ι → T → ℝ) (hx : ∀ i t, 0 ≤ x i t) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i ∈ s, ∑ t, x i t ^ m ≤ K * y i ^ m) :
    ∑ t, (∑ i ∈ s, x i t) ^ m ≤ K * (∑ i ∈ s, y i) ^ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show m ≠ 0 by omega]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine minkowski_two m hm K hK _ _ (fun t => hx a t)
      (fun t => Finset.sum_nonneg fun i _ => hx i t) _ _ (hy a)
      (Finset.sum_nonneg fun i _ => hy i) (hxy a (Finset.mem_insert_self a s)) ?_
    exact ih fun i hi => hxy i (Finset.mem_insert_of_mem hi)

-- glue
theorem glue (B₀ : ℝ) (hB₀ : 0 < B₀) (x y z : ℝ≥0∞) (hx : x ≤ ENNReal.ofReal B₀ ^ 2)
    (hy : y ≤ ENNReal.ofReal (B₀ ^ 2 / 2)) (hz : z ≤ ENNReal.ofReal (B₀ ^ 2 / 2)) (j : ℕ) :
    ENNReal.ofReal (48 * j) * (x + y + z) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (68 * B₀ * j) := by
  have hsum : x + y + z ≤ ENNReal.ofReal (2 * B₀ ^ 2) := by
    calc x + y + z ≤ ENNReal.ofReal B₀ ^ 2 + ENNReal.ofReal (B₀ ^ 2 / 2) +
          ENNReal.ofReal (B₀ ^ 2 / 2) := by gcongr
      _ = ENNReal.ofReal (2 * B₀ ^ 2) := by
        rw [← ENNReal.ofReal_pow hB₀.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have hroot : (x + y + z) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt 2 * B₀) := by
    calc (x + y + z) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * B₀ ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal ((2 * B₀ ^ 2) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt 2 * B₀) := by
        congr 1
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hB₀.le]
  have hs2 : Real.sqrt 2 ≤ 17 / 12 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc ENNReal.ofReal (48 * j) * (x + y + z) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (48 * j) * ENNReal.ofReal (Real.sqrt 2 * B₀) := by gcongr
    _ = ENNReal.ofReal (48 * j * (Real.sqrt 2 * B₀)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (68 * B₀ * j) := by
        apply ENNReal.ofReal_le_ofReal
        have hj : (0 : ℝ) ≤ j := by positivity
        nlinarith [mul_nonneg hj hB₀.le]

-- double Khintchine
lemma khintchine_double {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ι → κ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ((Fintype.card (ι → Bool) : ℝ))⁻¹ * ∑ ε : ι → Bool, (((Fintype.card (κ → Bool) : ℝ))⁻¹ *
      ∑ ε' : κ → Bool, (∑ i, ∑ k, sgn (ε i) * sgn (ε' k) * a i k) ^ (2 * m)) ≤
      (Real.exp 1 * (2 * m)) ^ (2 * m) * (∑ i, ∑ k, a i k ^ 2) ^ m := by
  set cι : ℝ := (Fintype.card (ι → Bool) : ℝ)
  set cκ : ℝ := (Fintype.card (κ → Bool) : ℝ)
  have hcι : 0 < cι := Nat.cast_pos.2 Fintype.card_pos
  have hcκ : 0 < cκ := Nat.cast_pos.2 Fintype.card_pos
  set c : (κ → Bool) → ι → ℝ := fun ε' i => ∑ k, sgn (ε' k) * a i k with hc
  have hre : ∀ (ε : ι → Bool) (ε' : κ → Bool), ∑ i, ∑ k, sgn (ε i) * sgn (ε' k) * a i k = ∑ i, sgn (ε i) * c ε' i := by
    intro ε ε'
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hre]
  -- exchange the two averages
  have hswap : cι⁻¹ * ∑ ε : ι → Bool, (cκ⁻¹ * ∑ ε' : κ → Bool, (∑ i, sgn (ε i) * c ε' i) ^ (2 * m))
      = cκ⁻¹ * ∑ ε' : κ → Bool, cι⁻¹ * ∑ ε : ι → Bool, (∑ i, sgn (ε i) * c ε' i) ^ (2 * m) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap]
  -- inner Khintchine
  have hin : ∀ ε', cι⁻¹ * ∑ ε : ι → Bool, (∑ i, sgn (ε i) * c ε' i) ^ (2 * m) ≤
      (Real.exp 1 * (2 * m)) ^ m * (∑ i, c ε' i ^ 2) ^ m := by
    intro ε'
    refine (khintchine (c ε') m hm).trans_eq ?_
    rw [← mul_pow]
  have hk : ∀ i, ∑ ε' : κ → Bool, (c ε' i ^ 2) ^ m ≤
      cκ * (Real.exp 1 * (2 * m) * ∑ k, a i k ^ 2) ^ m := by
    intro i
    have := khintchine (fun k => a i k) m hm
    rw [inv_mul_le_iff₀ hcκ] at this
    simpa [← pow_mul, hc] using this
  have hmk := minkowski_sum m hm cκ hcκ Finset.univ (fun i ε' => c ε' i ^ 2)
    (fun i t => sq_nonneg _) (fun i => Real.exp 1 * (2 * m) * ∑ k, a i k ^ 2)
    (fun i => by positivity) (fun i _ => hk i)
  calc cκ⁻¹ * ∑ ε' : κ → Bool, cι⁻¹ * ∑ ε : ι → Bool, (∑ i, sgn (ε i) * c ε' i) ^ (2 * m)
      ≤ cκ⁻¹ * ∑ ε' : κ → Bool, (Real.exp 1 * (2 * m)) ^ m * (∑ i, c ε' i ^ 2) ^ m := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε' _ => hin ε')
          (inv_nonneg.2 hcκ.le)
    _ = cκ⁻¹ * (Real.exp 1 * (2 * m)) ^ m * ∑ ε' : κ → Bool, (∑ i, c ε' i ^ 2) ^ m := by
        rw [← Finset.mul_sum]; ring
    _ ≤ cκ⁻¹ * (Real.exp 1 * (2 * m)) ^ m *
          (cκ * (∑ i, Real.exp 1 * (2 * m) * ∑ k, a i k ^ 2) ^ m) := by
        gcongr
    _ = (Real.exp 1 * (2 * m)) ^ (2 * m) * (∑ i, ∑ k, a i k ^ 2) ^ m := by
        rw [← Finset.mul_sum, mul_pow, two_mul m, pow_add]
        field_simp
        ring

-- from P7

lemma eLpNorm_nat_pow {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f ν) (j : ℕ) (hj : 1 ≤ j) :
    eLpNorm f j ν ^ j = ∫⁻ x, ‖f x‖ₑ ^ j ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast (by omega : j ≠ 0))
    (ENNReal.natCast_ne_top j) hf]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, one_div]
  exact ENNReal.rpow_inv_natCast_pow (by omega) _

lemma lintegral_pow_le_of_prob {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : α → ℝ) (hf : AEStronglyMeasurable f ν) (j : ℕ) (hj : 1 ≤ j) :
    (∫⁻ x, ‖f x‖ₑ ∂ν) ^ j ≤ ∫⁻ x, ‖f x‖ₑ ^ j ∂ν := by
  rw [← eLpNorm_one_eq_lintegral_enorm hf, ← eLpNorm_nat_pow ν f hf j hj]
  gcongr
  exact eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hj)

lemma add_pow_le_two_pow (a b : ℝ≥0∞) (j : ℕ) (hj : 1 ≤ j) :
    (a + b) ^ j ≤ 2 ^ (j - 1) * (a ^ j + b ^ j) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := (j : ℝ)) (by exact_mod_cast hj)
  simp only [ENNReal.rpow_natCast] at h
  have e : (2 : ℝ≥0∞) ^ ((j : ℝ) - 1) = 2 ^ (j - 1) := by
    rw [← ENNReal.rpow_natCast, Nat.cast_sub hj, Nat.cast_one]
  rwa [e] at h

/-- The coordinatewise merge used in the symmetrization argument. -/
def merge {ι E : Type*} [DecidableEq ι] (A : Finset ι) (z y : ι → E) : ι → E := fun l => if l ∈ A then y l else z l

/-- The coordinatewise swap used in the symmetrization argument. -/
def swapAt {ι E : Type*} [DecidableEq ι] (A : Finset ι) (ε : ι → Bool) (w : (ι → E) × (ι → E)) :
    (ι → E) × (ι → E) :=
  (fun l => if l ∈ A ∧ ε l = false then w.2 l else w.1 l,
   fun l => if l ∈ A ∧ ε l = false then w.1 l else w.2 l)

section sym

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

lemma measurePreserving_swapAt (A : Finset ι) (ε : ι → Bool) :
    MeasurePreserving (swapAt (E := E) A ε) ((Measure.pi μ).prod (Measure.pi μ))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  classical
  have he := measurePreserving_arrowProdEquivProdArrow E E ι μ μ
  have hg : MeasurePreserving (fun (w : ι → E × E) l =>
      (if l ∈ A ∧ ε l = false then Prod.swap else id) (w l))
      (Measure.pi fun l => (μ l).prod (μ l)) (Measure.pi fun l => (μ l).prod (μ l)) := by
    refine measurePreserving_pi _ _ fun l => ?_
    split_ifs
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have hc := (he.comp hg).comp he.symm
  convert hc using 1
  funext w
  simp only [swapAt, Function.comp_apply]
  ext l <;> by_cases h : l ∈ A ∧ ε l = false <;>
    simp [h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

lemma measurePreserving_merge (A : Finset ι) :
    MeasurePreserving (fun w : (ι → E) × (ι → E) => merge A w.1 w.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  classical
  have he := measurePreserving_arrowProdEquivProdArrow E E ι μ μ
  have hg : MeasurePreserving (fun (w : ι → E × E) l =>
      (if l ∈ A then Prod.snd else Prod.fst) (w l))
      (Measure.pi fun l => (μ l).prod (μ l)) (Measure.pi μ) := by
    refine measurePreserving_pi _ _ fun l => ?_
    split_ifs
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hc := hg.comp he.symm
  convert hc using 1
  funext w
  ext l
  by_cases h : l ∈ A <;>
    simp [merge, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

end sym

section sym2

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

lemma measurable_merge_right (A : Finset ι) (z : ι → E) :
    Measurable (fun y : ι → E => merge A z y) := by
  refine measurable_pi_iff.mpr fun l => ?_
  by_cases hl : l ∈ A
  · simp only [merge, hl, ite_true]; exact measurable_pi_apply l
  · simp only [merge, hl, ite_false]; exact measurable_const

lemma measurable_merge (A : Finset ι) :
    Measurable (fun w : (ι → E) × (ι → E) => merge A w.1 w.2) := by
  refine measurable_pi_iff.mpr fun l => ?_
  by_cases hl : l ∈ A
  · simp only [merge, hl, ite_true]; exact (measurable_pi_apply l).comp measurable_snd
  · simp only [merge, hl, ite_false]; exact (measurable_pi_apply l).comp measurable_fst

theorem symmetrize (A : Finset ι) (h : ι → (ι → E) → ℝ) (C : ℝ)
    (hm : ∀ i ∈ A, Measurable (h i)) (hb : ∀ i ∈ A, ∀ z, |h i z| ≤ C)
    (hdep : ∀ i ∈ A, ∀ z z' : ι → E, z i = z' i → (∀ l ∉ A, z l = z' l) → h i z = h i z')
    (hcent : ∀ i ∈ A, ∀ z, ∫ x, h i (Function.update z i x) ∂μ i = 0)
    (j : ℕ) (hj : 1 ≤ j) :
    ∫⁻ z, ‖∑ i ∈ A, h i z‖ₑ ^ j ∂Measure.pi μ ≤
      2 ^ j * ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
        ∑ ε : ι → Bool, ∫⁻ z, ‖∑ i ∈ A, sgn (ε i) * h i z‖ₑ ^ j ∂Measure.pi μ := by
  set P := Measure.pi μ with hP
  set D : (ι → E) × (ι → E) → ℝ := fun w => ∑ i ∈ A, (h i w.1 - h i (merge A w.1 w.2)) with hD
  set Dε : (ι → Bool) → (ι → E) × (ι → E) → ℝ :=
    fun ε w => ∑ i ∈ A, sgn (ε i) * (h i w.1 - h i (merge A w.1 w.2)) with hDε
  set T : (ι → Bool) → (ι → E) → ℝ := fun ε z => ∑ i ∈ A, sgn (ε i) * h i z with hT
  have hint : ∀ i ∈ A, ∀ (ν : Measure (ι → E)) [IsProbabilityMeasure ν] (g : (ι → E) → (ι → E)),
      Measurable g → Integrable (fun y => h i (g y)) ν := by
    intro i hi ν _ g hg
    refine Integrable.of_bound ((hm i hi).comp hg).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hb i hi _
  -- step 1: representation through an independent copy
  have key1 : ∀ z, ∑ i ∈ A, h i z = ∫ y, D (z, y) ∂P := by
    intro z
    simp only [hD]
    rw [integral_finsetSum A (f := fun i y => h i z - h i (merge A z y)) fun i hi =>
      (integrable_const _).sub (hint i hi P _ (measurable_merge_right A z))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_sub (integrable_const _) (hint i hi P _ (measurable_merge_right A z)),
      integral_const]
    simp only [probReal_univ, one_smul]
    have h0 : ∫ y, h i (merge A z y) ∂P = 0 := by
      have e : ∀ y, h i (merge A z y) = h i (Function.update z i (y i)) := by
        intro y
        refine hdep i hi _ _ ?_ ?_
        · simp [merge, hi]
        · intro l hl
          have hli : l ≠ i := fun h' => hl (h' ▸ hi)
          simp [merge, hl, hli]
      simp_rw [e]
      have hmp := measurePreserving_eval μ i
      have := integral_map (μ := P) (φ := Function.eval i) hmp.measurable.aemeasurable
        (f := fun x => h i (Function.update z i x))
        (by rw [hmp.map_eq]; exact ((hm i hi).comp (measurable_update z)).aestronglyMeasurable)
      rw [hmp.map_eq] at this
      rw [← this]
      exact hcent i hi z
    rw [h0, sub_zero]
  have hDm : Measurable D := by
    refine Finset.measurable_sum _ fun i hi => ?_
    exact ((hm i hi).comp measurable_fst).sub ((hm i hi).comp (measurable_merge A))
  have hTm : ∀ ε, Measurable (T ε) := fun ε =>
    Finset.measurable_sum _ fun i hi => (hm i hi).const_mul _
  -- step 2: Jensen
  have step2 : ∀ z, ‖∑ i ∈ A, h i z‖ₑ ^ j ≤ ∫⁻ y, ‖D (z, y)‖ₑ ^ j ∂P := by
    intro z
    rw [key1 z]
    calc ‖∫ y, D (z, y) ∂P‖ₑ ^ j ≤ (∫⁻ y, ‖D (z, y)‖ₑ ∂P) ^ j := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ‖D (z, y)‖ₑ ^ j ∂P :=
          lintegral_pow_le_of_prob P _ (hDm.comp measurable_prodMk_left).aestronglyMeasurable j hj
  have hDj : Measurable fun w => ‖D w‖ₑ ^ j := hDm.enorm.pow_const j
  have step3 : ∫⁻ z, ∫⁻ y, ‖D (z, y)‖ₑ ^ j ∂P ∂P = ∫⁻ w, ‖D w‖ₑ ^ j ∂(P.prod P) :=
    (lintegral_prod _ hDj.aemeasurable).symm
  -- step 4: sign changes through coordinate swaps
  have hswap : ∀ ε w, D (swapAt A ε w) = Dε ε w := by
    intro ε w
    simp only [hD, hDε]
    refine Finset.sum_congr rfl fun i hi => ?_
    cases hε : ε i
    · -- swapped coordinate
      have e1 : h i (swapAt A ε w).1 = h i (merge A w.1 w.2) := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAt, merge, hi, hε]
        · intro l hl; simp [swapAt, merge, hl]
      have e2 : h i (merge A (swapAt A ε w).1 (swapAt A ε w).2) = h i w.1 := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAt, merge, hi, hε]
        · intro l hl; simp [swapAt, merge, hl]
      rw [e1, e2]; simp [sgn]
    · have e1 : h i (swapAt A ε w).1 = h i w.1 := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAt, hε]
        · intro l hl; simp [swapAt, hl]
      have e2 : h i (merge A (swapAt A ε w).1 (swapAt A ε w).2) = h i (merge A w.1 w.2) := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAt, merge, hi, hε]
        · intro l hl; simp [swapAt, merge, hl]
      rw [e1, e2]; simp [sgn]
  have step4 : ∀ ε, ∫⁻ w, ‖D w‖ₑ ^ j ∂(P.prod P) = ∫⁻ w, ‖Dε ε w‖ₑ ^ j ∂(P.prod P) := by
    intro ε
    rw [← (measurePreserving_swapAt μ A ε).lintegral_comp hDj]
    simp_rw [hswap]
    rfl
  -- step 5: triangle inequality
  have step5 : ∀ ε, ∫⁻ w, ‖Dε ε w‖ₑ ^ j ∂(P.prod P) ≤ 2 ^ j * ∫⁻ z, ‖T ε z‖ₑ ^ j ∂P := by
    intro ε
    have hsplit : ∀ w, Dε ε w = T ε w.1 - T ε (merge A w.1 w.2) := by
      intro w
      simp only [hDε, hT, mul_sub, Finset.sum_sub_distrib]
    have hTj : Measurable fun z => ‖T ε z‖ₑ ^ j := (hTm ε).enorm.pow_const j
    have hF : Measurable fun w : (ι → E) × (ι → E) => ‖T ε w.1‖ₑ ^ j := hTj.comp measurable_fst
    have hG : Measurable fun w : (ι → E) × (ι → E) => ‖T ε (merge A w.1 w.2)‖ₑ ^ j :=
      hTj.comp (measurable_merge A)
    have hpt : ∀ w, ‖Dε ε w‖ₑ ^ j ≤
        2 ^ (j - 1) * (‖T ε w.1‖ₑ ^ j + ‖T ε (merge A w.1 w.2)‖ₑ ^ j) := by
      intro w
      rw [hsplit]
      calc ‖T ε w.1 - T ε (merge A w.1 w.2)‖ₑ ^ j
          ≤ (‖T ε w.1‖ₑ + ‖T ε (merge A w.1 w.2)‖ₑ) ^ j := by
            gcongr; exact enorm_sub_le
        _ ≤ _ := add_pow_le_two_pow _ _ j hj
    have e1 : ∫⁻ w, 2 ^ (j - 1) * (‖T ε w.1‖ₑ ^ j + ‖T ε (merge A w.1 w.2)‖ₑ ^ j) ∂(P.prod P)
        = 2 ^ (j - 1) * (∫⁻ w, ‖T ε w.1‖ₑ ^ j ∂(P.prod P) +
            ∫⁻ w, ‖T ε (merge A w.1 w.2)‖ₑ ^ j ∂(P.prod P)) := by
      have h1 := lintegral_const_mul (μ := P.prod P) (2 ^ (j - 1)) (hF.add hG)
      simp only [Pi.add_apply] at h1
      rw [h1, lintegral_add_left hF]
    have e2 : ∫⁻ w, ‖T ε w.1‖ₑ ^ j ∂(P.prod P) = ∫⁻ z, ‖T ε z‖ₑ ^ j ∂P :=
      (measurePreserving_fst (μ := P) (ν := P)).lintegral_comp hTj
    have e3 : ∫⁻ w, ‖T ε (merge A w.1 w.2)‖ₑ ^ j ∂(P.prod P) = ∫⁻ z, ‖T ε z‖ₑ ^ j ∂P :=
      (measurePreserving_merge μ A).lintegral_comp hTj
    calc ∫⁻ w, ‖Dε ε w‖ₑ ^ j ∂(P.prod P)
        ≤ ∫⁻ w, 2 ^ (j - 1) * (‖T ε w.1‖ₑ ^ j + ‖T ε (merge A w.1 w.2)‖ₑ ^ j) ∂(P.prod P) :=
          lintegral_mono hpt
      _ = 2 ^ (j - 1) * (2 * ∫⁻ z, ‖T ε z‖ₑ ^ j ∂P) := by rw [e1, e2, e3, two_mul]
      _ = 2 ^ j * ∫⁻ z, ‖T ε z‖ₑ ^ j ∂P := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
  -- assemble
  have hc0 : ((Fintype.card (ι → Bool) : ℝ≥0∞)) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ι → Bool)).ne'
  have hctop : ((Fintype.card (ι → Bool) : ℝ≥0∞)) ≠ ∞ := ENNReal.natCast_ne_top _
  calc ∫⁻ z, ‖∑ i ∈ A, h i z‖ₑ ^ j ∂P ≤ ∫⁻ z, ∫⁻ y, ‖D (z, y)‖ₑ ^ j ∂P ∂P :=
        lintegral_mono step2
    _ = ∫⁻ w, ‖D w‖ₑ ^ j ∂(P.prod P) := step3
    _ = ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
          ∑ ε : ι → Bool, ∫⁻ w, ‖Dε ε w‖ₑ ^ j ∂(P.prod P) := by
        simp_rw [← step4]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
          ∑ ε : ι → Bool, 2 ^ j * ∫⁻ z, ‖T ε z‖ₑ ^ j ∂P := by
        gcongr with ε _
        exact step5 ε
    _ = 2 ^ j * ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
          ∑ ε : ι → Bool, ∫⁻ z, ‖∑ i ∈ A, sgn (ε i) * h i z‖ₑ ^ j ∂P := by
        rw [← Finset.mul_sum]; ring

end sym2

-- from P8
section comb

variable {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
  [∀ i, IsProbabilityMeasure (μ i)] (b : Fin n → Fin n → E → E → ℝ)

/-- The weight of the pair `p` at the configuration `z`. -/
noncomputable def wgt (p : Fin n × Fin n) (z : Fin n → E) : ℝ≥0∞ :=
  ‖b p.1 p.2 (z p.1) (z p.2)‖ₑ ^ 2

/-- The cost of a pair given the set of already visited indices. -/
noncomputable def cost (B L M : ℝ≥0∞) (V : Finset (Fin n)) (p : Fin n × Fin n) : ℝ≥0∞ :=
  if p.1 ∈ V ∧ p.2 ∈ V then M ^ 2 else if p.1 ∉ V ∧ p.2 ∉ V then B ^ 2 else L ^ 2

lemma lmarginal_const_mul_indep (s V : Finset (Fin n)) (hsV : ∀ l ∈ s, l ∉ V)
    (Q : (Fin n → E) → ℝ≥0∞) (hQ : ∀ z z' : Fin n → E, (∀ l ∈ V, z l = z' l) → Q z = Q z')
    (c : ℝ≥0∞) (z : Fin n → E) :
    (∫⋯∫⁻_s, (fun z => c * Q z) ∂μ) z = c * Q z := by
  simp only [lmarginal]
  have e : ∀ y : (i : s) → E, Q (Function.updateFinset z s y) = Q z := by
    intro y
    refine hQ _ _ fun l hl => ?_
    have : l ∉ s := fun h => hsV l h hl
    simp [Function.updateFinset_def, this]
  simp_rw [e]
  rw [lintegral_const, measure_univ, mul_one]

variable {μ b}

theorem peel (B L M : ℝ≥0∞) (p : Fin n × Fin n) (hp : p.1 < p.2)
    (hm : Measurable (Function.uncurry (b p.1 p.2)))
    (hM : ∀ z z', ‖b p.1 p.2 z z'‖ₑ ≤ M)
    (hB : ∫⁻ q, ‖b p.1 p.2 q.1 q.2‖ₑ ^ 2 ∂(μ p.1).prod (μ p.2) ≤ B ^ 2)
    (hL1 : ∀ z, ∫⁻ z', ‖b p.1 p.2 z z'‖ₑ ^ 2 ∂μ p.2 ≤ L ^ 2)
    (hL2 : ∀ z', ∫⁻ z, ‖b p.1 p.2 z z'‖ₑ ^ 2 ∂μ p.1 ≤ L ^ 2)
    (V : Finset (Fin n)) (Q : (Fin n → E) → ℝ≥0∞) (hQm : Measurable Q)
    (hQ : ∀ z z' : Fin n → E, (∀ l ∈ V, z l = z' l) → Q z = Q z') :
    ∫⁻ z, Q z * wgt b p z ∂Measure.pi μ ≤ cost B L M V p * ∫⁻ z, Q z ∂Measure.pi μ := by
  obtain ⟨i, k⟩ := p
  replace hp : i < k := hp
  replace hm : Measurable (Function.uncurry (b i k)) := hm
  replace hM : ∀ z z', ‖b i k z z'‖ₑ ≤ M := hM
  replace hB : ∫⁻ q, ‖b i k q.1 q.2‖ₑ ^ 2 ∂(μ i).prod (μ k) ≤ B ^ 2 := hB
  replace hL1 : ∀ z, ∫⁻ z', ‖b i k z z'‖ₑ ^ 2 ∂μ k ≤ L ^ 2 := hL1
  replace hL2 : ∀ z', ∫⁻ z, ‖b i k z z'‖ₑ ^ 2 ∂μ i ≤ L ^ 2 := hL2
  have hik : i ≠ k := hp.ne
  have hs1 : ∀ z, Measurable fun x => ‖b i k z x‖ₑ ^ 2 := fun z =>
    (show Measurable fun x => Function.uncurry (b i k) (z, x) from
      hm.comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2
  have hs2 : ∀ z', Measurable fun x => ‖b i k x z'‖ₑ ^ 2 := fun z' =>
    (show Measurable fun x => Function.uncurry (b i k) (x, z') from
      hm.comp (measurable_id.prodMk measurable_const)).enorm.pow_const 2
  have hpm : Measurable fun q : E × E => ‖b i k q.1 q.2‖ₑ ^ 2 := hm.enorm.pow_const 2
  have hw : Measurable (wgt b (i, k)) := by
    have h2 : Measurable fun z : Fin n → E => (z i, z k) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact (hm.comp h2).enorm.pow_const 2
  have hf : Measurable fun z => Q z * wgt b (i, k) z := hQm.mul hw
  have hg : ∀ c : ℝ≥0∞, Measurable fun z => c * Q z := fun c => hQm.const_mul c
  have hRHS : ∀ c : ℝ≥0∞, c * ∫⁻ z, Q z ∂Measure.pi μ = ∫⁻ z, c * Q z ∂Measure.pi μ :=
    fun c => (lintegral_const_mul c hQm).symm
  by_cases hiV : i ∈ V <;> by_cases hkV : k ∈ V
  · -- no new index
    have hc : cost B L M V (i, k) = M ^ 2 := by simp [cost, hiV, hkV]
    rw [hc, hRHS]
    refine lintegral_mono fun z => ?_
    rw [mul_comm]
    gcongr
    simp only [wgt]
    gcongr
    exact hM _ _
  · -- `k` is new
    have hc : cost B L M V (i, k) = L ^ 2 := by simp [cost, hiV, hkV]
    rw [hc, hRHS]
    refine lintegral_le_of_lmarginal_le {k} hf (hg _) fun z => ?_
    rw [lmarginal_const_mul_indep μ {k} V (by simpa using hkV) Q hQ, lmarginal_singleton]
    have e : ∀ x, Q (Function.update z k x) * wgt b (i, k) (Function.update z k x) =
        Q z * ‖b i k (z i) x‖ₑ ^ 2 := by
      intro x
      rw [hQ (Function.update z k x) z fun l hl => by
        have : l ≠ k := fun h => hkV (h ▸ hl)
        simp [this]]
      simp [wgt, Function.update_of_ne hik]
    simp_rw [e]
    rw [lintegral_const_mul _ (hs1 _), mul_comm]
    gcongr
    exact hL1 _
  · -- `i` is new
    have hc : cost B L M V (i, k) = L ^ 2 := by simp [cost, hiV, hkV]
    rw [hc, hRHS]
    refine lintegral_le_of_lmarginal_le {i} hf (hg _) fun z => ?_
    rw [lmarginal_const_mul_indep μ {i} V (by simpa using hiV) Q hQ, lmarginal_singleton]
    have e : ∀ x, Q (Function.update z i x) * wgt b (i, k) (Function.update z i x) =
        Q z * ‖b i k x (z k)‖ₑ ^ 2 := by
      intro x
      rw [hQ (Function.update z i x) z fun l hl => by
        have : l ≠ i := fun h => hiV (h ▸ hl)
        simp [this]]
      simp [wgt, Function.update_of_ne hik.symm]
    simp_rw [e]
    rw [lintegral_const_mul _ (hs2 _), mul_comm]
    gcongr
    exact hL2 _
  · -- both indices are new
    have hc : cost B L M V (i, k) = B ^ 2 := by simp [cost, hiV, hkV]
    rw [hc, hRHS]
    have hki : k ∉ ({i} : Finset (Fin n)) := by simpa using hik.symm
    refine lintegral_le_of_lmarginal_le (insert k {i}) hf (hg _) fun z => ?_
    rw [lmarginal_const_mul_indep μ (insert k {i}) V (by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption) Q hQ]
    rw [lmarginal_insert' _ hf hki, lmarginal_singleton]
    have e : ∀ x y, Q (Function.update (Function.update z i x) k y) *
        wgt b (i, k) (Function.update (Function.update z i x) k y) =
        Q z * ‖b i k x y‖ₑ ^ 2 := by
      intro x y
      rw [hQ _ z fun l hl => by
        have h1 : l ≠ k := fun h => hkV (h ▸ hl)
        have h2 : l ≠ i := fun h => hiV (h ▸ hl)
        simp [h1, h2]]
      simp [wgt, Function.update_of_ne hik]
    simp_rw [e]
    have hmeas_inner : Measurable fun x => ∫⁻ y, ‖b i k x y‖ₑ ^ 2 ∂μ k :=
      hpm.lintegral_prod_right'
    rw [show (fun x => ∫⁻ y, Q z * ‖b i k x y‖ₑ ^ 2 ∂μ k) =
        fun x => Q z * ∫⁻ y, ‖b i k x y‖ₑ ^ 2 ∂μ k from funext fun x =>
          lintegral_const_mul _ (hs1 x),
      lintegral_const_mul _ hmeas_inner, mul_comm]
    gcongr
    exact (lintegral_prod _ hpm.aemeasurable).symm.trans_le hB

end comb

section comb2

variable {E : Type*} [MeasurableSpace E] {n : ℕ} {μ : Fin n → Measure E}
  [∀ i, IsProbabilityMeasure (μ i)] {b : Fin n → Fin n → E → E → ℝ}

lemma card_sq_sum (V : Finset (Fin n)) (c : ℝ≥0∞) :
    ∑ p : Fin n × Fin n, (if p.1 ∈ V ∧ p.2 ∈ V then c else 0) = (V.card : ℝ≥0∞) ^ 2 * c := by
  rw [Fintype.sum_prod_type]
  have : ∀ a b : Fin n, (if a ∈ V ∧ b ∈ V then c else 0) =
      (if a ∈ V then 1 else 0) * ((if b ∈ V then 1 else 0) * c) := by
    intro a b; by_cases ha : a ∈ V <;> by_cases hb : b ∈ V <;> simp [ha, hb]
  simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul]
  simp [Finset.sum_ite_mem, sq, mul_assoc]

lemma card_fst_sum (V : Finset (Fin n)) (c : ℝ≥0∞) :
    ∑ p : Fin n × Fin n, (if p.1 ∈ V then c else 0) = (V.card : ℝ≥0∞) * n * c := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Finset.sum_ite_mem, mul_comm, mul_left_comm, mul_assoc]

lemma card_snd_sum (V : Finset (Fin n)) (c : ℝ≥0∞) :
    ∑ p : Fin n × Fin n, (if p.2 ∈ V then c else 0) = (V.card : ℝ≥0∞) * n * c := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_mem, mul_comm, mul_left_comm, mul_assoc]

lemma cost_sum_le (B L M : ℝ≥0∞) (V : Finset (Fin n)) (j : ℕ) (hV : V.card ≤ j) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), cost B L M V p ≤
      (n : ℝ≥0∞) ^ 2 * B ^ 2 + 2 * j * n * L ^ 2 + (j : ℝ≥0∞) ^ 2 * M ^ 2 := by
  have hpt : ∀ p : Fin n × Fin n, cost B L M V p ≤
      B ^ 2 + ((if p.1 ∈ V then L ^ 2 else 0) + (if p.2 ∈ V then L ^ 2 else 0)) +
        (if p.1 ∈ V ∧ p.2 ∈ V then M ^ 2 else 0) := by
    intro p
    unfold cost
    by_cases h1 : p.1 ∈ V <;> by_cases h2 : p.2 ∈ V <;> simp [h1, h2]
  have hVj : (V.card : ℝ≥0∞) ≤ j := by exact_mod_cast hV
  calc ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), cost B L M V p
      ≤ ∑ p : Fin n × Fin n, cost B L M V p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ p : Fin n × Fin n, (B ^ 2 + ((if p.1 ∈ V then L ^ 2 else 0) +
          (if p.2 ∈ V then L ^ 2 else 0)) + (if p.1 ∈ V ∧ p.2 ∈ V then M ^ 2 else 0)) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = (n : ℝ≥0∞) ^ 2 * B ^ 2 + 2 * V.card * n * L ^ 2 + (V.card : ℝ≥0∞) ^ 2 * M ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          card_sq_sum, card_fst_sum, card_snd_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring
    _ ≤ (n : ℝ≥0∞) ^ 2 * B ^ 2 + 2 * j * n * L ^ 2 + (j : ℝ≥0∞) ^ 2 * M ^ 2 := by
        gcongr

theorem moment_ind (B L M : ℝ≥0∞) (j : ℕ)
    (hm : ∀ i k, i < k → Measurable (Function.uncurry (b i k)))
    (hM : ∀ i k, i < k → ∀ z z', ‖b i k z z'‖ₑ ≤ M)
    (hB : ∀ i k, i < k → ∫⁻ q, ‖b i k q.1 q.2‖ₑ ^ 2 ∂(μ i).prod (μ k) ≤ B ^ 2)
    (hL1 : ∀ i k, i < k → ∀ z, ∫⁻ z', ‖b i k z z'‖ₑ ^ 2 ∂μ k ≤ L ^ 2)
    (hL2 : ∀ i k, i < k → ∀ z', ∫⁻ z, ‖b i k z z'‖ₑ ^ 2 ∂μ i ≤ L ^ 2) :
    ∀ m : ℕ, ∀ (V : Finset (Fin n)) (Q : (Fin n → E) → ℝ≥0∞), Measurable Q →
      (∀ z z' : Fin n → E, (∀ l ∈ V, z l = z' l) → Q z = Q z') → V.card + 2 * m ≤ j →
      ∫⁻ z, Q z * (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          wgt b p z) ^ m ∂Measure.pi μ ≤
        ((n : ℝ≥0∞) ^ 2 * B ^ 2 + 2 * j * n * L ^ 2 + (j : ℝ≥0∞) ^ 2 * M ^ 2) ^ m *
          ∫⁻ z, Q z ∂Measure.pi μ := by
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hS
  set Δ := (n : ℝ≥0∞) ^ 2 * B ^ 2 + 2 * j * n * L ^ 2 + (j : ℝ≥0∞) ^ 2 * M ^ 2 with hΔ
  have hwm : ∀ p ∈ S, Measurable (wgt b p) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    have h2 : Measurable fun z : Fin n → E => (z p.1, z p.2) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact ((hm _ _ hlt).comp h2).enorm.pow_const 2
  have hsum : Measurable fun z => ∑ p ∈ S, wgt b p z := Finset.measurable_sum _ hwm
  intro m
  induction m with
  | zero => intro V Q _ _ _; simp
  | succ m ih =>
    intro V Q hQm hQ hcard
    have e : ∀ z, Q z * (∑ p ∈ S, wgt b p z) ^ (m + 1) =
        ∑ p ∈ S, (Q z * wgt b p z) * (∑ p ∈ S, wgt b p z) ^ m := by
      intro z
      rw [pow_succ', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    simp_rw [e]
    have hfs := lintegral_finsetSum (μ := Measure.pi μ) S
      (f := fun p z => Q z * wgt b p z * (∑ p ∈ S, wgt b p z) ^ m)
      fun p hp => ((hQm.mul (hwm p hp)).mul (hsum.pow_const m))
    rw [hfs]
    calc ∑ p ∈ S, ∫⁻ z, (Q z * wgt b p z) * (∑ p ∈ S, wgt b p z) ^ m ∂Measure.pi μ
        ≤ ∑ p ∈ S, Δ ^ m * ∫⁻ z, Q z * wgt b p z ∂Measure.pi μ := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine ih (V ∪ {p.1, p.2}) _ (hQm.mul (hwm p hp)) ?_ ?_
          · intro z z' hzz'
            rw [hQ z z' fun l hl => hzz' l (Finset.mem_union_left _ hl)]
            have h1 := hzz' p.1 (by simp)
            have h2 := hzz' p.2 (by simp)
            simp only [wgt, h1, h2]
          · have := Finset.card_union_le V {p.1, p.2}
            have h2 : ({p.1, p.2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
            omega
      _ ≤ ∑ p ∈ S, Δ ^ m * (cost B L M V p * ∫⁻ z, Q z ∂Measure.pi μ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
          gcongr
          exact peel B L M p hlt (hm _ _ hlt) (hM _ _ hlt) (hB _ _ hlt) (hL1 _ _ hlt)
            (hL2 _ _ hlt) V Q hQm hQ
      _ = Δ ^ m * (∑ p ∈ S, cost B L M V p) * ∫⁻ z, Q z ∂Measure.pi μ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ ≤ Δ ^ m * Δ * ∫⁻ z, Q z ∂Measure.pi μ := by
          gcongr
          exact cost_sum_le B L M V j (by omega)
      _ = Δ ^ (m + 1) * ∫⁻ z, Q z ∂Measure.pi μ := by rw [pow_succ]

end comb2

section decoupled

lemma enorm_pow_even (x : ℝ) (m : ℕ) : ‖x‖ₑ ^ (2 * m) = ENNReal.ofReal (x ^ (2 * m)) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), pow_mul, pow_mul, sq_abs]

lemma pointwise_khin {n : ℕ} (a : Fin n → Fin n → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ((Fintype.card (Fin n → Bool) : ℝ≥0∞))⁻¹ * ∑ ε : Fin n → Bool,
      (((Fintype.card (Fin n → Bool) : ℝ≥0∞))⁻¹ * ∑ ε' : Fin n → Bool,
        ‖∑ i, ∑ k, sgn (ε i) * sgn (ε' k) * a i k‖ₑ ^ (2 * m)) ≤
      ENNReal.ofReal ((Real.exp 1 * (2 * m)) ^ (2 * m)) * (∑ i, ∑ k, ‖a i k‖ₑ ^ 2) ^ m := by
  set c : ℕ := Fintype.card (Fin n → Bool)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 Fintype.card_pos
  have hcinv : ((c : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((c : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
  have hL : ((c : ℝ≥0∞))⁻¹ * ∑ ε : Fin n → Bool, (((c : ℝ≥0∞))⁻¹ * ∑ ε' : Fin n → Bool,
        ‖∑ i, ∑ k, sgn (ε i) * sgn (ε' k) * a i k‖ₑ ^ (2 * m)) =
      ENNReal.ofReal ((c : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ((c : ℝ)⁻¹ * ∑ ε' : Fin n → Bool,
        (∑ i, ∑ k, sgn (ε i) * sgn (ε' k) * a i k) ^ (2 * m))) := by
    simp_rw [enorm_pow_even, hcinv]
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun ε _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun ε' _ => by rw [pow_mul]; positivity)]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun ε' _ => by
      rw [pow_mul]; positivity]
  have hR : (∑ i, ∑ k, ‖a i k‖ₑ ^ 2) = ENNReal.ofReal (∑ i, ∑ k, a i k ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := enorm_pow_even (a i k) 1
    simpa using this
  rw [hL, hR, ← ENNReal.ofReal_pow (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (khintchine_double a m hm)

end decoupled

section decoupled2

variable {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
  [∀ i, IsProbabilityMeasure (μ i)] (b : Fin n → Fin n → E → E → ℝ)

lemma measurable_term (i k : Fin n) (hm : Measurable (Function.uncurry (b i k))) :
    Measurable fun z : Fin n → E => b i k (z i) (z k) := by
  have h2 : Measurable fun z : Fin n → E => (z i, z k) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  exact hm.comp h2

lemma abs_sum_le_n {s : Finset (Fin n)} (f : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k ∈ s, |f k| ≤ C) : |∑ k ∈ s, f k| ≤ n * C := by
  calc |∑ k ∈ s, f k| ≤ ∑ k ∈ s, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, C := Finset.sum_le_sum hf
    _ = s.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * C := by
        gcongr
        exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)

theorem decoupled_bound (Mr : ℝ) (hMr : 0 ≤ Mr)
    (hm : ∀ i k, i < k → Measurable (Function.uncurry (b i k)))
    (hbd : ∀ i k, i < k → ∀ z z', |b i k z z'| ≤ Mr)
    (hc1 : ∀ i k, i < k → ∀ z, ∫ z', b i k z z' ∂μ k = 0)
    (hc2 : ∀ i k, i < k → ∀ z', ∫ z, b i k z z' ∂μ i = 0)
    (I : Finset (Fin n)) (m : ℕ) (hm1 : 1 ≤ m) :
    ∫⁻ z, ‖∑ i ∈ I, ∑ k ∈ Iᶜ.filter (fun k => i < k), b i k (z i) (z k)‖ₑ ^ (2 * m)
        ∂Measure.pi μ ≤
      2 ^ (2 * m) * 2 ^ (2 * m) * ENNReal.ofReal ((Real.exp 1 * (2 * m)) ^ (2 * m)) *
        ∫⁻ z, (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          wgt b p z) ^ m ∂Measure.pi μ := by
  set j := 2 * m with hj
  have hj1 : 1 ≤ j := by omega
  set P := Measure.pi μ with hP
  set c : ℝ≥0∞ := ((Fintype.card (Fin n → Bool) : ℝ≥0∞)) with hcdef
  have hint : ∀ i k, i < k → ∀ (g : E → E × E), Measurable g → ∀ (ν : Measure E)
      [IsProbabilityMeasure ν], Integrable (fun x => b i k (g x).1 (g x).2) ν := by
    intro i k hik g hg ν _
    refine Integrable.of_bound ((hm i k hik).comp hg).aestronglyMeasurable Mr ?_
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbd i k hik _ _
  -- first symmetrization (in the variables indexed by `I`)
  set h : Fin n → (Fin n → E) → ℝ :=
    fun i z => ∑ k ∈ Iᶜ.filter (fun k => i < k), b i k (z i) (z k) with hh
  have D1 := symmetrize μ I h (n * Mr)
    (fun i _ => Finset.measurable_sum _ fun k hk =>
      measurable_term b i k (hm i k (Finset.mem_filter.1 hk).2))
    (fun i _ z => abs_sum_le_n _ Mr hMr fun k hk => hbd i k (Finset.mem_filter.1 hk).2 _ _)
    (fun i hi z z' hzi hz => by
      simp only [hh]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkI : k ∉ I := by simpa using (Finset.mem_filter.1 hk).1
      rw [hzi, hz k hkI])
    (fun i hi z => by
      simp only [hh]
      rw [integral_finsetSum _ fun k hk => ?_]
      · refine Finset.sum_eq_zero fun k hk => ?_
        have hkI : k ∉ I := by simpa using (Finset.mem_filter.1 hk).1
        have hki : k ≠ i := fun h' => hkI (h' ▸ hi)
        simp only [Function.update_self, Function.update_of_ne hki]
        exact hc2 i k (Finset.mem_filter.1 hk).2 _
      · have hki : k ≠ i := fun h' => (by simpa using (Finset.mem_filter.1 hk).1 : k ∉ I) (h' ▸ hi)
        simp only [Function.update_self, Function.update_of_ne hki]
        exact hint i k (Finset.mem_filter.1 hk).2 (fun x => (x, z k))
          (measurable_id.prodMk measurable_const) _)
    j hj1
  -- reorganisation of the signed sum
  set h' : (Fin n → Bool) → Fin n → (Fin n → E) → ℝ :=
    fun ε k z => ∑ i ∈ I.filter (fun i => i < k), sgn (ε i) * b i k (z i) (z k) with hh'
  have hreorg : ∀ (ε : Fin n → Bool) (z : Fin n → E), ∑ i ∈ I, sgn (ε i) * h i z = ∑ k ∈ Iᶜ, h' ε k z := by
    intro ε z
    simp only [hh, hh', Finset.mul_sum]
    refine Finset.sum_comm' fun i k => ?_
    simp only [Finset.mem_filter, Finset.mem_compl]
    tauto
  have hsgn : ∀ b : Bool, |sgn b| = 1 := fun b => by cases b <;> simp [sgn]
  -- second symmetrization (in the variables indexed by `Iᶜ`)
  have D2 : ∀ ε, ∫⁻ z, ‖∑ k ∈ Iᶜ, h' ε k z‖ₑ ^ j ∂P ≤ 2 ^ j * c⁻¹ *
      ∑ ε' : Fin n → Bool, ∫⁻ z, ‖∑ k ∈ Iᶜ, sgn (ε' k) * h' ε k z‖ₑ ^ j ∂P := by
    intro ε
    refine symmetrize μ Iᶜ (h' ε) (n * Mr)
      (fun k _ => Finset.measurable_sum _ fun i hi =>
        (measurable_term b i k (hm i k (Finset.mem_filter.1 hi).2)).const_mul _)
      (fun k _ z => abs_sum_le_n _ Mr hMr fun i hi => by
        rw [abs_mul, hsgn, one_mul]; exact hbd i k (Finset.mem_filter.1 hi).2 _ _)
      (fun k hk z z' hzk hz => by
        simp only [hh']
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiI : i ∉ Iᶜ := by simpa using (Finset.mem_filter.1 hi).1
        rw [hzk, hz i hiI])
      (fun k hk z => ?_) j hj1
    simp only [hh']
    have hkI : k ∉ I := by simpa using hk
    rw [integral_finsetSum _ fun i hi => ?_]
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i ≠ k := fun h' => hkI (h' ▸ (Finset.mem_filter.1 hi).1)
      simp only [Function.update_self, Function.update_of_ne hik]
      rw [integral_const_mul, hc1 i k (Finset.mem_filter.1 hi).2 _, mul_zero]
    · have hik : i ≠ k := fun h' => hkI (h' ▸ (Finset.mem_filter.1 hi).1)
      simp only [Function.update_self, Function.update_of_ne hik]
      exact (hint i k (Finset.mem_filter.1 hi).2 (fun x => (z i, x))
        (measurable_const.prodMk measurable_id) _).const_mul _
  -- the doubly signed sum as a bilinear form
  set a : (Fin n → E) → Fin n → Fin n → ℝ :=
    fun z i k => if i ∈ I ∧ k ∉ I ∧ i < k then b i k (z i) (z k) else 0 with ha
  have hbil : ∀ (ε ε' : Fin n → Bool) (z : Fin n → E), ∑ k ∈ Iᶜ, sgn (ε' k) * h' ε k z =
      ∑ i, ∑ k, sgn (ε i) * sgn (ε' k) * a z i k := by
    intro ε ε' z
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ Iᶜ) fun k _ hk => ?_]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkI : k ∉ I := by simpa using hk
      have e1 : ∀ i, sgn (ε i) * sgn (ε' k) * a z i k = if (i ∈ I ∧ i < k) then
          sgn (ε' k) * (sgn (ε i) * b i k (z i) (z k)) else 0 := by
        intro i
        by_cases hc : i ∈ I ∧ i < k
        · simp only [ha, hc, hkI, not_false_eq_true, and_self, if_true]; ring
        · have : ¬(i ∈ I ∧ k ∉ I ∧ i < k) := fun h' => hc ⟨h'.1, h'.2.2⟩
          simp only [ha, this, hc, if_false, mul_zero]
      have hfil : I.filter (fun i => i < k) = Finset.univ.filter (fun i => i ∈ I ∧ i < k) := by
        ext i; simp
      simp_rw [e1]
      rw [← Finset.sum_filter, ← hfil]
      simp only [hh', Finset.mul_sum]
    · have hkI : k ∈ I := by simpa using hk
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [ha, hkI]
  -- measurability of the integrands
  have hmeasF : ∀ ε ε' : Fin n → Bool, Measurable fun z =>
      ‖∑ k ∈ Iᶜ, sgn (ε' k) * h' ε k z‖ₑ ^ j := by
    intro ε ε'
    refine (Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun i hi =>
      (measurable_term b i k (hm i k (Finset.mem_filter.1 hi).2)).const_mul _).const_mul _).enorm.pow_const j
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hS
  have hwm : Measurable fun z => (∑ p ∈ S, wgt b p z) ^ m := by
    refine (Finset.measurable_sum _ fun p hp => ?_).pow_const m
    exact (measurable_term b p.1 p.2 (hm _ _ (Finset.mem_filter.1 hp).2)).enorm.pow_const 2
  -- comparison of the quadratic form with the weights
  have hquad : ∀ z, ∑ i, ∑ k, ‖a z i k‖ₑ ^ 2 ≤ ∑ p ∈ S, wgt b p z := by
    intro z
    rw [← Fintype.sum_prod_type' (f := fun i k => ‖a z i k‖ₑ ^ 2)]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun p _ hp => ?_]
    · refine Finset.sum_le_sum fun p hp => ?_
      simp only [ha, wgt]
      split_ifs
      · exact le_rfl
      · simp
    · have : ¬ p.1 < p.2 := by simpa [hS] using hp
      simp [ha, this]
  set K := ENNReal.ofReal ((Real.exp 1 * (2 * m)) ^ (2 * m)) with hK
  calc ∫⁻ z, ‖∑ i ∈ I, ∑ k ∈ Iᶜ.filter (fun k => i < k), b i k (z i) (z k)‖ₑ ^ j ∂P
      = ∫⁻ z, ‖∑ i ∈ I, h i z‖ₑ ^ j ∂P := rfl
    _ ≤ 2 ^ j * c⁻¹ * ∑ ε : Fin n → Bool, ∫⁻ z, ‖∑ i ∈ I, sgn (ε i) * h i z‖ₑ ^ j ∂P := D1
    _ = 2 ^ j * c⁻¹ * ∑ ε : Fin n → Bool, ∫⁻ z, ‖∑ k ∈ Iᶜ, h' ε k z‖ₑ ^ j ∂P := by
        simp_rw [hreorg]
    _ ≤ 2 ^ j * c⁻¹ * ∑ ε : Fin n → Bool, (2 ^ j * c⁻¹ *
          ∑ ε' : Fin n → Bool, ∫⁻ z, ‖∑ k ∈ Iᶜ, sgn (ε' k) * h' ε k z‖ₑ ^ j ∂P) := by
        gcongr with ε _
        exact D2 ε
    _ = 2 ^ j * 2 ^ j * ∫⁻ z, c⁻¹ * ∑ ε : Fin n → Bool, (c⁻¹ * ∑ ε' : Fin n → Bool,
          ‖∑ i, ∑ k, sgn (ε i) * sgn (ε' k) * a z i k‖ₑ ^ j) ∂P := by
        simp_rw [← hbil]
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ε _ =>
          (Finset.measurable_sum _ fun ε' _ => hmeasF ε ε').const_mul _),
          lintegral_finsetSum _ fun ε _ =>
            (Finset.measurable_sum _ fun ε' _ => hmeasF ε ε').const_mul _]
        simp_rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ε' _ => hmeasF _ ε'),
          lintegral_finsetSum _ fun ε' _ => hmeasF _ ε']
        simp_rw [← Finset.mul_sum]
        ring
    _ ≤ 2 ^ j * 2 ^ j * ∫⁻ z, K * (∑ p ∈ S, wgt b p z) ^ m ∂P := by
        refine mul_le_mul_right (lintegral_mono fun z => ?_) _
        exact (pointwise_khin (a z) m hm1).trans
          (mul_le_mul_right (pow_le_pow_left' (hquad z) m) _)
    _ = 2 ^ j * 2 ^ j * K * ∫⁻ z, (∑ p ∈ S, wgt b p z) ^ m ∂P := by
        rw [lintegral_const_mul _ hwm]; ring

end decoupled2

section decouple

lemma count_pairs {n : ℕ} (i k : Fin n) (hik : i ≠ k) :
    ∑ ε : Fin n → Bool, (if ε i = true ∧ ε k = false then (1 : ℝ) else 0) = 2 ^ (n - 2) := by
  classical
  set g : Fin n → Bool → ℝ := fun l b =>
    if l = i then (if b then 1 else 0) else if l = k then (if b then 0 else 1) else 1 with hg
  have hpt : ∀ ε : Fin n → Bool, (if ε i = true ∧ ε k = false then (1 : ℝ) else 0) =
      ∏ l, g l (ε l) := by
    intro ε
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩)]
    rw [Finset.prod_eq_one fun l hl => by
      have h1 : l ≠ k := (Finset.mem_erase.1 hl).1
      have h2 : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      simp [hg, h1, h2]]
    cases hεi : ε i <;> cases hεk : ε k <;> simp [hg, hik.symm, hεi, hεk]
  simp_rw [hpt]
  rw [← Fintype.prod_sum g]
  have hs : ∀ l, ∑ b : Bool, g l b = if l = i ∨ l = k then 1 else 2 := by
    intro l
    by_cases h1 : l = i
    · subst h1; simp [hg]
    · by_cases h2 : l = k
      · subst h2; simp [hg, h1]
      · simp [hg, h1, h2]
  simp_rw [hs]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have : Finset.univ.filter (fun l : Fin n => ¬(l = i ∨ l = k)) = Finset.univ \ {i, k} := by
    ext l; simp
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hik,
    Finset.card_univ, Fintype.card_fin]

/-- The random half used for decoupling. -/
def half {n : ℕ} (ε : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun l => ε l = true

lemma decouple_identity {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ ε : Fin n → Bool, ∑ i ∈ half ε, ∑ k ∈ (half ε)ᶜ.filter (fun k => i < k), f i k =
      2 ^ (n - 2) * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        f p.1 p.2 := by
  have hin : ∀ ε : Fin n → Bool, ∑ i ∈ half ε, ∑ k ∈ (half ε)ᶜ.filter (fun k => i < k), f i k =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (if ε p.1 = true ∧ ε p.2 = false then f p.1 p.2 else 0) := by
    intro ε
    rw [Finset.sum_filter, Fintype.sum_prod_type, half, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    split_ifs with hi
    · rw [← Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : ε k = false := by simpa using hk
        simp [hi, hk']
      · have hk' : ε k = true := by simpa using hk
        simp [hk']
    · refine (Finset.sum_eq_zero fun k _ => ?_).symm
      simp [hi]
  simp_rw [hin]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
  have e : ∀ ε : Fin n → Bool, (if ε p.1 = true ∧ ε p.2 = false then f p.1 p.2 else 0) =
      f p.1 p.2 * (if ε p.1 = true ∧ ε p.2 = false then (1 : ℝ) else 0) := by
    intro ε; split_ifs <;> simp
  simp_rw [e]
  rw [← Finset.mul_sum, count_pairs _ _ hne, mul_comm]

end decouple

section core

variable {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
  [∀ i, IsProbabilityMeasure (μ i)] (b : Fin n → Fin n → E → E → ℝ)

theorem core_nice (Mr : ℝ) (hMr : 0 ≤ Mr)
    (hm : ∀ i k, i < k → Measurable (Function.uncurry (b i k)))
    (hbd : ∀ i k, i < k → ∀ z z', |b i k z z'| ≤ Mr)
    (hc1 : ∀ i k, i < k → ∀ z, ∫ z', b i k z z' ∂μ k = 0)
    (hc2 : ∀ i k, i < k → ∀ z', ∫ z, b i k z z' ∂μ i = 0)
    (B L : ℝ≥0∞)
    (hB : ∀ i k, i < k → ∫⁻ q, ‖b i k q.1 q.2‖ₑ ^ 2 ∂(μ i).prod (μ k) ≤ B ^ 2)
    (hL1 : ∀ i k, i < k → ∀ z, ∫⁻ z', ‖b i k z z'‖ₑ ^ 2 ∂μ k ≤ L ^ 2)
    (hL2 : ∀ i k, i < k → ∀ z', ∫⁻ z, ‖b i k z z'‖ₑ ^ 2 ∂μ i ≤ L ^ 2)
    (m : ℕ) (hm1 : 1 ≤ m) :
    eLpNorm (fun z : Fin n → E => ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2), b p.1 p.2 (z p.1) (z p.2)) ((2 * m : ℕ) : ℝ≥0∞) (Measure.pi μ) ≤
      ENNReal.ofReal (16 * Real.exp 1 * (2 * m)) *
        ((n : ℝ≥0∞) ^ 2 * B ^ 2 + 2 * (2 * m : ℕ) * n * L ^ 2 +
          ((2 * m : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal Mr ^ 2) ^ (1 / 2 : ℝ) := by
  set j : ℕ := 2 * m with hj
  have hj0 : j ≠ 0 := by omega
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hS
  set Δ := (n : ℝ≥0∞) ^ 2 * B ^ 2 + 2 * j * n * L ^ 2 + (j : ℝ≥0∞) ^ 2 * ENNReal.ofReal Mr ^ 2
    with hΔ
  set P := Measure.pi μ with hP
  rcases lt_or_ge n 2 with hn | hn
  · have hSe : S = ∅ := by
      ext p
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      have h1 := p.1.isLt; have h2 := p.2.isLt
      rw [Fin.le_def]; omega
    simp [hSe]
  have hM : ∀ i k, i < k → ∀ z z', ‖b i k z z'‖ₑ ≤ ENNReal.ofReal Mr := fun i k hik z z' => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hbd i k hik z z')
  have hmom := moment_ind (μ := μ) (b := b) B L (ENNReal.ofReal Mr) j hm hM hB hL1 hL2 m ∅
    (fun _ => 1) measurable_const (fun _ _ _ => rfl) (by simp [hj])
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at hmom
  -- bound for each decoupled piece
  set G : (Fin n → Bool) → (Fin n → E) → ℝ := fun ε z =>
    ∑ i ∈ half ε, ∑ k ∈ (half ε)ᶜ.filter (fun k => i < k), b i k (z i) (z k) with hG
  have hGm : ∀ ε, Measurable (G ε) := fun ε =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k hk =>
      measurable_term b i k (hm i k (Finset.mem_filter.1 hk).2)
  set R : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp 1 * j) * Δ ^ (1 / 2 : ℝ) with hR
  have hRj : R ^ j = 2 ^ j * 2 ^ j * ENNReal.ofReal ((Real.exp 1 * (2 * m)) ^ (2 * m)) * Δ ^ m := by
    rw [hR, mul_pow, ← ENNReal.rpow_natCast (Δ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
    have e1 : (1 / 2 : ℝ) * (j : ℝ) = (m : ℝ) := by rw [hj]; push_cast; ring
    rw [e1, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity)]
    have e2 : (2 : ℝ≥0∞) ^ j * 2 ^ j = ENNReal.ofReal ((2 ^ j * 2 ^ j : ℝ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [e2, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [hj]; push_cast; ring_nf
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]; ring_nf
  have hGb : ∀ ε, eLpNorm (G ε) j P ≤ R := by
    intro ε
    rw [← ENNReal.pow_le_pow_left_iff hj0, eLpNorm_nat_pow P _ (hGm ε).aestronglyMeasurable j
      (by omega), hRj]
    refine (decoupled_bound μ b Mr hMr hm hbd hc1 hc2 (half ε) m hm1).trans ?_
    gcongr
  -- decoupling identity
  have hfun : (fun z : Fin n → E => ∑ p ∈ S, b p.1 p.2 (z p.1) (z p.2)) =
      ((2 : ℝ) ^ (n - 2))⁻¹ • ∑ ε : Fin n → Bool, G ε := by
    funext z
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hG]
    rw [decouple_identity (fun i k => b i k (z i) (z k)), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [hfun, eLpNorm_const_smul]
  calc ‖((2 : ℝ) ^ (n - 2))⁻¹‖ₑ * eLpNorm (∑ ε : Fin n → Bool, G ε) j P
      ≤ ‖((2 : ℝ) ^ (n - 2))⁻¹‖ₑ * ∑ ε : Fin n → Bool, eLpNorm (G ε) j P := by
        gcongr; exact eLpNorm_sum_le (by exact_mod_cast (by omega : 1 ≤ j))
    _ ≤ ‖((2 : ℝ) ^ (n - 2))⁻¹‖ₑ * ∑ ε : Fin n → Bool, R := by
        gcongr with ε; exact hGb ε
    _ = ENNReal.ofReal 4 * R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [Real.enorm_eq_ofReal_abs, abs_of_pos (by positivity),
          show ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) by
            rw [← ENNReal.ofReal_natCast]; push_cast; rfl,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : n = (n - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        field_simp
        norm_num
    _ = ENNReal.ofReal (16 * Real.exp 1 * (2 * m)) * Δ ^ (1 / 2 : ℝ) := by
        rw [hR, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        rw [hj]; push_cast; ring

end core

section regularize

lemma lintegral_sq_eq_eLpNorm {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f ν) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := by
  have := eLpNorm_nat_pow ν f hf 2 (by norm_num)
  simpa using this.symm

theorem regularize {E : Type*} [MeasurableSpace E] (ν1 ν2 : Measure E) [IsProbabilityMeasure ν1]
    [IsProbabilityMeasure ν2] (f : E → E → ℝ) (hc : IsCentered ν1 ν2 f) (Bk Lk : ℝ≥0∞)
    (Mr : ℝ) (hMr : 0 ≤ Mr)
    (hB : eLpNorm (Function.uncurry f) 2 (ν1.prod ν2) ≤ Bk)
    (hM : eLpNorm (Function.uncurry f) ∞ (ν1.prod ν2) ≤ ENNReal.ofReal Mr)
    (hL1 : essSup (fun z => eLpNorm (f z) 2 ν2) ν1 ≤ Lk)
    (hL2 : essSup (fun z' => eLpNorm (fun z => f z z') 2 ν1) ν2 ≤ Lk) :
    ∃ g : E → E → ℝ, Measurable (Function.uncurry g) ∧ (∀ z z', |g z z'| ≤ Mr) ∧
      (∀ z, ∫ z', g z z' ∂ν2 = 0) ∧ (∀ z', ∫ z, g z z' ∂ν1 = 0) ∧
      ∫⁻ q, ‖g q.1 q.2‖ₑ ^ 2 ∂ν1.prod ν2 ≤ Bk ^ 2 ∧
      (∀ z, ∫⁻ z', ‖g z z'‖ₑ ^ 2 ∂ν2 ≤ Lk ^ 2) ∧ (∀ z', ∫⁻ z, ‖g z z'‖ₑ ^ 2 ∂ν1 ≤ Lk ^ 2) ∧
      Function.uncurry g =ᵐ[ν1.prod ν2] Function.uncurry f := by
  classical
  obtain ⟨hint, hc1, hc2⟩ := hc
  have hae : AEStronglyMeasurable (Function.uncurry f) (ν1.prod ν2) := hint.aestronglyMeasurable
  set f1 := hae.mk _ with hf1
  have hf1m : StronglyMeasurable f1 := hae.stronglyMeasurable_mk
  have hf1e : Function.uncurry f =ᵐ[ν1.prod ν2] f1 := hae.ae_eq_mk
  set f2 : E × E → ℝ := fun q => max (-Mr) (min Mr (f1 q)) with hf2
  have hf2m : Measurable f2 :=
    measurable_const.max (measurable_const.min hf1m.measurable)
  have hf2b : ∀ q, |f2 q| ≤ Mr := fun q =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hbound : ∀ᵐ q ∂ν1.prod ν2, |Function.uncurry f q| ≤ Mr := by
    filter_upwards [ae_le_eLpNormEssSup (μ := ν1.prod ν2) (f := Function.uncurry f)] with q hq
    rw [← eLpNorm_exponent_top hae] at hq
    have := hq.trans hM
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hMr] at this
  have hf2e : f2 =ᵐ[ν1.prod ν2] Function.uncurry f := by
    filter_upwards [hf1e, hbound] with q h1 h2
    simp only [hf2, ← h1]
    rw [abs_le] at h2
    rw [min_eq_right h2.2, max_eq_right h2.1]
  have hsl1 : ∀ᵐ z ∂ν1, (fun z' => f2 (z, z')) =ᵐ[ν2] f z := Measure.ae_ae_of_ae_prod hf2e
  have hsl2 : ∀ᵐ z' ∂ν2, (fun z => f2 (z, z')) =ᵐ[ν1] fun z => f z z' := by
    have h := (Measure.measurePreserving_swap (μ := ν2) (ν := ν1)).quasiMeasurePreserving.ae hf2e
    exact Measure.ae_ae_of_ae_prod h
  have hsq : Measurable fun q => ‖f2 q‖ₑ ^ 2 := hf2m.enorm.pow_const 2
  set G1 : E → ℝ≥0∞ := fun z => ∫⁻ z', ‖f2 (z, z')‖ₑ ^ 2 ∂ν2 with hG1
  set G2 : E → ℝ≥0∞ := fun z' => ∫⁻ z, ‖f2 (z, z')‖ₑ ^ 2 ∂ν1 with hG2
  set I1 : E → ℝ := fun z => ∫ z', f2 (z, z') ∂ν2 with hI1
  set I2 : E → ℝ := fun z' => ∫ z, f2 (z, z') ∂ν1 with hI2
  have hG1m : Measurable G1 := hsq.lintegral_prod_right'
  have hG2m : Measurable G2 := (hsq.comp measurable_swap).lintegral_prod_right'
  have hI1m : Measurable I1 := (hf2m.stronglyMeasurable.integral_prod_right').measurable
  have hI2m : Measurable I2 :=
    ((hf2m.stronglyMeasurable.comp_measurable measurable_swap).integral_prod_right').measurable
  have hs1m : ∀ z, Measurable fun z' => f2 (z, z') := fun z =>
    hf2m.comp (measurable_const.prodMk measurable_id)
  have hs2m : ∀ z', Measurable fun z => f2 (z, z') := fun z' =>
    hf2m.comp (measurable_id.prodMk measurable_const)
  set N1 : Set E := {z | ¬(G1 z ≤ Lk ^ 2 ∧ I1 z = 0)} with hN1
  set N2 : Set E := {z' | ¬(G2 z' ≤ Lk ^ 2 ∧ I2 z' = 0)} with hN2
  have hN1m : MeasurableSet N1 :=
    ((measurableSet_le hG1m measurable_const).inter (measurableSet_eq_fun hI1m measurable_const)).compl
  have hN2m : MeasurableSet N2 :=
    ((measurableSet_le hG2m measurable_const).inter (measurableSet_eq_fun hI2m measurable_const)).compl
  have hN1z : ν1 N1 = 0 := by
    rw [hN1, ← ae_iff]
    filter_upwards [hsl1, ENNReal.ae_le_essSup (fun z => eLpNorm (f z) 2 ν2), hc1] with z h1 h2 h3
    refine ⟨?_, ?_⟩
    · simp only [hG1]
      rw [lintegral_sq_eq_eLpNorm ν2 _ (hs1m z).aestronglyMeasurable, eLpNorm_congr_ae h1]
      gcongr
      exact h2.trans hL1
    · simp only [hI1]; rw [integral_congr_ae h1]; exact h3
  have hN2z : ν2 N2 = 0 := by
    rw [hN2, ← ae_iff]
    filter_upwards [hsl2, ENNReal.ae_le_essSup (fun z' => eLpNorm (fun z => f z z') 2 ν1), hc2] with
      z' h1 h2 h3
    refine ⟨?_, ?_⟩
    · simp only [hG2]
      rw [lintegral_sq_eq_eLpNorm ν1 _ (hs2m z').aestronglyMeasurable, eLpNorm_congr_ae h1]
      gcongr
      exact h2.trans hL2
    · simp only [hI2]; rw [integral_congr_ae h1]; exact h3
  have hN1c : ∀ᵐ z ∂ν1, z ∉ N1 := measure_eq_zero_iff_ae_notMem.1 hN1z
  have hN2c : ∀ᵐ z' ∂ν2, z' ∉ N2 := measure_eq_zero_iff_ae_notMem.1 hN2z
  have hgood1 : ∀ z, z ∉ N1 → G1 z ≤ Lk ^ 2 ∧ I1 z = 0 := fun z hz => not_not.1 hz
  have hgood2 : ∀ z', z' ∉ N2 → G2 z' ≤ Lk ^ 2 ∧ I2 z' = 0 := fun z' hz => not_not.1 hz
  refine ⟨fun z z' => if z ∈ N1 ∨ z' ∈ N2 then 0 else f2 (z, z'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (p := fun q : E × E => q.1 ∈ N1 ∨ q.2 ∈ N2)
      ((hN1m.preimage measurable_fst).union (hN2m.preimage measurable_snd)) measurable_const hf2m
  · intro z z'
    beta_reduce
    split_ifs
    · simpa using hMr
    · exact hf2b _
  · intro z
    beta_reduce
    by_cases hz : z ∈ N1
    · simp [hz]
    · have he : (fun z' => if z ∈ N1 ∨ z' ∈ N2 then (0 : ℝ) else f2 (z, z')) =ᵐ[ν2]
          fun z' => f2 (z, z') := by
        filter_upwards [hN2c] with z' hz'
        simp [hz, hz']
      rw [integral_congr_ae he]
      exact (hgood1 z hz).2
  · intro z'
    beta_reduce
    by_cases hz' : z' ∈ N2
    · simp [hz']
    · have he : (fun z => if z ∈ N1 ∨ z' ∈ N2 then (0 : ℝ) else f2 (z, z')) =ᵐ[ν1]
          fun z => f2 (z, z') := by
        filter_upwards [hN1c] with z hz
        simp [hz, hz']
      rw [integral_congr_ae he]
      exact (hgood2 z' hz').2
  · beta_reduce
    calc ∫⁻ q, ‖(if q.1 ∈ N1 ∨ q.2 ∈ N2 then (0 : ℝ) else f2 (q.1, q.2))‖ₑ ^ 2 ∂ν1.prod ν2
        ≤ ∫⁻ q, ‖f2 q‖ₑ ^ 2 ∂ν1.prod ν2 := by
          refine lintegral_mono fun q => ?_
          split_ifs <;> simp
      _ = eLpNorm (Function.uncurry f) 2 (ν1.prod ν2) ^ 2 := by
          rw [lintegral_sq_eq_eLpNorm _ _ hf2m.aestronglyMeasurable, eLpNorm_congr_ae hf2e]
      _ ≤ Bk ^ 2 := by gcongr
  · intro z
    beta_reduce
    by_cases hz : z ∈ N1
    · simp [hz]
    · calc ∫⁻ z', ‖(if z ∈ N1 ∨ z' ∈ N2 then (0 : ℝ) else f2 (z, z'))‖ₑ ^ 2 ∂ν2
          ≤ G1 z := by
            refine lintegral_mono fun z' => ?_
            split_ifs <;> simp
        _ ≤ Lk ^ 2 := (hgood1 z hz).1
  · intro z'
    beta_reduce
    by_cases hz' : z' ∈ N2
    · simp [hz']
    · calc ∫⁻ z, ‖(if z ∈ N1 ∨ z' ∈ N2 then (0 : ℝ) else f2 (z, z'))‖ₑ ^ 2 ∂ν1
          ≤ G2 z' := by
            refine lintegral_mono fun z => ?_
            split_ifs <;> simp
        _ ≤ Lk ^ 2 := (hgood2 z' hz').1
  · have hnull : ∀ᵐ q ∂ν1.prod ν2, ¬(q.1 ∈ N1 ∨ q.2 ∈ N2) := by
      have h1 : ∀ᵐ q ∂ν1.prod ν2, q.1 ∉ N1 :=
        (measurePreserving_fst (μ := ν1) (ν := ν2)).quasiMeasurePreserving.ae hN1c
      have h2 : ∀ᵐ q ∂ν1.prod ν2, q.2 ∉ N2 :=
        (measurePreserving_snd (μ := ν1) (ν := ν2)).quasiMeasurePreserving.ae hN2c
      filter_upwards [h1, h2] with q hq1 hq2
      tauto
    filter_upwards [hnull, hf2e] with q hq hq'
    simp only [Function.uncurry, hq, if_false]
    exact hq'

end regularize

section final

/-- H1 (eq:nonident with C = 48). -/
theorem nonident {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
    (b : Fin n → Fin n → E → E → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z ℙ) (hmap : ∀ i, ℙ.map (Z i) = μ i)
    (hc : ∀ i k, i < k → IsCentered (μ i) (μ k) (b i k))
    (j : ℕ) (hj : Even j) (hj2 : 2 ≤ j) :
    eLpNorm (ustatNonident b Z) j ℙ ≤
      ENNReal.ofReal (48 * j) *
        (kernelB μ b ^ 2 + 2 * j * kernelL μ b ^ 2 / n + (j : ℝ≥0∞) ^ 2 * kernelM μ b ^ 2 / n ^ 2)
          ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨m, rfl⟩ := hj
  have hmm : m + m = 2 * m := by ring
  rw [hmm] at hj2 ⊢
  have hm1 : 1 ≤ m := by omega
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    rw [← hmap i]; infer_instance
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hS
  -- trivial case: no pairs
  rcases lt_or_ge n 2 with hn | hn
  · have hSe : S = ∅ := by
      ext p
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      have h1 := p.1.isLt; have h2 := p.2.isLt
      rw [Fin.le_def]; omega
    have h0 : ustatNonident b Z = fun _ => 0 := by
      funext ω; simp only [ustatNonident]; rw [← hS, hSe]; simp
    rw [h0]; simp
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have h48 : ENNReal.ofReal (48 * ((2 * m : ℕ) : ℝ)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; push_cast; positivity
  -- infinite sup norm: the right-hand side is infinite
  by_cases hMtop : kernelM μ b = ⊤
  · have : ((2 * m : ℕ) : ℝ≥0∞) ^ 2 * kernelM μ b ^ 2 / (n : ℝ≥0∞) ^ 2 = ⊤ := by
      rw [hMtop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by positivity),
        ENNReal.top_div_of_ne_top (ENNReal.pow_ne_top hntop)]
    rw [this, add_top, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top h48]
    exact le_top
  set Mr : ℝ := (kernelM μ b).toReal with hMrdef
  have hMr : 0 ≤ Mr := ENNReal.toReal_nonneg
  have hMofReal : ENNReal.ofReal Mr = kernelM μ b := ENNReal.ofReal_toReal hMtop
  -- regularized kernels
  have hreg : ∀ i k, i < k → ∃ g : E → E → ℝ, Measurable (Function.uncurry g) ∧
      (∀ z z', |g z z'| ≤ Mr) ∧ (∀ z, ∫ z', g z z' ∂μ k = 0) ∧ (∀ z', ∫ z, g z z' ∂μ i = 0) ∧
      ∫⁻ q, ‖g q.1 q.2‖ₑ ^ 2 ∂(μ i).prod (μ k) ≤ kernelB μ b ^ 2 ∧
      (∀ z, ∫⁻ z', ‖g z z'‖ₑ ^ 2 ∂μ k ≤ kernelL μ b ^ 2) ∧
      (∀ z', ∫⁻ z, ‖g z z'‖ₑ ^ 2 ∂μ i ≤ kernelL μ b ^ 2) ∧
      Function.uncurry g =ᵐ[(μ i).prod (μ k)] Function.uncurry (b i k) := by
    intro i k hik
    refine regularize (μ i) (μ k) (b i k) (hc i k hik) _ _ Mr hMr ?_ ?_ ?_ ?_
    · exact le_iSup_of_le i (le_iSup_of_le k (le_iSup_of_le hik le_rfl))
    · rw [hMofReal]; exact le_iSup_of_le i (le_iSup_of_le k (le_iSup_of_le hik le_rfl))
    · exact le_iSup_of_le i (le_iSup_of_le k (le_iSup_of_le hik (le_max_left _ _)))
    · exact le_iSup_of_le i (le_iSup_of_le k (le_iSup_of_le hik (le_max_right _ _)))
  choose g hgm hgb hgc1 hgc2 hgB hgL1 hgL2 hgae using hreg
  set b' : Fin n → Fin n → E → E → ℝ := fun i k => if h : i < k then g i k h else 0 with hb'
  have hb'eq : ∀ i k (h : i < k), b' i k = g i k h := fun i k h => by simp [hb', h]
  -- replace `b` by `b'` almost surely
  have hae : ustatNonident b Z =ᵐ[ℙ] ustatNonident b' Z := by
    have hall : ∀ᵐ ω ∂ℙ, ∀ p : Fin n × Fin n, p.1 < p.2 →
        b p.1 p.2 (Z p.1 ω) (Z p.2 ω) = b' p.1 p.2 (Z p.1 ω) (Z p.2 ω) := by
      rw [ae_all_iff]
      intro p
      by_cases hp : p.1 < p.2
      · have hmp := map_pair ℙ Z μ hZ hind hmap hp.ne
        have h1 : Function.uncurry (b' p.1 p.2) =ᵐ[ℙ.map (fun ω => (Z p.1 ω, Z p.2 ω))]
            Function.uncurry (b p.1 p.2) := by
          rw [hmp, hb'eq _ _ hp]; exact hgae _ _ hp
        have h2 := ae_eq_comp ((hZ p.1).prodMk (hZ p.2)).aemeasurable h1
        filter_upwards [h2] with ω hω _
        exact hω.symm
      · exact Filter.Eventually.of_forall fun ω h => absurd h hp
    filter_upwards [hall] with ω hω
    simp only [ustatNonident]
    congr 1
    refine Finset.sum_congr rfl fun p hp => hω p (Finset.mem_filter.1 hp).2
  rw [eLpNorm_congr_ae hae]
  -- transfer to the product space
  set V : Ω → Fin n → E := fun ω i => Z i ω with hV
  have hVm : Measurable V := measurable_pi_iff.mpr hZ
  have hmapV : ℙ.map V = Measure.pi μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hZ i).aemeasurable).1 hind]
    congr 1; funext i; exact hmap i
  set F : (Fin n → E) → ℝ := fun z => ∑ p ∈ S, b' p.1 p.2 (z p.1) (z p.2) with hF
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun p hp => ?_
    have hlt := (Finset.mem_filter.1 hp).2
    rw [hb'eq _ _ hlt]
    have h2 : Measurable fun z : Fin n → E => (z p.1, z p.2) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (hgm _ _ hlt).comp h2
  have hU : ustatNonident b' Z = (fun z => ((n : ℝ)⁻¹ • F) z) ∘ V := by
    funext ω; simp [ustatNonident, hF, hV, hS]
  rw [hU, ← eLpNorm_map_measure (by rw [hmapV]; exact (hFm.const_smul _).aestronglyMeasurable)
    hVm.aemeasurable, hmapV]
  change eLpNorm ((n : ℝ)⁻¹ • F) _ _ ≤ _
  rw [eLpNorm_const_smul]
  have hcore := core_nice μ b' Mr hMr
    (fun i k h => by rw [hb'eq i k h]; exact hgm i k h)
    (fun i k h => by rw [hb'eq i k h]; exact hgb i k h)
    (fun i k h => by rw [hb'eq i k h]; exact hgc1 i k h)
    (fun i k h => by rw [hb'eq i k h]; exact hgc2 i k h)
    (kernelB μ b) (kernelL μ b)
    (fun i k h => by rw [hb'eq i k h]; exact hgB i k h)
    (fun i k h => by rw [hb'eq i k h]; exact hgL1 i k h)
    (fun i k h => by rw [hb'eq i k h]; exact hgL2 i k h) m hm1
  have hninv : ‖(n : ℝ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs, abs_inv, Nat.abs_cast,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast (by omega : 0 < n)), ENNReal.ofReal_natCast]
  set u : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ with hu
  have hnu : (n : ℝ≥0∞) * u = 1 := ENNReal.mul_inv_cancel hn0 hntop
  set J : ℝ≥0∞ := ((2 * m : ℕ) : ℝ≥0∞) with hJ
  set Δ := (n : ℝ≥0∞) ^ 2 * kernelB μ b ^ 2 + 2 * J * n * kernelL μ b ^ 2 +
    J ^ 2 * ENNReal.ofReal Mr ^ 2 with hΔ
  have htarget : kernelB μ b ^ 2 + 2 * J * kernelL μ b ^ 2 / n + J ^ 2 * kernelM μ b ^ 2 / n ^ 2
      = Δ * (u * u) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hu, sq (n : ℝ≥0∞),
      ENNReal.mul_inv (Or.inl hn0) (Or.inl hntop), ← hu, hΔ, hMofReal]
    calc kernelB μ b ^ 2 + 2 * J * kernelL μ b ^ 2 * u + J ^ 2 * kernelM μ b ^ 2 * (u * u)
        = (n * u) * (n * u) * kernelB μ b ^ 2 + (n * u) * (2 * J * kernelL μ b ^ 2 * u) +
            J ^ 2 * kernelM μ b ^ 2 * (u * u) := by rw [hnu]; ring
      _ = _ := by ring
  have hroot : (Δ * (u * u)) ^ (1 / 2 : ℝ) = u * Δ ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num; ring
  rw [hninv, htarget, hroot]
  calc u * eLpNorm F ((2 * m : ℕ) : ℝ≥0∞) (Measure.pi μ)
      ≤ u * (ENNReal.ofReal (16 * Real.exp 1 * (2 * m)) * Δ ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal (16 * Real.exp 1 * (2 * m)) * (u * Δ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ ENNReal.ofReal (48 * ((2 * m : ℕ) : ℝ)) * (u * Δ ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        push_cast
        have := Real.exp_one_lt_three
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

end final

/-- H2 (tail and restricted exponential moment from moment growth). -/
theorem tail_expmoment {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (X : Ω → ℝ) (hX : AEStronglyMeasurable X ℙ) (K M : ℝ) (hK : 0 < K)
    (hmom : ∀ j : ℕ, Even j → 2 ≤ j → (j : ℝ) ≤ M / (2 * K) → eLpNorm X j ℙ ≤ ENNReal.ofReal (K * j)) :
    (∀ u : ℝ, 1 ≤ u → u ≤ M →
      ℙ {ω | u < |X ω|} ≤ ENNReal.ofReal (48 * Real.exp (-(Real.log 2 / 2) * u / K))) ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((Real.log 2 / 4) / K * |X ω|)) *
        {ω | |X ω| ≤ M}.indicator 1 ω ∂ℙ ≤
      ENNReal.ofReal (Real.exp ((Real.log 2 / 4) / K) +
        48 * Real.exp ((Real.log 2 / 4) / K) / (1 - Real.exp (-((Real.log 2 / 4) / K)))) :=
  ⟨tail_bound ℙ X K M hK hmom, expmoment ℙ X hX K M hK (tail_bound ℙ X K M hK hmom)⟩

end KineticRiesz.Impl.LemMom

namespace KineticRiesz.Impl

open KineticRiesz.Impl.LemMom in
theorem lem_mom :
    ∃ C : ℝ, 0 < C ∧
    (∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
      [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
      (b : Fin n → Fin n → E → E → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z ℙ → (∀ i, ℙ.map (Z i) = μ i) →
      (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
      ∀ j : ℕ, Even j → 2 ≤ j →
        eLpNorm (ustatNonident b Z) j ℙ ≤
          ENNReal.ofReal (C * j) *
            (kernelB μ b ^ 2 + 2 * j * kernelL μ b ^ 2 / n + (j : ℝ≥0∞) ^ 2 * kernelM μ b ^ 2 / n ^ 2)
              ^ (1 / 2 : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ C_L c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, ∃ K₀ : ℝ,
      ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
        [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
        (b : Fin n → Fin n → E → E → ℝ),
        n₀ ≤ n →
        (∀ i, Measurable (Z i)) → iIndepFun Z ℙ → (∀ i, ℙ.map (Z i) = μ i) →
        (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
        kernelB μ b ≤ ENNReal.ofReal B₀ →
        kernelL μ b ≤ ENNReal.ofReal (C_L * (1 + Real.log n) ^ C_L) →
        kernelM μ b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 - c₀)) →
        (∀ u : ℝ, 1 ≤ u → u ≤ Real.log n ^ 2 →
          ℙ {ω | u < |ustatNonident b Z ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u / B₀))) ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c / (2 * B₀) * |ustatNonident b Z ω|)) *
            {ω | |ustatNonident b Z ω| ≤ Real.log n ^ 2}.indicator 1 ω ∂ℙ ≤ ENNReal.ofReal K₀ := by
  refine ⟨48, by norm_num, fun ℙ _ n Z μ b hZ hind hmap hc j hj hj2 =>
    nonident ℙ n Z μ b hZ hind hmap hc j hj hj2, Real.log 2 / (2 * 68), by positivity, ?_⟩
  intro B₀ hB₀ C_L c₀ hc₀
  obtain ⟨n₀, hn₀⟩ := small_terms B₀ hB₀ C_L c₀ hc₀
  set K : ℝ := 68 * B₀ with hKdef
  have hK : 0 < K := by positivity
  refine ⟨n₀, Real.exp ((Real.log 2 / 4) / K) +
      48 * Real.exp ((Real.log 2 / 4) / K) / (1 - Real.exp (-((Real.log 2 / 4) / K))), ?_⟩
  intro Ω E _ _ ℙ _ n Z μ b hn hZ hind hmap hc hB hL hM
  have hmom : ∀ j : ℕ, Even j → 2 ≤ j → (j : ℝ) ≤ Real.log n ^ 2 / (2 * K) →
      eLpNorm (ustatNonident b Z) j ℙ ≤ ENNReal.ofReal (K * j) := by
    intro j hj hj2 hjJ
    obtain ⟨h1, h2⟩ := hn₀ n hn j hjJ
    refine (nonident ℙ n Z μ b hZ hind hmap hc j hj hj2).trans ?_
    refine glue B₀ hB₀ _ _ _ ?_ ?_ ?_ j
    · exact pow_le_pow_left' hB 2
    · refine le_trans ?_ h1
      gcongr
    · refine le_trans ?_ h2
      gcongr
  have hmeas : AEStronglyMeasurable (ustatNonident b Z) ℙ :=
    KineticRiesz.Impl.LemMom.hmeas ℙ n Z μ b hZ hind hmap hc
  obtain ⟨ht, he⟩ := tail_expmoment ℙ (ustatNonident b Z) hmeas K (Real.log n ^ 2) hK hmom
  refine ⟨fun u hu1 hu2 => ?_, ?_⟩
  · refine (ht u hu1 hu2).trans (le_of_eq ?_)
    congr 2
    rw [hKdef]
    field_simp
  · refine le_trans (le_of_eq ?_) he
    congr 1
    funext ω
    congr 3
    rw [hKdef]
    field_simp
    ring

end KineticRiesz.Impl
