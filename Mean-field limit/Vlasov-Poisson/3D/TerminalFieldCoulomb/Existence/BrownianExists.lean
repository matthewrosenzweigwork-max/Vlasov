import Mathlib
import HRS.Stochastic.Brownian
import TerminalFieldCoulomb.Existence.BrownianSchauder

/-!
# Existence of a real Brownian motion (Lévy–Ciesielski construction)

On `Coeffs = (ℕ × Option (ℕ × ℕ)) → ℝ` with the product `gaussCoeffs` of standard Gaussians, the
process `brown` (unit time blocks `[m, m+1]`, each a Schauder series) is a Mathlib
`IsBrownianReal` process with every `brown t` measurable (`isBrownianReal_brown`,
`measurable_brown`).  Mathlib only provides the finite-dimensional laws (the Kolmogorov extension
is "not in Mathlib yet"), so the construction is explicit:

* finite Gaussian combinations of coordinates have law `gaussianReal 0 (∑ c²)`;
* a.s. limits of centred Gaussians with converging variances are Gaussian (characteristic
  functions);
* Borel–Cantelli with fourth moments gives `|ξ_{m,k,j}| ≤ (5/4)^k` eventually, which makes the
  level series converge uniformly, so paths are continuous a.s.;
* the truncated covariance tends to `min s t` (`tendsto_covSum`).
-/

namespace TerminalFieldCoulomb.BrownianConstruction

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

/-- Index of the Gaussian coefficients: `(m, none)` is the linear term of the unit block
`[m, m+1]`; `(m, some (k, j))` the Schauder tent of level `k` and position `j` there. -/
abbrev Idx := ℕ × Option (ℕ × ℕ)

/-- Coefficient sequences. -/
abbrev Coeffs := Idx → ℝ

/-- The law of i.i.d. standard Gaussian coefficients. -/
noncomputable abbrev gaussCoeffs : Measure Coeffs :=
  Measure.infinitePi fun _ : Idx => gaussianReal 0 1

/-! ### Gaussian combinations of finitely many coordinates -/

theorem hasLaw_coord (a : Idx) : HasLaw (fun x : Coeffs => x a) (gaussianReal 0 1) gaussCoeffs :=
  (measurePreserving_eval_infinitePi (fun _ : Idx => gaussianReal 0 1) a).hasLaw

theorem iIndepFun_coord : iIndepFun (fun (a : Idx) (x : Coeffs) => x a) gaussCoeffs :=
  iIndepFun_infinitePi (X := fun _ (y : ℝ) => y) (fun _ => measurable_id)

theorem hasLaw_finsum (F : Finset Idx) (c : Idx → ℝ) :
    HasLaw (fun x : Coeffs => ∑ a ∈ F, c a * x a)
      (gaussianReal 0 (∑ a ∈ F, c a ^ 2).toNNReal) gaussCoeffs := by
  set X : F → Coeffs → ℝ := fun a x => c a * x a
  have hXm : ∀ a, Measurable (X a) := fun a => (measurable_pi_apply _).const_mul _
  have hind : iIndepFun X gaussCoeffs :=
    (iIndepFun_coord.precomp Subtype.val_injective).comp (fun (a : F) (y : ℝ) => c a * y)
      (fun a => measurable_id.const_mul _)
  have hG : HasGaussianLaw (fun x => ∑ a, X a x) gaussCoeffs :=
    hind.hasGaussianLaw_fun_sum (fun a => ((hasLaw_coord a).hasGaussianLaw).fun_smul (c a))
  have hsum : (fun x : Coeffs => ∑ a ∈ F, c a * x a) = fun x => ∑ a, X a x := by
    funext x; exact (sum_coe_sort F (fun a => c a * x a)).symm
  have hmem : ∀ a : Idx, MemLp (fun x : Coeffs => x a) 2 gaussCoeffs :=
    fun a => ((hasLaw_coord a).hasGaussianLaw).memLp_two
  have hvar1 : ∀ a : Idx, Var[fun x : Coeffs => x a; gaussCoeffs] = 1 := by
    intro a
    rw [(hasLaw_coord a).variance_eq, variance_id_gaussianReal]; rfl
  have hint1 : ∀ a : Idx, ∫ x, x a ∂gaussCoeffs = 0 := by
    intro a; rw [(hasLaw_coord a).integral_eq, integral_id_gaussianReal]
  rw [hsum]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  congr 1
  · rw [integral_finsetSum _ fun a _ => (((hmem a).integrable one_le_two).const_mul (c a) :
      Integrable (X a) gaussCoeffs)]
    simp [integral_const_mul, hint1]
  · have hv : Var[fun x => ∑ a, X a x; gaussCoeffs] = ∑ a, Var[X a; gaussCoeffs] := by
      have := IndepFun.variance_sum (μ := gaussCoeffs) (X := X) (s := univ)
        (fun a _ => (hmem a).const_mul _) (fun a _ b _ hab => hind.indepFun hab)
      convert this using 2
      ext x; simp [Finset.sum_apply]
    rw [hv]
    congr 1
    rw [← sum_coe_sort F (fun a => c a ^ 2)]
    refine sum_congr rfl fun a _ => ?_
    simp only [X]
    rw [variance_const_mul, hvar1, mul_one]

/-! ### Limits of centred Gaussians -/

theorem hasLaw_gaussian_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v : ℕ → ℝ} {w : ℝ}
    (hY : ∀ K, HasLaw (Y K) (gaussianReal 0 (v K).toNNReal) P) (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun K => Y K ω) atTop (𝓝 (Z ω)))
    (hv : Tendsto v atTop (𝓝 w)) :
    HasLaw Z (gaussianReal 0 w.toNNReal) P := by
  refine ⟨hZ, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  have h1 : ∀ K, charFun (P.map (Y K)) u = Complex.exp (-(((v K).toNNReal : ℝ) * u ^ 2 / 2)) := by
    intro K; rw [(hY K).map_eq, charFun_gaussianReal]; congr 1; push_cast; ring
  have h2 : Tendsto (fun K => charFun (P.map (Y K)) u) atTop (𝓝 (charFun (P.map Z) u)) := by
    simp_rw [charFun_apply_real]
    rw [integral_map hZ (by fun_prop)]
    simp_rw [fun K => integral_map (hY K).aemeasurable (f := fun x : ℝ =>
      Complex.exp (u * x * Complex.I)) (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K => ?_)
      (integrable_const _) (fun K => ae_of_all _ fun ω => ?_) ?_
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (u * x * Complex.I))
        |>.comp_aestronglyMeasurable (hY K).aemeasurable.aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hlim] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (u * x * Complex.I)).tendsto _).comp hω
  have h3 : Tendsto (fun K => Complex.exp (-(((v K).toNNReal : ℝ) * u ^ 2 / 2))) atTop
      (𝓝 (Complex.exp (-((w.toNNReal : ℝ) * u ^ 2 / 2)))) := by
    have hc : Tendsto (fun K => ((v K).toNNReal : ℝ)) atTop (𝓝 (w.toNNReal : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp ((continuous_real_toNNReal.tendsto _).comp hv)
    exact ((by fun_prop : Continuous fun r : ℝ => Complex.exp (-(r * u ^ 2 / 2))).tendsto _).comp hc
  rw [charFun_gaussianReal]
  have := tendsto_nhds_unique (h2.congr h1) h3
  rw [this]; congr 1; push_cast; ring

/-! ### Borel–Cantelli for the coefficients -/

theorem measure_lt_abs_coord_le (a : Idx) {c : ℝ} (hc : 0 < c) :
    gaussCoeffs {x | c < |x a|} ≤ ENNReal.ofReal (3 / c ^ 4) := by
  have hpre : gaussCoeffs {x : Coeffs | c < |x a|} = gaussianReal 0 1 {y : ℝ | c < |y|} :=
    (measurePreserving_eval_infinitePi (fun _ : Idx => gaussianReal 0 1) a).measure_preimage
      (measurableSet_lt measurable_const measurable_abs).nullMeasurableSet
  rw [hpre]
  have hsub : {y : ℝ | c < |y|} ⊆ {y : ℝ | c ^ 4 ≤ y ^ 4} := by
    intro y hy
    have h1 : c ^ 4 ≤ |y| ^ 4 := pow_le_pow_left₀ hc.le (le_of_lt hy) 4
    simpa [pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 4)] using h1
  have hint : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs ⟨2, rfl⟩ y
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (ae_of_all _ fun y => by positivity) hint (c ^ 4)
  rw [HRS.integral_pow_four_gaussianReal_zero] at hM
  have hc4 : 0 < c ^ 4 := by positivity
  have hreal : (gaussianReal 0 1).real {y : ℝ | c ^ 4 ≤ y ^ 4} ≤ 3 / c ^ 4 := by
    rw [le_div_iff₀ hc4]; simpa [mul_comm] using hM
  calc gaussianReal 0 1 {y : ℝ | c < |y|} ≤ gaussianReal 0 1 {y : ℝ | c ^ 4 ≤ y ^ 4} :=
        measure_mono hsub
    _ = ENNReal.ofReal ((gaussianReal 0 1).real {y : ℝ | c ^ 4 ≤ y ^ 4}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (3 / c ^ 4) := ENNReal.ofReal_le_ofReal hreal

theorem ae_coeff_bound : ∀ᵐ x ∂gaussCoeffs, ∀ m : ℕ, ∀ᶠ k in atTop,
    ∀ j < 2 ^ k, |x (m, some (k, j))| ≤ (5 / 4 : ℝ) ^ k := by
  rw [ae_all_iff]
  intro m
  set s : ℕ → Set Coeffs := fun k => ⋃ j ∈ range (2 ^ k), {x | (5 / 4 : ℝ) ^ k < |x (m, some (k, j))|}
  have hs : ∀ k, gaussCoeffs (s k) ≤ ENNReal.ofReal (3 * (512 / 625 : ℝ) ^ k) := by
    intro k
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (sum_le_sum fun j _ => measure_lt_abs_coord_le _ (by positivity)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have e : ((2 ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1
    rw [← pow_mul, mul_comm k 4, pow_mul]
    field_simp
    norm_num
    rw [← mul_pow]; norm_num
  have hsum : (∑' k, gaussCoeffs (s k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with k hk j hj
  by_contra h
  exact hk (Set.mem_iUnion₂.2 ⟨j, mem_range.2 hj, not_le.1 h⟩)

/-! ### The construction -/

/-- The level weight `2^{-(k+2)/2}`. -/
noncomputable def lvl (k : ℕ) : ℝ := (Real.sqrt 2)⁻¹ ^ (k + 2)

theorem lvl_nonneg (k : ℕ) : 0 ≤ lvl k := by unfold lvl; positivity

theorem lvl_mul_self (k : ℕ) : lvl k * lvl k = (1 / 2) ^ (k + 2) := by
  unfold lvl; rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

/-- Level-`k` Schauder sum of the unit block `m`, at `u ∈ [0,1]`. -/
noncomputable def levelSum (x : Coeffs) (m k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range (2 ^ k), tent (2 ^ k * u - j) * x (m, some (k, j))

/-- The path on the unit block `m`, as a function of the local time `r` (clamped to `[0,1]`). -/
noncomputable def blockPath (x : Coeffs) (m : ℕ) (r : ℝ) : ℝ :=
  x (m, none) * clamp01 r + ∑' k, lvl k * levelSum x m k (clamp01 r)

/-- The constructed Brownian motion: the sum of the unit blocks. -/
noncomputable def brown (t : ℝ≥0) (x : Coeffs) : ℝ :=
  ∑ m ∈ range (⌊(t : ℝ)⌋₊ + 1), blockPath x m (t - m)

theorem levelSum_zero (x : Coeffs) (m k : ℕ) : levelSum x m k 0 = 0 := by
  unfold levelSum
  refine sum_eq_zero fun j _ => ?_
  rw [tent_eq_zero_of_nonpos (by simp), zero_mul]

theorem blockPath_of_nonpos {r : ℝ} (hr : r ≤ 0) (x : Coeffs) (m : ℕ) : blockPath x m r = 0 := by
  unfold blockPath; simp [clamp01_of_nonpos hr, levelSum_zero]

theorem brown_eq_sum (t : ℝ≥0) (x : Coeffs) {M : ℕ} (hM : ⌊(t : ℝ)⌋₊ + 1 ≤ M) :
    brown t x = ∑ m ∈ range M, blockPath x m (t - m) := by
  unfold brown
  refine sum_subset (range_subset_range.2 hM) fun m _ hm' => blockPath_of_nonpos ?_ _ _
  have : ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast not_lt.1 fun h => hm' (mem_range.2 h)
  push_cast at this
  linarith [Nat.lt_floor_add_one (t : ℝ)]

theorem measurable_levelSum (m k : ℕ) (u : ℝ) : Measurable fun x : Coeffs => levelSum x m k u := by
  unfold levelSum
  exact Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply _).const_mul _

theorem measurable_blockPath (m : ℕ) (r : ℝ) : Measurable fun x : Coeffs => blockPath x m r := by
  unfold blockPath
  exact ((measurable_pi_apply _).mul_const _).add
    (Measurable.tsum fun k => (measurable_levelSum m k _).const_mul _)

theorem measurable_brown (t : ℝ≥0) : Measurable (brown t) := by
  unfold brown
  exact Finset.measurable_fun_sum _ fun m _ => measurable_blockPath m _

/-- Coefficient sequences satisfying the Borel–Cantelli bound in every block. -/
def Good (x : Coeffs) : Prop :=
  ∀ m : ℕ, ∀ᶠ k in atTop, ∀ j < 2 ^ k, |x (m, some (k, j))| ≤ (5 / 4 : ℝ) ^ k

theorem ae_good : ∀ᵐ x ∂gaussCoeffs, Good x := ae_coeff_bound

theorem exists_summable_bound {x : Coeffs} (hx : Good x) (m : ℕ) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ k u, 0 ≤ u → |lvl k * levelSum x m k u| ≤ B k := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hx m)
  set E : ℕ → ℝ := fun k => if k < k₀ then ∑ j ∈ range (2 ^ k), |x (m, some (k, j))| else 0
    with hEdef
  refine ⟨fun k => lvl k * ((5 / 4) ^ k + E k), ?_, ?_⟩
  · simp_rw [mul_add]
    refine Summable.add ?_ ?_
    · have hq : (Real.sqrt 2)⁻¹ * (5 / 4) < 1 := by
        rw [inv_mul_lt_iff₀ (Real.sqrt_pos.2 two_pos), mul_one]
        exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      have : (fun k => lvl k * (5 / 4 : ℝ) ^ k) =
          fun k => (Real.sqrt 2)⁻¹ ^ 2 * ((Real.sqrt 2)⁻¹ * (5 / 4)) ^ k := by
        funext k; unfold lvl; rw [mul_pow, pow_add]; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by positivity) hq).mul_left _
    · refine summable_of_ne_finset_zero (s := range k₀) fun k hk => ?_
      have : E k = 0 := by simp [E, not_lt.1 fun h => hk (mem_range.2 h)]
      rw [this, mul_zero]
  · intro k u hu
    rw [abs_mul, abs_of_nonneg (lvl_nonneg k)]
    refine mul_le_mul_of_nonneg_left ?_ (lvl_nonneg k)
    have h54 : (0 : ℝ) ≤ (5 / 4) ^ k := by positivity
    unfold levelSum
    by_cases hk : k < k₀
    · have h1 := abs_sum_tent_mul_le_sum (2 ^ k * u) (2 ^ k) (fun j => x (m, some (k, j)))
      have hE : E k = ∑ j ∈ range (2 ^ k), |x (m, some (k, j))| := by simp [E, hk]
      linarith
    · have hE : E k = 0 := by simp [E, hk]
      have h1 := abs_sum_tent_mul_le (by positivity : (0 : ℝ) ≤ 2 ^ k * u) (2 ^ k)
        (fun j => x (m, some (k, j))) h54 (hk₀ k (not_lt.1 hk))
      linarith

theorem continuous_blockPath {x : Coeffs} (hx : Good x) (m : ℕ) : Continuous (blockPath x m) := by
  obtain ⟨B, hB, hbd⟩ := exists_summable_bound hx m
  unfold blockPath
  refine (continuous_const.mul continuous_clamp01).add ?_
  refine continuous_tsum (fun k => ?_) hB (fun k r => ?_)
  · unfold levelSum
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_tent.comp ((continuous_const.mul continuous_clamp01).sub continuous_const)).mul
        continuous_const)
  · rw [Real.norm_eq_abs]; exact hbd k _ (clamp01_nonneg r)

theorem continuous_brown {x : Coeffs} (hx : Good x) : Continuous fun t : ℝ≥0 => brown t x := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hg : Continuous fun t : ℝ≥0 => ∑ m ∈ range (⌊(t₀ : ℝ)⌋₊ + 2), blockPath x m ((t : ℝ) - m) :=
    continuous_finsetSum _ fun m _ =>
      (continuous_blockPath hx m).comp (NNReal.continuous_coe.sub continuous_const)
  refine hg.continuousAt.congr ?_
  have hU : {t : ℝ≥0 | (t : ℝ) < ⌊(t₀ : ℝ)⌋₊ + 1} ∈ 𝓝 t₀ :=
    (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds
      (show (t₀ : ℝ) < ⌊(t₀ : ℝ)⌋₊ + 1 from Nat.lt_floor_add_one _)
  filter_upwards [hU] with t ht
  symm
  apply brown_eq_sum
  have : ⌊(t : ℝ)⌋₊ < ⌊(t₀ : ℝ)⌋₊ + 1 := (Nat.floor_lt t.2).2 (by push_cast; exact ht)
  omega

/-! ### Finite partial sums -/

/-- The deterministic coefficient of `x a` in the partial sums at time `t`. -/
noncomputable def coef : Idx → ℝ → ℝ
  | (m, none), t => clamp01 (t - m)
  | (m, some (k, j)), t => if j < 2 ^ k then lvl k * tent (2 ^ k * clamp01 (t - m) - j) else 0

/-- The finitely many coefficients used at stage `K`. -/
def idxSet (K : ℕ) : Finset Idx := range K ×ˢ (range K ×ˢ range (2 ^ K)).insertNone

/-- Stage-`K` partial sum. -/
noncomputable def partialSum (K : ℕ) (t : ℝ) (x : Coeffs) : ℝ :=
  ∑ a ∈ idxSet K, x a * coef a t

theorem sum_idxSet (K : ℕ) (g : Idx → ℝ) :
    ∑ a ∈ idxSet K, g a = ∑ m ∈ range K,
      (g (m, none) + ∑ k ∈ range K, ∑ j ∈ range (2 ^ K), g (m, some (k, j))) := by
  unfold idxSet
  rw [sum_product]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_insertNone, sum_product]

theorem sum_range_pow_ite {k K : ℕ} (hk : k < K) (f : ℕ → ℝ) :
    ∑ j ∈ range (2 ^ K), (if j < 2 ^ k then f j else 0) = ∑ j ∈ range (2 ^ k), f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.trans_le (Nat.pow_le_pow_right two_pos hk.le), h⟩⟩

theorem partialSum_eq (K : ℕ) (t : ℝ) (x : Coeffs) :
    partialSum K t x = ∑ m ∈ range K, (x (m, none) * clamp01 (t - m) +
      ∑ k ∈ range K, lvl k * levelSum x m k (clamp01 (t - m))) := by
  unfold partialSum
  rw [sum_idxSet]
  refine sum_congr rfl fun m _ => ?_
  simp only [coef]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp_rw [mul_ite, mul_zero]
  rw [sum_range_pow_ite (mem_range.1 hk)]
  unfold levelSum
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem sum_coef_mul (K : ℕ) (s t : ℝ) :
    ∑ a ∈ idxSet K, coef a s * coef a t = covSum K s t := by
  rw [sum_idxSet]
  unfold covSum covK
  refine sum_congr rfl fun m _ => ?_
  simp only [coef]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have : ∀ j : ℕ, ((if j < 2 ^ k then lvl k * tent (2 ^ k * clamp01 (s - m) - j) else 0) *
      if j < 2 ^ k then lvl k * tent (2 ^ k * clamp01 (t - m) - j) else 0) =
      if j < 2 ^ k then (lvl k * lvl k) *
        (tent (2 ^ k * clamp01 (s - m) - j) * tent (2 ^ k * clamp01 (t - m) - j)) else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [this]
  rw [sum_range_pow_ite (mem_range.1 hk), ← mul_sum, lvl_mul_self]

theorem tendsto_partialSum {x : Coeffs} (hx : Good x) (t : ℝ≥0) :
    Tendsto (fun K => partialSum K t x) atTop (𝓝 (brown t x)) := by
  have hev : ∀ᶠ K in atTop, ∑ m ∈ range (⌊(t : ℝ)⌋₊ + 1), (x (m, none) * clamp01 (t - m) +
      ∑ k ∈ range K, lvl k * levelSum x m k (clamp01 (t - m))) = partialSum K t x := by
    filter_upwards [eventually_ge_atTop (⌊(t : ℝ)⌋₊ + 1)] with K hK
    rw [partialSum_eq]
    refine sum_subset (range_subset_range.2 hK) fun m _ hm' => ?_
    have h1 : ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ m := by
      exact_mod_cast not_lt.1 fun h => hm' (mem_range.2 h)
    push_cast at h1
    have : clamp01 ((t : ℝ) - m) = 0 :=
      clamp01_of_nonpos (by linarith [Nat.lt_floor_add_one (t : ℝ)])
    simp [this, levelSum_zero]
  unfold brown
  refine Tendsto.congr' hev (tendsto_finsetSum _ fun m _ => ?_)
  unfold blockPath
  refine tendsto_const_nhds.add ?_
  obtain ⟨B, hB, hbd⟩ := exists_summable_bound hx m
  exact (Summable.of_norm_bounded hB fun k => by
    rw [Real.norm_eq_abs]; exact hbd k _ (clamp01_nonneg _)).hasSum.tendsto_sum_nat

/-! ### Finite-dimensional laws -/

theorem hasLaw_brown_comb {ι : Type*} [Fintype ι] (ts : ι → ℝ≥0) (c : ι → ℝ) :
    HasLaw (fun x => ∑ i, c i * brown (ts i) x)
      (gaussianReal 0 (∑ i, ∑ i', c i * c i' * min (ts i : ℝ) (ts i')).toNNReal) gaussCoeffs := by
  set Y : ℕ → Coeffs → ℝ := fun K x => ∑ i, c i * partialSum K (ts i) x
  have hY : ∀ K, Y K = fun x => ∑ a ∈ idxSet K, (∑ i, c i * coef a (ts i)) * x a := by
    intro K; funext x
    simp only [Y, partialSum, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have hvar : ∀ K, ∑ a ∈ idxSet K, (∑ i, c i * coef a (ts i)) ^ 2 =
      ∑ i, ∑ i', c i * c i' * covSum K (ts i) (ts i') := by
    intro K
    calc ∑ a ∈ idxSet K, (∑ i, c i * coef a (ts i)) ^ 2
        = ∑ a ∈ idxSet K, ∑ i, ∑ i', c i * c i' * (coef a (ts i) * coef a (ts i')) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sq, sum_mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
      _ = ∑ i, ∑ i', ∑ a ∈ idxSet K, c i * c i' * (coef a (ts i) * coef a (ts i')) := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [sum_comm]
      _ = ∑ i, ∑ i', c i * c i' * covSum K (ts i) (ts i') := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
          rw [← mul_sum, sum_coef_mul]
  have hlaw : ∀ K, HasLaw (Y K)
      (gaussianReal 0 (∑ i, ∑ i', c i * c i' * covSum K (ts i) (ts i')).toNNReal) gaussCoeffs := by
    intro K; rw [hY K, ← hvar K]; exact hasLaw_finsum _ _
  refine hasLaw_gaussian_of_tendsto hlaw ?_ ?_ ?_
  · exact (Finset.measurable_fun_sum _ fun i _ => (measurable_brown _).const_mul _).aemeasurable
  · filter_upwards [ae_good] with x hx
    exact tendsto_finsetSum _ fun i _ => (tendsto_partialSum hx (ts i)).const_mul (c i)
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ =>
      (tendsto_covSum (ts i).2 (ts i').2).const_mul _

theorem hasLaw_brown (t : ℝ≥0) : HasLaw (brown t) (gaussianReal 0 t) gaussCoeffs := by
  have h := hasLaw_brown_comb (ι := Unit) (fun _ => t) (fun _ => 1)
  have e1 : (fun x => ∑ _i : Unit, (1 : ℝ) * brown t x) = brown t := by funext x; simp
  have e2 : (∑ _i : Unit, ∑ _i' : Unit, (1 : ℝ) * 1 * min (t : ℝ) t).toNNReal = t := by simp
  rwa [e1, e2] at h

theorem covariance_brown (s t : ℝ≥0) : cov[brown s, brown t; gaussCoeffs] = min (s : ℝ) t := by
  have h2 := hasLaw_brown_comb (ι := Bool) (fun b => if b then s else t) (fun _ => 1)
  have hms := (hasLaw_brown s).hasGaussianLaw.memLp_two
  have hmt := (hasLaw_brown t).hasGaussianLaw.memLp_two
  have hv := variance_add hms hmt
  have hsum : (brown s + brown t) =
      fun x => ∑ b : Bool, (1 : ℝ) * brown (if b then s else t) x := by
    funext x; simp
  rw [hsum, h2.variance_eq, variance_id_gaussianReal, (hasLaw_brown s).variance_eq,
    (hasLaw_brown t).variance_eq, variance_id_gaussianReal, variance_id_gaussianReal] at hv
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, one_mul, min_self]
    at hv
  rw [Real.coe_toNNReal _ (by positivity)] at hv
  rw [min_comm (t : ℝ) s] at hv
  linarith

theorem isGaussianProcess_brown : IsGaussianProcess brown gaussCoeffs where
  hasGaussianLaw I := by
    have hV : Measurable fun x => I.restrict (brown · x) :=
      Measurable.of_eval fun i => measurable_brown i
    refine ⟨hV.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    rw [Measure.map_map L.continuous.measurable hV]
    have hL : (L ∘ fun x => I.restrict (brown · x)) =
        fun x => ∑ i : I, L (fun j => if i = j then 1 else 0) * brown i x := by
      funext x
      simp only [Function.comp]
      rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
      exact sum_congr rfl fun i _ => by simp [mul_comm]
    rw [hL]
    exact ⟨_, _, (hasLaw_brown_comb (fun i : I => (i : ℝ≥0))
      (fun i => L (fun j => if i = j then 1 else 0))).map_eq⟩

/-- **Existence of a real Brownian motion** (Mathlib's `IsBrownianReal`). -/
theorem isBrownianReal_brown : IsBrownianReal brown gaussCoeffs where
  toIsPreBrownianReal := isGaussianProcess_brown.isPreBrownianReal_of_covariance
    (fun t => by rw [(hasLaw_brown t).integral_eq, integral_id_gaussianReal])
    (fun s t hst => by rw [covariance_brown, min_eq_left (by exact_mod_cast hst)])
  cont := by
    filter_upwards [ae_good] with x hx using continuous_brown hx

end TerminalFieldCoulomb.BrownianConstruction
