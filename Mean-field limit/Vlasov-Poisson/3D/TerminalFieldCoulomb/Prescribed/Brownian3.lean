import Mathlib
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Prescribed.Tests
import HRS.Stochastic.Brownian

/-!
# Three-dimensional Brownian motion for the prescribed process (advisory A5)

* `IsBrownian3 P B`: `B` is a standard three-dimensional Brownian motion on `(Ω, P)`. This mirrors
  conjuncts 2–4 of the frozen `IsStandardLaunch` for a single particle: measurable coordinates,
  every coordinate a (Mathlib) `IsBrownianReal`, coordinates jointly independent.
* `IsStandardLaunch.isBrownian3`: every particle noise `W i` of a standard launch is such a motion.
* `IsBrownian3.ae_continuous`: almost every path is continuous.
* `IsBrownian3.lintegral_noise_cube_le`: the Gaussian moment used at the corresponding source passage,
  `E[(A + κ |√(2ν)(W_t - W_s)|)³] ≤ 4A³ + 4 + 1728 κ⁴ T²` for `0 ≤ ν ≤ 1`, `|t - s| ≤ T`
  (uniform in `ν`, in `s, t` and in the Brownian motion).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal

/-- A standard three-dimensional Brownian motion (conjuncts 2–4 of `IsStandardLaunch` for one
particle): measurable, each coordinate an `IsBrownianReal`, the coordinates independent. -/
def IsBrownian3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → Space) : Prop :=
  (∀ t, Measurable (B t)) ∧
  (∀ k : Fin 3, IsBrownianReal (fun t ω => B t ω k) P) ∧
  iIndepFun (fun (k : Fin 3) ω => fun t : ℝ≥0 => B t ω k) P

/-- Each particle noise of a standard launch is a three-dimensional Brownian motion. -/
theorem IsStandardLaunch.isBrownian3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}
    (h : IsStandardLaunch P N f₀ X₀ V₀ W) (i : Fin N) : IsBrownian3 P (W i) :=
  ⟨h.2.1 i, h.2.2.1 i, h.2.2.2.1.precomp (g := fun k : Fin 3 => (i, k))
    (fun _ _ e => (Prod.mk.inj e).2)⟩

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space}

/-- Almost every Brownian path is continuous. -/
theorem IsBrownian3.ae_continuous (hB : IsBrownian3 P B) :
    ∀ᵐ ω ∂P, Continuous fun r => B r ω := by
  have h : ∀ᵐ ω ∂P, ∀ k : Fin 3, Continuous fun r => B r ω k :=
    ae_all_iff.2 fun k => (hB.2.1 k).cont
  filter_upwards [h] with ω hω
  have e : (fun r => B r ω) = fun r => WithLp.toLp 2 (fun k => B r ω k) := rfl
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)

theorem sum_sq_sq_le (x : Fin 3 → ℝ) : (∑ k, x k ^ 2) ^ 2 ≤ 3 * ∑ k, x k ^ 4 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 1 ^ 2 - x 2 ^ 2),
    sq_nonneg (x 0 ^ 2 - x 2 ^ 2)]

theorem norm_sq_space (x : Space) : ‖x‖ ^ 2 = ∑ k, x k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- `(a + b)³ ≤ 4a³ + 4 + 4b⁴` for `a, b ≥ 0`. -/
theorem add_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 + 4 * b ^ 4 := by
  have h1 : (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 * b ^ 3 := by
    nlinarith [sq_nonneg (a - b), mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]
  have h2 : b ^ 3 ≤ 1 + b ^ 4 := by
    rcases le_total b 1 with h | h
    · have : b ^ 3 ≤ 1 := pow_le_one₀ hb h
      nlinarith [pow_nonneg hb 4]
    · have : b ^ 3 ≤ b ^ 4 := pow_le_pow_right₀ h (by norm_num)
      linarith
  linarith

/-- The fourth moment of a Brownian coordinate increment. -/
theorem lintegral_incr_four (hB : IsBrownian3 P B) [IsProbabilityMeasure P] (k : Fin 3)
    (s t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((B t ω k - B s ω k) ^ 4) ∂P =
      ENNReal.ofReal (3 * (nndist (t : ℝ) (s : ℝ) : ℝ) ^ 2) := by
  have hlaw := (hB.2.1 k).toIsPreBrownianReal.hasLaw_sub t s
  have h1 := hlaw.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (x ^ 4)) (by fun_prop)
  simp only [Pi.sub_apply] at h1
  rw [h1, ← HRS.integral_pow_four_gaussianReal_zero]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · have := (memLp_id_gaussianReal (μ := 0) (v := nndist (t : ℝ) (s : ℝ)) 4).integrable_norm_pow
      (by norm_num)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [id, Real.norm_eq_abs]
    exact (by decide : Even 4).pow_abs x
  · exact Eventually.of_forall fun x => by positivity

theorem nndist_toNNReal_le (s t : ℝ) :
    (nndist ((t.toNNReal : ℝ≥0) : ℝ) ((s.toNNReal : ℝ≥0) : ℝ) : ℝ) ≤ |t - s| := by
  rw [coe_nndist, Real.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal']
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 s with hs | hs
  · rw [max_eq_left ht, max_eq_left hs]
  · rw [max_eq_left ht, max_eq_right hs, sub_zero, abs_of_nonneg ht, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right ht, max_eq_left hs, zero_sub, abs_neg, abs_of_nonneg hs,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right ht, max_eq_right hs]; simp

theorem norm_noisePath_sub (ν : ℝ) (ω : Ω) (s t : ℝ) :
    ‖noisePath B ν ω t - noisePath B ν ω s‖ =
      Real.sqrt (2 * ν) * ‖B t.toNNReal ω - B s.toNNReal ω‖ := by
  simp only [noisePath, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Gaussian moment** (the corresponding source passage, "with bounded expectation"): for `0 ≤ ν ≤ 1` and `|t - s| ≤ T`,
`E[(A + κ ‖√(2ν)(B_t - B_s)‖)³] ≤ 4A³ + 4 + 1728 κ⁴ T²`, uniformly in `ν`, `s`, `t` and `B`. -/
theorem IsBrownian3.lintegral_noise_cube_le (hB : IsBrownian3 P B) [IsProbabilityMeasure P]
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) {T s t : ℝ} (hst : |t - s| ≤ T) {A κ : ℝ} (hA : 0 ≤ A)
    (hκ : 0 ≤ κ) :
    ∫⁻ ω, ENNReal.ofReal ((A + κ * ‖noisePath B ν ω t - noisePath B ν ω s‖) ^ 3) ∂P ≤
      ENNReal.ofReal (4 * A ^ 3 + 4 + 1728 * κ ^ 4 * T ^ 2) := by
  set X : Ω → Space := fun ω => B t.toNNReal ω - B s.toNNReal ω with hX
  have hsq : Real.sqrt (2 * ν) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [hν.2]
  have hpt : ∀ ω, (A + κ * ‖noisePath B ν ω t - noisePath B ν ω s‖) ^ 3 ≤
      (4 * A ^ 3 + 4) + 192 * κ ^ 4 * ∑ k, (X ω k) ^ 4 := by
    intro ω
    have hn : ‖noisePath B ν ω t - noisePath B ν ω s‖ ≤ 2 * ‖X ω‖ := by
      rw [norm_noisePath_sub]
      exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    have h1 : (A + κ * ‖noisePath B ν ω t - noisePath B ν ω s‖) ^ 3 ≤
        (A + κ * (2 * ‖X ω‖)) ^ 3 := by
      gcongr
    have h2 := add_cube_le hA (by positivity : 0 ≤ κ * (2 * ‖X ω‖))
    have h3 : (κ * (2 * ‖X ω‖)) ^ 4 = 16 * κ ^ 4 * (‖X ω‖ ^ 2) ^ 2 := by ring
    have h4 := sum_sq_sq_le (fun k => X ω k)
    rw [← norm_sq_space] at h4
    have h5 : 0 ≤ κ ^ 4 := by positivity
    nlinarith
  have hT : 0 ≤ T := (abs_nonneg _).trans hst
  have hm : ∀ k : Fin 3, Measurable fun ω => ENNReal.ofReal (X ω k ^ 4) := fun k => by
    have : Measurable fun ω => X ω k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp ((hB.1 _).sub (hB.1 _))
    exact ENNReal.measurable_ofReal.comp (this.pow_const 4)
  calc ∫⁻ ω, ENNReal.ofReal ((A + κ * ‖noisePath B ν ω t - noisePath B ν ω s‖) ^ 3) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (4 * A ^ 3 + 4) +
          ENNReal.ofReal (192 * κ ^ 4) * ∑ k, ENNReal.ofReal (X ω k ^ 4)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (4 * A ^ 3 + 4) +
          ENNReal.ofReal (192 * κ ^ 4) * ∑ k, ∫⁻ ω, ENNReal.ofReal (X ω k ^ 4) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ ?_,
          lintegral_finsetSum _ ?_, lintegral_const, measure_univ, mul_one]
        · exact fun k _ => hm k
        · exact Finset.measurable_sum _ fun k _ => hm k
    _ ≤ ENNReal.ofReal (4 * A ^ 3 + 4) +
          ENNReal.ofReal (192 * κ ^ 4) * ∑ _k : Fin 3, ENNReal.ofReal (3 * T ^ 2) := by
        gcongr with k
        have e : ∫⁻ ω, ENNReal.ofReal (X ω k ^ 4) ∂P =
            ∫⁻ ω, ENNReal.ofReal ((B t.toNNReal ω k - B s.toNNReal ω k) ^ 4) ∂P := by
          congr 1
        rw [e, lintegral_incr_four hB k]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := nndist_toNNReal_le s t
        have h0 : (0 : ℝ) ≤ (nndist ((t.toNNReal : ℝ≥0) : ℝ) ((s.toNNReal : ℝ≥0) : ℝ) : ℝ) :=
          NNReal.coe_nonneg _
        nlinarith [abs_nonneg (t - s)]
    _ = ENNReal.ofReal (4 * A ^ 3 + 4 + 1728 * κ ^ 4 * T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; push_cast; ring

end

end TerminalFieldCoulomb.Prescribed
