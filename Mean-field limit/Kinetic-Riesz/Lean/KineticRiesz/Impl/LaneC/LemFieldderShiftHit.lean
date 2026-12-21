module

public import KineticRiesz.Impl.LaneC.LemFieldderHit
public import KineticRiesz.Impl.LaneC.LemFieldderFiber

/-!
# Shifted first hit, velocity shift (sec:geometry, eq:vel case, l.2039-2045)

"first change `v` to `v - ζU`, a global diffeomorphism with Jacobian comparable to one ... This
preserves the weight up to a constant ... This reduces eq:vel to the unshifted case."
This is the B-independent core. The shift `S` is any measurable map that is `1/2`-Lipschitz in
`v` at each fixed `x`, with `|S| ≤ Cu`. The conditional consumer supplies these facts from eq:UD.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- First-hit bound for the velocity-shifted flow `X_{u,t}(x, v - S(x,v))`. -/
theorem hit_first_velShift (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) (Cu : ℝ) (hCu : 0 ≤ Cu) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ (y : Pos d) (r : ℝ),
      ∀ S : Phase d → Pos d, Measurable S →
      (∀ x a b, ‖S (x, a) - S (x, b)‖ ≤ 1 / 2 * ‖a - b‖) → (∀ z, ‖S z‖ ≤ Cu) →
      ∫⁻ z, (closedBall y (2 * r)).indicator 1 ((flowAt Z u t (z.1, z.2 - S z)).1) *
          ENNReal.ofReal (shearWeight w t z) ≤
        C * volume (closedBall (0 : Pos d) (2 * r)) := by
  obtain ⟨hinv, ⟨Lf, hLf⟩, ⟨P, hP0, hP⟩⟩ := flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cm, M, hCm, hM, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨m, hmm, hmi, hmb, hmI, hmw⟩ := hEnv (P + Cu) (by positivity)
  obtain ⟨A, hA⟩ := KineticRiesz.Impl.LaneC.PairFlow.lintegral_comp_le_of_antilipschitz d
  obtain ⟨A₁, hA₁⟩ := lintegral_fiber_vel_le d
  refine ⟨((A₁ * 2 : ℝ≥0) : ℝ≥0∞) ^ d * (((A * Lf : ℝ≥0) : ℝ≥0∞) ^ (d + d) *
      ENNReal.ofReal (Cm * (1 + (P + Cu)) ^ d)),
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.ofReal_lt_top),
    fun u hu t ht y r S hSm hSl hSb => ?_⟩
  have hΦc : Continuous (flowAt Z u t) :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hanti : AntilipschitzWith Lf (flowAt Z u t) := by
    refine AntilipschitzWith.of_le_mul_dist fun x x' => ?_
    have h := (hLf t u).dist_le_mul (flowAt Z u t x) (flowAt Z u t x')
    rwa [hinv u hu t ht, hinv u hu t ht] at h
  set G : Phase d → ℝ≥0∞ := fun p =>
    (closedBall y (2 * r)).indicator 1 p.1 * ENNReal.ofReal (m p.2) with hG
  have hGm : Measurable G :=
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (hmm.comp measurable_snd))
  have hG'm : Measurable fun p => G (flowAt Z u t p) := hGm.comp hΦc.measurable
  have hle : ∀ z : Phase d, (closedBall y (2 * r)).indicator 1
      ((flowAt Z u t (z.1, z.2 - S z)).1) * ENNReal.ofReal (shearWeight w t z) ≤
      (fun p => G (flowAt Z u t p)) (z.1, (fun x v => v - S (x, v)) z.1 z.2) := by
    intro z
    have hd1 : ‖z.2 - (flowAt Z u t (z.1, z.2 - S z)).2‖ ≤ P + Cu := by
      have h1 := hP u hu t ht (z.1, z.2 - S z)
      have e : z.2 - (flowAt Z u t (z.1, z.2 - S z)).2 =
          S z - ((flowAt Z u t (z.1, z.2 - S z)).2 - (z.1, z.2 - S z).2) := by
        simp only; abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_comm P Cu ▸ add_le_add (hSb z) h1)
    have hw' : shearWeight w t (z.1, z.2) ≤ m (flowAt Z u t (z.1, z.2 - S z)).2 :=
      hmw t z.1 _ z.2 hd1
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw')
  have hφ : ∀ x, AntilipschitzWith 2 ((fun x v => v - S (x, v)) x) := fun x =>
    antilipschitz_sub_of_half (S := fun v => S (x, v)) (fun a b => hSl x a b)
  have hφm : Measurable fun z : Phase d => (fun x v => v - S (x, v)) z.1 z.2 :=
    measurable_snd.sub (hSm.comp (measurable_fst.prodMk measurable_snd))
  refine (lintegral_mono hle).trans ((hA₁ hφ hφm hG'm).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (hA hanti hΦc.measurable hGm).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have hprod : ∫⁻ p, G p = volume (closedBall y (2 * r)) * ∫⁻ v, ENNReal.ofReal (m v) := by
    rw [Measure.volume_eq_prod, show (fun p => G p) = fun p : Pos d × Pos d =>
      (closedBall y (2 * r)).indicator 1 p.1 * ENNReal.ofReal (m p.2) from rfl,
      lintegral_prod_mul (f := (closedBall y (2 * r)).indicator 1)
        (g := fun v => ENNReal.ofReal (m v))
        ((measurable_const.indicator measurableSet_closedBall).aemeasurable)
        ((ENNReal.measurable_ofReal.comp hmm).aemeasurable),
      lintegral_indicator_one measurableSet_closedBall]
  have hmI' : ∫⁻ v, ENNReal.ofReal (m v) ≤ ENNReal.ofReal (Cm * (1 + (P + Cu)) ^ d) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmi (Eventually.of_forall fun v => (hmb v).1)]
    exact ENNReal.ofReal_le_ofReal hmI
  rw [hprod, Measure.addHaar_closedBall_center, mul_comm]
  exact mul_le_mul' hmI' le_rfl

end KineticRiesz.Impl.LaneC.LemFieldderAux
