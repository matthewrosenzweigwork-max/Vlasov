module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# th:failure (iv), node Fiv5g: quantitative injectivity and the change-of-variables density bound

Source: sec:logpair l.6695-6712.  If the inverse derivative and the second derivative of the output
map `F` are bounded by `N^a` and `N^b`, then on a cube of side `N^{-J}` (`J > a + b + 1`) meeting
the restricted set at `z₀`,
`|F(z) - F(z̃)| ≥ |DF(z₀)(z - z̃)| - C N^{b-J}|z - z̃| ≥ ½ N^{-a}|z - z̃|`, so `F` is injective
there and the inverse Jacobian is at most `(2N^a)^{2dk}` on each of `O_k(N^{2dkJ})` cubes; the
output subdensity is then polynomially bounded.

Proved here, generic and UNCONDITIONAL (Mathlib only; the derivative bounds themselves come from
Fiv5b-5f through the accepted C² interface):
* `sub_norm_le_norm_image_sub`: mean-value lower bound `(c - ε)|y - x| ≤ |F y - F x|` on a convex
  set where `‖F' - L‖ ≤ ε` and `c|v| ≤ |L v|`;
* `norm_apply_ge_of_near`: the same lower bound for each `F' x`;
* `injOn_of_fderiv_near`: injectivity when `ε < c`;
* `pow_finrank_le_abs_det`: `c|v| ≤ |L v|` gives `c^n ≤ |det L|` (`n = dim E`);
* `map_restrict_withDensity_le_of_cover`: change of variables on a finite cover by injectivity
  pieces: `((μ.withDensity ρ).restrict S).map F ≤ (#I · M · c^{-n}) • μ` when `ρ ≤ M` on `S`;
* `gridCube`, `convex_gridCube`, `measurableSet_gridCube`, `norm_sub_le_of_mem_gridCube`,
  `subset_biUnion_gridCube`, `card_cubeIdx`: the cubes of side `s` covering the sup-norm ball of
  radius `R` in `Fin n → ℝ`, `(2⌈R/s⌉ + 1)^n` of them.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Module
open scoped ENNReal NNReal Pointwise

section Inject

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mean-value lower bound on a convex set where the derivative is `ε`-close to `L`. -/
theorem sub_norm_le_norm_image_sub {U : Set E} (hU : Convex ℝ U) {F : E → E}
    {F' : E → E →L[ℝ] E} (hF : ∀ x ∈ U, HasFDerivWithinAt F (F' x) U x) {L : E →L[ℝ] E}
    {c ε : ℝ} (hL : ∀ v, c * ‖v‖ ≤ ‖L v‖) (hnear : ∀ x ∈ U, ‖F' x - L‖ ≤ ε)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (c - ε) * ‖y - x‖ ≤ ‖F y - F x‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hF hnear hU hx hy
  have h2 := hL (y - x)
  have h3 : ‖L (y - x)‖ ≤ ‖F y - F x - L (y - x)‖ + ‖F y - F x‖ := by
    have := norm_sub_le (F y - F x) (F y - F x - L (y - x))
    rw [sub_sub_cancel] at this
    linarith [norm_sub_rev (F y - F x) (F y - F x - L (y - x))]
  nlinarith

/-- Each `F' x` with `‖F' x - L‖ ≤ ε` and `c|v| ≤ |L v|` satisfies `(c - ε)|v| ≤ |F' x v|`. -/
theorem norm_apply_ge_of_near {L L' : E →L[ℝ] E} {c ε : ℝ} (hL : ∀ v, c * ‖v‖ ≤ ‖L v‖)
    (hnear : ‖L' - L‖ ≤ ε) (v : E) : (c - ε) * ‖v‖ ≤ ‖L' v‖ := by
  have h1 : ‖(L' - L) v‖ ≤ ε * ‖v‖ :=
    ((L' - L).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg v))
  have h2 : ‖L v‖ ≤ ‖L' v‖ + ‖(L' - L) v‖ := by
    have := norm_sub_le (L' v) ((L' - L) v)
    rw [sub_apply, sub_sub_cancel] at this
    exact this
  nlinarith [hL v]

/-- Injectivity on a convex set where the derivative is `ε`-close to `L`, `ε < c`. -/
theorem injOn_of_fderiv_near {U : Set E} (hU : Convex ℝ U) {F : E → E}
    {F' : E → E →L[ℝ] E} (hF : ∀ x ∈ U, HasFDerivWithinAt F (F' x) U x) {L : E →L[ℝ] E}
    {c ε : ℝ} (hL : ∀ v, c * ‖v‖ ≤ ‖L v‖) (hnear : ∀ x ∈ U, ‖F' x - L‖ ≤ ε) (hεc : ε < c) :
    InjOn F U := by
  intro x hx y hy hxy
  have h := sub_norm_le_norm_image_sub hU hF hL hnear hx hy
  rw [hxy, sub_self, norm_zero] at h
  have h0 : ‖y - x‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := mul_pos (sub_pos.2 hεc) hpos
    linarith
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

variable [FiniteDimensional ℝ E]

/-- A linear map with `c|v| ≤ |L v|` has `c^{dim E} ≤ |det L|`. -/
theorem pow_finrank_le_abs_det (L : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hL : ∀ v, c * ‖v‖ ≤ ‖L v‖) : c ^ finrank ℝ E ≤ |LinearMap.det (L : E →ₗ[ℝ] E)| := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  have hinj : Function.Injective (L : E →ₗ[ℝ] E) := by
    intro x y hxy
    have h := hL (x - y)
    rw [map_sub, show L x = L y from hxy, sub_self, norm_zero] at h
    have : ‖x - y‖ ≤ 0 := by
      by_contra hpos; push Not at hpos; have := mul_pos hc hpos; linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsurj : Function.Surjective (L : E →ₗ[ℝ] E) :=
    LinearMap.injective_iff_surjective.1 hinj
  have hsub : c • Metric.ball (0 : E) 1 ⊆ L '' Metric.ball (0 : E) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv⟩ := hsurj (c • y)
    refine ⟨v, ?_, hv⟩
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    have h := hL v
    have hv' : L v = c • y := hv
    rw [hv', norm_smul, Real.norm_of_nonneg hc.le] at h
    by_contra hge
    push Not at hge
    have := mul_le_mul_of_nonneg_left hge hc.le
    nlinarith
  have hμ := measure_mono (μ := μ) hsub
  rw [Measure.addHaar_smul, Measure.addHaar_image_continuousLinearMap,
    abs_of_pos (pow_pos hc _)] at hμ
  have hpos : μ (Metric.ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hfin : μ (Metric.ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left hpos hfin).1 hμ
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h2

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- One injectivity piece: `∫_{S'} 1_T(F x) dx ≤ c^{-n} |T|`. -/
theorem setLIntegral_indicator_comp_le {S' : Set E} (hS' : MeasurableSet S') {F : E → E}
    {F' : E → E →L[ℝ] E} (hF : ∀ x ∈ S', HasFDerivWithinAt F (F' x) S' x) (hinj : InjOn F S')
    {c : ℝ} (hc : 0 < c) (hdet : ∀ x ∈ S', ∀ v, c * ‖v‖ ≤ ‖F' x v‖) {T : Set E}
    (hT : MeasurableSet T) :
    ∫⁻ x in S', T.indicator 1 (F x) ∂μ ≤ (ENNReal.ofReal (c ^ finrank ℝ E))⁻¹ * μ T := by
  set q := ENNReal.ofReal (c ^ finrank ℝ E) with hq
  have hq0 : q ≠ 0 := by rw [hq]; exact (ENNReal.ofReal_pos.2 (pow_pos hc _)).ne'
  have hqt : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hq0
  have hpt : ∀ x ∈ S', T.indicator (1 : E → ℝ≥0∞) (F x) ≤
      q⁻¹ * (ENNReal.ofReal |(F' x).det| * T.indicator 1 (F x)) := by
    intro x hx
    have hge : q ≤ ENNReal.ofReal |(F' x).det| :=
      ENNReal.ofReal_le_ofReal (pow_finrank_le_abs_det (F' x) hc (hdet x hx))
    rw [← mul_assoc]
    have h1 : 1 ≤ q⁻¹ * ENNReal.ofReal |(F' x).det| := by
      rw [← ENNReal.inv_mul_cancel hq0 (by rw [hq]; exact ENNReal.ofReal_ne_top)]
      gcongr
    calc T.indicator (1 : E → ℝ≥0∞) (F x) = 1 * T.indicator 1 (F x) := (one_mul _).symm
      _ ≤ _ := by gcongr
  calc ∫⁻ x in S', T.indicator 1 (F x) ∂μ
      ≤ ∫⁻ x in S', q⁻¹ * (ENNReal.ofReal |(F' x).det| * T.indicator 1 (F x)) ∂μ :=
        setLIntegral_mono' hS' hpt
    _ = q⁻¹ * ∫⁻ x in S', ENNReal.ofReal |(F' x).det| * T.indicator 1 (F x) ∂μ :=
        lintegral_const_mul' _ _ hqt
    _ = q⁻¹ * ∫⁻ y in F '' S', T.indicator 1 y ∂μ := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS' hF hinj]
    _ ≤ q⁻¹ * ∫⁻ y, T.indicator 1 y ∂μ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = q⁻¹ * μ T := by rw [lintegral_indicator_one hT]

/-- Change of variables on a finite cover of `S` by injectivity pieces `P i`: the push-forward
of `ρ μ` restricted to `S` (with `ρ ≤ M` on `S`) has density at most `#I · M · c^{-n}`. -/
theorem map_restrict_withDensity_le_of_cover {ι : Type*} (I : Finset ι) {S : Set E}
    (hS : MeasurableSet S) (P : ι → Set E) (hP : ∀ i ∈ I, MeasurableSet (P i))
    (hcov : S ⊆ ⋃ i ∈ I, P i) {F : E → E} {F' : E → E →L[ℝ] E}
    (hF : ∀ i ∈ I, ∀ x ∈ P i, HasFDerivWithinAt F (F' x) (P i) x)
    (hinj : ∀ i ∈ I, InjOn F (P i)) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ i ∈ I, ∀ x ∈ P i, ∀ v, c * ‖v‖ ≤ ‖F' x v‖)
    {ρ : E → ℝ≥0∞} (hρ : Measurable ρ) {M : ℝ≥0} (hρM : ∀ x ∈ S, ρ x ≤ M) :
    ((μ.withDensity ρ).restrict S).map F ≤
      ((I.card : ℝ≥0∞) * M * (ENNReal.ofReal (c ^ finrank ℝ E))⁻¹) • μ := by
  set ν := (μ.withDensity ρ).restrict S with hν
  -- `F` is continuous on each piece, hence a.e.-measurable for `ν`
  have hFm : AEMeasurable F ν := by
    have hU : AEMeasurable F (μ.restrict (⋃ i : I, P i.1)) :=
      AEMeasurable.iUnion fun i =>
        ContinuousOn.aemeasurable (fun x hx => (hF i.1 i.2 x hx).continuousWithinAt) (hP i.1 i.2)
    have hcov' : S ⊆ ⋃ i : I, P i.1 := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
    have hS' : AEMeasurable F (μ.restrict S) := hU.mono_measure (Measure.restrict_mono hcov' le_rfl)
    rw [hν, restrict_withDensity hS]
    exact hS'.mono_ac (withDensity_absolutelyContinuous _ _)
  refine Measure.le_iff.2 fun T hT => ?_
  set q := ENNReal.ofReal (c ^ finrank ℝ E)
  -- restriction to `S` is dominated by the sum of the restrictions to the pieces
  have hsum : μ.restrict S ≤ ∑ i ∈ I, μ.restrict (P i ∩ S) := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.coe_finsetSum, Finset.sum_apply]
    calc μ (A ∩ S) ≤ μ (⋃ i ∈ I, A ∩ (P i ∩ S)) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx.2)
          exact mem_iUnion₂.2 ⟨i, hi, hx.1, hxi, hx.2⟩
      _ ≤ ∑ i ∈ I, μ (A ∩ (P i ∩ S)) := measure_biUnion_finset_le I _
      _ = ∑ i ∈ I, μ.restrict (P i ∩ S) A := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Measure.restrict_apply hA]
  have hpiece : ∀ i ∈ I, ∫⁻ x, T.indicator 1 (F x) ∂μ.restrict (P i ∩ S) ≤ q⁻¹ * μ T := by
    intro i hi
    exact setLIntegral_indicator_comp_le μ ((hP i hi).inter hS)
      (fun x hx => (hF i hi x hx.1).mono inter_subset_left)
      ((hinj i hi).mono inter_subset_left) hc (fun x hx => hdet i hi x hx.1) hT
  calc ν.map F T = ∫⁻ y, T.indicator 1 y ∂(ν.map F) := (lintegral_indicator_one hT).symm
    _ = ∫⁻ x, T.indicator 1 (F x) ∂ν :=
        lintegral_map' (measurable_one.indicator hT).aemeasurable hFm
    _ = ∫⁻ x, T.indicator 1 (F x) ∂((μ.restrict S).withDensity ρ) := by
        rw [hν, restrict_withDensity hS]
    _ ≤ ∫⁻ x, ((ρ * fun x => T.indicator (1 : E → ℝ≥0∞) (F x)) : E → ℝ≥0∞) x ∂(μ.restrict S) :=
        lintegral_withDensity_le_lintegral_mul _ hρ _
    _ ≤ ∫⁻ x, (M : ℝ≥0∞) * T.indicator 1 (F x) ∂(μ.restrict S) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => ?_))
        simp only [Pi.mul_apply]
        gcongr
        exact hρM x hx
    _ = (M : ℝ≥0∞) * ∫⁻ x, T.indicator 1 (F x) ∂(μ.restrict S) :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ (M : ℝ≥0∞) * ∫⁻ x, T.indicator 1 (F x) ∂(∑ i ∈ I, μ.restrict (P i ∩ S)) :=
        mul_le_mul_right (lintegral_mono' hsum le_rfl) _
    _ = (M : ℝ≥0∞) * ∑ i ∈ I, ∫⁻ x, T.indicator 1 (F x) ∂μ.restrict (P i ∩ S) := by
        rw [lintegral_finsetSum_measure]
    _ ≤ (M : ℝ≥0∞) * ∑ _i ∈ I, q⁻¹ * μ T := by gcongr with i hi; exact hpiece i hi
    _ = ((I.card : ℝ≥0∞) * M * q⁻¹) • μ T := by
        rw [Finset.sum_const, nsmul_eq_mul, smul_eq_mul]; ring

end Inject

section Grid

variable {n : ℕ}

/-- The grid cube of side `s` with integer index `z`. -/
def gridCube (s : ℝ) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Ico ((z i : ℝ) * s) ((z i + 1 : ℝ) * s)

theorem convex_gridCube (s : ℝ) (z : Fin n → ℤ) : Convex ℝ (gridCube s z) :=
  convex_pi fun _ _ => convex_Ico _ _

theorem measurableSet_gridCube (s : ℝ) (z : Fin n → ℤ) : MeasurableSet (gridCube s z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- Two points of one grid cube are at sup-distance at most `s`. -/
theorem norm_sub_le_of_mem_gridCube {s : ℝ} (hs : 0 < s) {z : Fin n → ℤ} {x y : Fin n → ℝ}
    (hx : x ∈ gridCube s z) (hy : y ∈ gridCube s z) : ‖x - y‖ ≤ s := by
  refine (pi_norm_le_iff_of_nonneg hs.le).2 fun i => ?_
  have hxi := hx i (mem_univ i)
  have hyi := hy i (mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]

/-- The index set of the grid cubes meeting the sup-norm ball of radius `R`. -/
def cubeIdx (s R : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌈R / s⌉) ⌈R / s⌉

theorem card_cubeIdx (s R : ℝ) :
    (cubeIdx (n := n) s R).card = ((2 * ⌈R / s⌉ + 1).toNat) ^ n := by
  rw [cubeIdx, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 2
  ring

/-- The grid cubes with indices in `cubeIdx s R` cover the sup-norm closed ball of radius `R`. -/
theorem subset_biUnion_gridCube {s : ℝ} (hs : 0 < s) (R : ℝ) :
    Metric.closedBall (0 : Fin n → ℝ) R ⊆ ⋃ z ∈ cubeIdx s R, gridCube s z := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  refine mem_iUnion₂.2 ⟨fun i => ⌊x i / s⌋, ?_, fun i _ => ?_⟩
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have hxi : -R ≤ x i := by
        have := norm_le_pi_norm x i; rw [Real.norm_eq_abs] at this
        linarith [neg_abs_le (x i)]
      have h1 : -(R / s) ≤ x i / s := by
        have := div_le_div_of_nonneg_right hxi hs.le; rwa [neg_div] at this
      have h2 : -(⌈R / s⌉ : ℝ) ≤ x i / s := le_trans (neg_le_neg (Int.le_ceil _)) h1
      have h3 : (-⌈R / s⌉ : ℤ) ≤ ⌊x i / s⌋ := Int.le_floor.2 (by push_cast; exact h2)
      exact h3
    · have hxi : x i ≤ R := by
        have := norm_le_pi_norm x i; rw [Real.norm_eq_abs] at this
        linarith [le_abs_self (x i)]
      have h1 : x i / s ≤ R / s := div_le_div_of_nonneg_right hxi hs.le
      exact (Int.floor_le_floor h1).trans (Int.floor_le_ceil _)
  · constructor
    · have := Int.floor_le (x i / s)
      calc (⌊x i / s⌋ : ℝ) * s ≤ x i / s * s := mul_le_mul_of_nonneg_right this hs.le
        _ = x i := div_mul_cancel₀ _ hs.ne'
    · have := Int.lt_floor_add_one (x i / s)
      calc x i = x i / s * s := (div_mul_cancel₀ _ hs.ne').symm
        _ < ((⌊x i / s⌋ : ℝ) + 1) * s := mul_lt_mul_of_pos_right this hs

end Grid

end KineticRiesz.Impl.LaneG.FailEnt
