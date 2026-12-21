module
public import KineticRiesz.Pro.MainCEqualSplit
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Manuscript lines 1601–1620. A uniform moment of order strictly above
one at each fixed scale suffices in place of convergence of the derivatives
of the score. The domination below occurs before the outer integral, so no
measurability in time of the chosen approximating kernels is required. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
variable {d N : ℕ} {p : ℝ}

def momentCost (p M : ℝ) (N : ℕ) :=
  4 * (((N:ℝ)^(1/4:ℝ))^(1-p) * M) + 257 * (N:ℝ)^(-1/4:ℝ)

theorem momentCost_tendsto (hp : 1 < p) (M : ℝ) :
    Tendsto (momentCost p M) atTop (𝓝 0) := by
  have hu : Tendsto (fun N : ℕ => ((N:ℝ)^(1/4:ℝ))^(1-p)) atTop (𝓝 0) := by
    rw [show 1-p = -(p-1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      ((tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp tendsto_natCast_atTop_atTop)
  have hv : Tendsto (fun N : ℕ => (N:ℝ)^(-1/4:ℝ)) atTop (𝓝 0) := by
    rw [show (-1/4:ℝ) = -(1/4) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp tendsto_natCast_atTop_atTop
  unfold momentCost
  simpa only [zero_mul,mul_zero,add_zero] using
    ((hu.mul_const M).const_mul 4).add (hv.const_mul 257)

theorem momentCost_bound (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (hN : 2 ≤ N) (hp : 1 < p) {M : ℝ} (hM : 0 ≤ M) {b : Phase d → Phase d → ℝ}
    (hb : Integrable (Function.uncurry b) (μ.prod μ))
    (hm : ∫⁻ z, ‖Function.uncurry b z‖ₑ^p ∂μ.prod μ ≤ ENNReal.ofReal M) :
    (∫⁻ Z, ‖sameDev μ b Z‖ₑ ∂sameProd μ N) ≤ ENNReal.ofReal (momentCost p M N) := by
  have hn : 0 < N := by omega
  obtain ⟨g,⟨hg,hg'⟩,he⟩ := approx_moment hb.aemeasurable hp
    (show 0 < (N:ℝ)^(1/4:ℝ) by positivity)
  refine (sameDev_approx μ hN (a := Function.curry g) hg hg' hb).trans ?_
  unfold momentCost
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_mul (by positivity : 0 ≤ ((N:ℝ)^(1/4:ℝ))^(1-p)),show ENNReal.ofReal (4:ℝ) = 4 by norm_num]
  exact add_le_add (mul_le_mul' le_rfl (he.trans (mul_le_mul' le_rfl hm))) le_rfl

theorem scalar_bound (μ : Measure (Phase d)) (hN : 2 ≤ N)
    {b : Phase d → Phase d → ℝ} {D : ℝ}
    (hb : (∫ z, |Function.uncurry b z| ∂μ.prod μ) ≤ D) :
    |scalar N μ b| ≤ 2 * D := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ)-1 := by linarith
  have h : |pairMean μ b| ≤ D := by
    unfold pairMean
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [Real.norm_eq_abs] using hb
  rw [scalar, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/(N-1))]
  exact mul_le_mul ((div_le_iff₀ hn).mpr (by linarith)) h (abs_nonneg _) (by norm_num)

theorem scalar_sum (μ : Measure (Phase d)) (hN : 2 ≤ N) (S : Finset ℕ)
    {b : ℕ → Phase d → Phase d → ℝ} {D : ℕ → ℝ}
    (hD : Summable D) (hn : ∀ n, 0 ≤ D n)
    (hb : ∀ n ∈ S, (∫ z, |Function.uncurry (b n) z| ∂μ.prod μ) ≤ D n) :
    |∑ n ∈ S, scalar N μ (b n)| ≤ 2 * ∑' n, D n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun n h => scalar_bound μ hN (hb n h)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hD.sum_le_tsum _ fun n _ => hn n) (by norm_num)

/- The moment threshold may depend on the scale. The time integral can
be placed outside the configuration integral without joint measurability
of the weighted errors, using a uniform-in-time numerical majorant. -/
theorem integrated_sum
    (μ : ℝ → Measure (Phase d)) (T : ℝ≥0)
    (hμ : ∀ t ∈ Icc (0:ℝ) T, IsProbabilityMeasure (μ t))
    (S : ℕ → Finset ℕ) (b : ℕ → ℕ → ℝ → Phase d → Phase d → ℝ)
    {D M : ℕ → ℝ} (hD : Summable D) (hn : ∀ n, 0 ≤ D n)
    (hM : ∀ n, 0 ≤ M n) (hp : 1 < p)
    (hb : ∀ N, 2 ≤ N → ∀ n ∈ S N, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      Integrable (Function.uncurry (b N n t)) ((μ t).prod (μ t)) ∧
      (∫ z, |Function.uncurry (b N n t) z| ∂(μ t).prod (μ t)) ≤ D n)
    (hm : ∀ n, ∀ᶠ N in atTop, n ∈ S N → ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      (∫⁻ z, ‖Function.uncurry (b N n t) z‖ₑ^p ∂(μ t).prod (μ t)) ≤ ENNReal.ofReal (M n)) :
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
      ∑ n ∈ S N, ‖sameDev (μ t) (b N n t) Z‖ₑ ∂sameProd (μ t) N) atTop (𝓝 0) := by
  classical
  choose k hk using fun n => eventually_atTop.1 (hm n)
  let A := fun N n => if k n ≤ N then min (4 * D n) (momentCost p (M n) N) else 4 * D n
  have hA0 (N n) : 0 ≤ A N n := by
    have := hn n
    have := hM n
    unfold A momentCost
    split <;> positivity
  have hA (N n) : A N n ≤ 4 * D n := by
    unfold A
    split
    · exact min_le_left _ _
    · exact le_rfl
  have hAlim (n) : Tendsto (fun N => A N n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (momentCost_tendsto hp (M n)) (Eventually.of_forall fun N => hA0 N n) ?_
    filter_upwards [eventually_ge_atTop (k n)] with N hN
    simp only [A,ite_eq_left hN]
    exact min_le_right _ _
  have h4 := hD.mul_left (4:ℝ)
  have hsum : Tendsto (fun N => ∑' n, A N n) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := A) (g := fun _ => (0:ℝ)) h4
      hAlim (Eventually.of_forall fun N n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA0 N n)]; exact hA N n)
    simpa using h
  have hu := ENNReal.tendsto_ofReal (hsum.mul_const (T:ℝ))
  rw [zero_mul, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hs : Summable (A N) := Summable.of_nonneg_of_le (hA0 N) (hA N) h4
  have heT : ENNReal.ofReal (T:ℝ) = volume (Icc (0:ℝ) T) := by rw [Real.volume_Icc,sub_zero]
  rw [ENNReal.ofReal_mul (tsum_nonneg (hA0 N)),heT,← setLIntegral_const]
  apply lintegral_mono_ae
  have hm' (n) (h : n ∈ S N) : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), k n ≤ N →
      (∫⁻ z, ‖Function.uncurry (b N n t) z‖ₑ^p ∂(μ t).prod (μ t)) ≤ ENNReal.ofReal (M n) := by
    by_cases he : k n ≤ N
    · exact (hk n N he h).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hx => (he hx).elim
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Filter.eventually_all_finset (S N)).2 (hb N hN),
    (Filter.eventually_all_finset (S N)).2 hm'] with t ht hb' hm''
  have : IsProbabilityMeasure (μ t) := hμ t ht
  have hL (n) (h : n ∈ S N) := sameDev_l1 (μ t) hN (hb' n h).1
  rw [lintegral_finsetSum' _ (fun n h => (hL n h).1.aemeasurable.enorm)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hs.sum_le_tsum (S N) (fun n _ => hA0 N n)))
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => hA0 N n)]
  refine Finset.sum_le_sum fun n h => ?_
  have hx : (∫⁻ Z, ‖sameDev (μ t) (b N n t) Z‖ₑ ∂sameProd (μ t) N) ≤
      ENNReal.ofReal (4 * D n) := by
    rw [lint_abs (hL n h).1]
    exact ENNReal.ofReal_le_ofReal ((hL n h).2.trans
      (mul_le_mul_of_nonneg_left (hb' n h).2 (by norm_num)))
  unfold A
  split
  · next he =>
    rcases le_total (4 * D n) (momentCost p (M n) N) with hv|hv
    · rw [min_eq_left hv]; exact hx
    · rw [min_eq_right hv]
      exact momentCost_bound (μ t) hN hp (hM n) (hb' n h).1 (hm'' n h he)
  · exact hx

#print axioms integrated_sum
#print axioms scalar_sum
end KineticRiesz.Pro.MainC.Equal
