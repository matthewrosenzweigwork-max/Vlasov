module
public import KineticRiesz.Pro.AngKernel
public import KineticRiesz.Impl.LaneE.C4Visit
public import KineticRiesz.Impl.LaneE.C4TCut

/-! The visit estimate is uniform under convolution shifts in a fixed ball. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

variable {hq : 2*q ≤ d} {c A b T C : ℝ} {x v : ℝ → Pos d}

def visitC (q : ℕ) (T A c : ℝ) : ℝ :=
  q * (((⌈T * (2 * A + 1) / c⌉₊ : ℝ) + 1) * (4 / c))

theorem visitC_nonneg (q : ℕ) (T A : ℝ) (hc : 0 < c) : 0 ≤ visitC q T A c := by
  unfold visitC
  positivity

def visitSet (hq : 2*q ≤ d) (ε : ℝ) : Set (Pos d) :=
  ⋃ k : Fin q, {y | ‖pvec hq k y‖ < Real.sqrt ε}

theorem visitSet_measurable (hq : 2*q ≤ d) (ε : ℝ) : MeasurableSet (visitSet hq ε) :=
  MeasurableSet.iUnion (fun k => measurableSet_lt (continuous_pvec hq k).norm.measurable measurable_const)

def visitEnv (hq : 2*q ≤ d) (C ε : ℝ) (x : ℝ → Pos d) (t : ℝ) (y : Pos d) : ℝ :=
  C * Real.sqrt ε + (visitSet hq ε).indicator (fun _ => C) (x t - y)

theorem visitEnv_measurable (hq : 2*q ≤ d) (C ε : ℝ) (hx : Continuous x) :
    Measurable (Function.uncurry (visitEnv hq C ε x)) :=
  measurable_const.add ((measurable_const.indicator (visitSet_measurable hq ε)).comp
    ((hx.measurable.comp measurable_fst).sub measurable_snd))

theorem visitEnv_bounded (hq : 2*q ≤ d) (hC : 0 ≤ C) (hε1 : ε ≤ 1) (x : ℝ → Pos d)
    (t : ℝ) (y : Pos d) : 0 ≤ visitEnv hq C ε x t y ∧ visitEnv hq C ε x t y ≤ 2*C := by
  unfold visitEnv
  have h := mul_le_of_le_one_right hC ((Real.sqrt_le_sqrt hε1).trans_eq Real.sqrt_one)
  have h' := mul_nonneg hC (Real.sqrt_nonneg ε)
  by_cases hy : x t - y ∈ visitSet hq ε
  · rw [indicator_of_mem hy]; constructor <;> linarith
  · rw [indicator_of_notMem hy]; constructor <;> linarith

theorem visitEnv_le (hq : 2*q ≤ d) (hC : 0 ≤ C)
    {W : ℝ} {t : ℝ} {y : Pos d}
    (h : W ≤ C ∧ ((∀ k, Real.sqrt ε ≤ ‖pvec hq k (x t - y)‖) → W ≤ C * Real.sqrt ε)) :
    W ≤ visitEnv hq C ε x t y := by
  unfold visitEnv
  by_cases hy : x t - y ∈ visitSet hq ε
  · rw [indicator_of_mem hy]
    exact h.1.trans (le_add_of_nonneg_left (by positivity))
  · rw [indicator_of_notMem hy, add_zero]
    exact h.2 (fun k => le_of_not_gt (fun hk => hy (mem_iUnion.mpr ⟨k,hk⟩)))

def PlanePaths (hq : 2*q ≤ d) (b c A : ℝ) (x v : ℝ → Pos d) : Prop :=
  ∀ k : Fin q,
    (∀ t ∈ Icc 0 b, HasDerivWithinAt (fun u => pvec hq k (x u)) (pvec hq k (v t)) (Icc 0 b) t) ∧
    (∀ t ∈ Icc 0 b, ∀ t' ∈ Icc 0 b, ‖pvec hq k (v t) - pvec hq k (v t')‖ ≤ A * |t - t'|) ∧
    ∀ t ∈ Icc 0 b, 2*c ≤ max ‖pvec hq k (x t)‖ ‖pvec hq k (v t)‖


theorem visit_shifted (hc : 0 < c) (hA : 0 ≤ A) (hbT : b ≤ T)
    (hpath : PlanePaths hq b c A x v) (hε : Real.sqrt ε ≤ c/2)
    {y : Pos d} (hy : ‖y‖ ≤ c/2) :
    volume ({t | x t - y ∈ visitSet hq ε} ∩ Ioc 0 b) ≤
      ENNReal.ofReal (visitC q T A c * Real.sqrt ε) := by
  let S (k : Fin q) := {t | t ∈ Icc 0 b ∧ ‖pvec hq k (x t) - pvec hq k y‖ < Real.sqrt ε}
  have hsub : {t | x t - y ∈ visitSet hq ε} ∩ Ioc 0 b ⊆ ⋃ k : Fin q, S k := by
    rintro t ⟨ht,hb⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨k, ⟨hb.1.le,hb.2⟩, by rwa [← pvec_sub']⟩
  let D := (((⌈T * (2 * A + 1) / c⌉₊ : ℝ) + 1) * (4 * Real.sqrt ε / c))
  have hK (k : Fin q) : volume (S k) ≤ ENNReal.ofReal D := by
    obtain ⟨hx,hv,htr⟩ := hpath k
    have htr' : ∀ t ∈ Icc 0 b, c ≤ max ‖pvec hq k (x t) - pvec hq k y‖ ‖pvec hq k (v t)‖ := by
      intro t ht
      rcases le_max_iff.mp (htr t ht) with h|h
      · exact le_max_of_le_left (by linarith [norm_pvec_le hq k y, norm_sub_norm_le (pvec hq k (x t)) (pvec hq k y)])
      · exact le_max_of_le_right (by linarith)
    refine (visit_measure_le hc hA hε (fun t ht => (hx t ht).sub_const (pvec hq k y)) hv htr').trans ?_
    apply ENNReal.ofReal_le_ofReal
    unfold D
    gcongr
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun k _ => hK k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  unfold D visitC
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem visitEnv_integral (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 ≤ b) (hbT : b ≤ T) (hC : 0 ≤ C)
    (hpath : PlanePaths hq b c A x v) (hε : Real.sqrt ε ≤ c/2)
    (hx : Continuous x) (y : Pos d) (hy : ‖y‖ ≤ c/2) :
    ∫ t in Ioc 0 b, visitEnv hq C ε x t y ≤
      (T * C + visitC q T A c * C) * Real.sqrt ε := by
  let S := {t | x t - y ∈ visitSet hq ε}
  have hm : MeasurableSet S := (hx.sub continuous_const).measurable (visitSet_measurable hq ε)
  have hvol : (volume.restrict (Ioc 0 b)).real S ≤ visitC q T A c * Real.sqrt ε := by
    rw [Measure.real, Measure.restrict_apply hm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (visit_shifted hc hA hbT hpath hε hy)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (visitC_nonneg q T A hc) (Real.sqrt_nonneg _)))
  have hfun : (fun t => visitEnv hq C ε x t y) =
      fun t => C * Real.sqrt ε + S.indicator (fun _ => C) t := by
    funext t
    rw [visitEnv]
    simp [S,indicator]
  rw [hfun, integral_add (integrable_const _) ((integrable_const C).indicator hm),
    setIntegral_const,Real.volume_real_Ioc_of_le hb,sub_zero,smul_eq_mul,
    integral_indicator_const C hm, smul_eq_mul]
  calc
    _ ≤ T * (C * Real.sqrt ε) + (visitC q T A c * Real.sqrt ε) * C := by gcongr
    _ = _ := by ring

end KineticRiesz.Impl.LaneE.C4
