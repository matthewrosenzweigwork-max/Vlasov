module
public import KineticRiesz.Ext.SF14.Window
public import KineticRiesz.Impl.LaneC.LemPairRow8
public import KineticRiesz.Frozen.Shared.densMeas

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {t : Icc (0:ℝ) T} {L : ℝ≥0} {h r : ℝ}

/- Vector-valued versions of the local Lipschitz and interval lemmas from
KineticRiesz.Impl.LaneC.LemPairDeriv. -/
theorem vector_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Pos d} {x₀ : E} {C : ℝ≥0∞} (h : ∀ᶠ x in 𝓝 x₀, ‖H x - H x₀‖ₑ ≤ C * ‖x - x₀‖ₑ) :
    ‖fderiv ℝ H x₀‖ₑ ≤ C := by
  by_cases hC : C = ⊤
  · rw [hC]; exact le_top
  by_cases hd : DifferentiableAt ℝ H x₀
  · have hlip : ∀ᶠ x in 𝓝 x₀, ‖H x - H x₀‖ ≤ C.toReal * ‖x - x₀‖ := by
      filter_upwards [h] with x hx
      have h1 : ENNReal.ofReal ‖H x - H x₀‖ ≤ ENNReal.ofReal (C.toReal * ‖x - x₀‖) := by
        rw [ofReal_norm_eq_enorm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hC, ofReal_norm_eq_enorm]
        exact hx
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).1 h1
    have := hd.hasFDerivAt.le_of_lip' ENNReal.toReal_nonneg hlip
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_toReal hC]
    exact ENNReal.ofReal_le_ofReal this
  · rw [fderiv_zero_of_not_differentiableAt hd, ← ofReal_norm_eq_enorm, norm_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- Variation of a parametric interval integral, controlled pointwise in time. -/
theorem vector_integral {E : Type*} [NormedAddCommGroup E] {F : E → ℝ → Pos d}
    {u₀ t : ℝ} (hut : u₀ ≤ t) (hint : ∀ x, IntervalIntegrable (F x) volume u₀ t) {x x₀ : E}
    {D : ℝ → ℝ≥0∞} (hD : ∀ u ∈ Icc u₀ t, ‖F x u - F x₀ u‖ₑ ≤ ‖x - x₀‖ₑ * D u) :
    ‖(∫ u in u₀..t, F x u) - ∫ u in u₀..t, F x₀ u‖ₑ ≤ ‖x - x₀‖ₑ * ∫⁻ u in Icc u₀ t, D u := by
  rw [← intervalIntegral.integral_sub (hint x) (hint x₀), intervalIntegral.integral_of_le hut]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ u in Ioc u₀ t, ‖F x u - F x₀ u‖ₑ ≤ ∫⁻ u in Icc u₀ t, ‖F x u - F x₀ u‖ₑ :=
        lintegral_mono_set Ioc_subset_Icc_self
    _ ≤ ∫⁻ u in Icc u₀ t, ‖x - x₀‖ₑ * D u := setLIntegral_mono' measurableSet_Icc hD
    _ = _ := lintegral_const_mul' _ _ enorm_ne_top

def timed (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (r h : ℝ)
    (t : Icc (0:ℝ) T) (g : ℝ → ℝ) (z z' : Phase d) : Pos d :=
  ∫ u in start t h..(t:ℝ), g u • scoreFreeIntegrand K χ Z r t u z z'

def taper (t h u : ℝ) := 1 - (t-u)/h

theorem taper_bound (t : Icc (0:ℝ) T) (hh : 0 < h) :
    ∀ u ∈ Icc (start t h) (t:ℝ), |taper t h u| ≤ 1 := by
  intro u hu
  have hv : ((t:ℝ)-u)/h ≤ 1 := (div_le_one hh).mpr
    ((sub_le_sub_left hu.1 _).trans (width t h))
  have hw : 0 ≤ ((t:ℝ)-u)/h := div_nonneg (sub_nonneg.mpr hu.2) hh.le
  unfold taper
  rw [abs_le]
  constructor <;> linarith

theorem Window.timed_ii (W : Window K χ f Z L t h) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hr : 0 < r) {g : ℝ → ℝ} (hg : Continuous g) (z z' : Phase d) :
    IntervalIntegrable (fun u => g u • scoreFreeIntegrand K χ Z r t u z z') volume
      (start t h) (t:ℝ) := by
  have hp : ContinuousOn (P Z t (z,z')) (Icc (start t h) (t:ℝ)) :=
    fun u hu => ((W.path (z,z')).2 u hu).continuousWithinAt
  simp only [kernel_eq]
  refine ContinuousOn.intervalIntegrable_of_Icc (start_le t W.pos) ?_
  exact hg.continuousOn.smul ((Kr_continuous W.cut hK2.continuousOn hr).comp_continuousOn
    (hp.fst.fst.sub hp.snd.fst))

theorem timed_A (K : Pos d → Pos d) (χ : Pos d → ℝ) (r : ℝ) (hh : 0 < h)
    (z z' : Phase d) :
    timed K χ Z r h t (fun _ => 1) z z' = h • scoreFreeA K χ Z r h t z z' := by
  unfold timed start scoreFreeA
  simp only [one_smul,smul_smul, one_div, mul_inv_cancel₀ hh.ne']

theorem Window.timed_bound (W : Window K χ f Z L t h)
    (hr : 0 < r) {g : ℝ → ℝ} (hg : ∀ u ∈ Icc (start t h) (t:ℝ), |g u| ≤ 1)
    {M : ℝ} (hM : ∀ y, ‖Kr K χ r y‖ ≤ M) (z : Phase d × Phase d) :
    ‖timed K χ Z r h t g z.1 z.2‖ₑ ≤ ENNReal.ofReal M * occ Z t h r z := by
  unfold timed
  rw [intervalIntegral.integral_of_le (start_le t W.pos),← integral_Icc_eq_integral_Ioc,
    occ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (enorm_integral_le_lintegral_enorm _) (setLIntegral_mono' measurableSet_Icc ?_)
  intro u hu
  simp only [kernel_eq,← ofReal_norm_eq_enorm,norm_smul,Real.norm_eq_abs]
  let x := rel Z t z u
  by_cases hx : x ∈ closedBall (0:Pos d) (2*r)
  · rw [ind,indicator_of_mem hx,Pi.one_apply,mul_one]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_left (norm_nonneg _) (hg u hu)).trans (hM _))
  have hx' : 2*r < ‖x‖ := by simpa [mem_closedBall] using hx
  rw [Kr_eq_zero_of_far W.cut hr x hx',norm_zero,mul_zero,ENNReal.ofReal_zero]
  exact bot_le

theorem Window.timed_bounded (W : Window K χ f Z L t h)
    {g : ℝ → ℝ} (hg : ∀ u ∈ Icc (start t h) (t:ℝ), |g u| ≤ 1)
    {M : ℝ} (hM : ∀ y, ‖Kr K χ r y‖ ≤ M) (z z' : Phase d) :
    ‖timed K χ Z r h t g z z'‖ ≤ M * |(t:ℝ)-start t h| := by
  unfold timed
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le (start_le t W.pos)]
  intro u hu
  rw [norm_smul,Real.norm_eq_abs,kernel_eq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg u (Ioc_subset_Icc_self hu))).trans (hM _)

#print axioms Window.timed_bounded
#print axioms Window.timed_bound
end KineticRiesz.Pro.SF
