module
public import KineticRiesz.Pro.MainCMidResidual
public import KineticRiesz.Pro.MainCMidInterpolation
public import KineticRiesz.Pro.MainCFineFubini
public import KineticRiesz.Pro.MainPErrMeas

/-! Integrate the absolute value of the triangular and interpolation
remainders after summing ordered pairs, retaining the normalization. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Exponents


theorem window_bound (hN : 2 ≤ N) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    {μ : Measure (Config d N)} [SFinite μ] {B : ℝ → ℝ≥0∞}
    {E : Config d N → Fin N → Fin N → ℝ → ℝ}
    (hm : ∀ i j : Fin N, Measurable fun p : Config d N × ℝ =>
      E p.1 i j (projIcc 0 (T:ℝ) T.2 p.2))
    (hb : ∀ u ∈ Icc (max (t-h) 0) t, u < t → ∀ i j : Fin N, i ≠ j →
      ∫⁻ z, ‖E z i j u‖ₑ ∂μ ≤ B u) :
    ∫⁻ z, ‖pairAggr Finset.univ (fun i j => ∫ u in max (t-h) 0..t, E z i j u)‖ₑ ∂μ ≤
      ENNReal.ofReal (N:ℝ) * ∫⁻ u in Ioc (max (t-h) 0) t, B u := by
  let a := max (t-h) 0
  let F (i j : Fin N) (z : Config d N) (u : ℝ) := ‖E z i j (projIcc 0 (T:ℝ) T.2 u)‖ₑ
  let G (i j : Fin N) (z : Config d N) := ∫⁻ u in Ioc a t, F i j z u
  have he (u) (hu : u ∈ Ioc a t) : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem T.2 (show u ∈ Icc (0:ℝ) T from
      ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩))
  have hme (i j : Fin N) : Measurable (Function.uncurry (F i j)) := (hm i j).enorm
  refine ordered_cost (G := G) (F := fun i j z => ∫ u in a..t, E z i j u)
    hN (fun i j => (hme i j).lintegral_prod_right') ?_ ?_
  · intro i j z
    rw [intervalIntegral.integral_of_le (show a ≤ t from max_le (sub_le_self _ hh.le) ht.1)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [F,he u hu,le_refl]
  · intro i j hij
    unfold G
    rw [lintegral_lintegral_swap (hme i j).aemeasurable]
    refine lintegral_mono_ae ?_
    have he' : ∀ᵐ u ∂volume, u ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he'] with u hu hut
    simp only [F,he u hu]
    exact hb u (Ioc_subset_Icc_self hu) (lt_of_le_of_ne hu.2 hut) i j hij

variable {X₀ : Type*} [MeasurableSpace X₀]

theorem measurable_window (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    {E : X₀ → Fin N → Fin N → ℝ → ℝ}
    (hm : ∀ i j : Fin N, Measurable fun p : X₀ × ℝ =>
      E p.1 i j (projIcc 0 (T:ℝ) T.2 p.2)) :
    Measurable fun x => pairAggr Finset.univ (fun i j => ∫ u in max (t-h) 0..t, E x i j u) := by
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_)
  refine measurable_intervalIntegral_of_eqOn (hm i j) (max_le (sub_le_self _ hh.le) ht.1)
    (fun x u hu => ?_)
  have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val
    (projIcc_of_mem T.2 ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩)
  rw [he]

theorem unit_bound {μ : Measure X₀} [SFinite μ] {B : ℝ≥0∞}
    {F : X₀ → ℝ → ℝ} (hm : Measurable (Function.uncurry F))
    (hB : ∀ a ∈ Icc (0:ℝ) 1, ∫⁻ x, ‖F x a‖ₑ ∂μ ≤ B) :
    ∫⁻ x, ‖∫ a in (0:ℝ)..1, F x a‖ₑ ∂μ ≤ B := by
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  refine (lintegral_mono fun x => enorm_integral_le_lintegral_enorm _).trans ?_
  rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry fun x a => ‖F x a‖ₑ)
    (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) from hm.enorm.aemeasurable)]
  refine le_trans (b := ∫⁻ _ in Ioc (0:ℝ) 1, B) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact hB a (Ioc_subset_Icc_self ha)
  · simp

theorem grad_l1 {μ : Measure X₀} [IsProbabilityMeasure μ]
    {F : X₀ → ℝ} {B : ℝ≥0∞} (hB : eLpNorm F 2 μ ≤ B) :
    ∫⁻ x, ‖F x‖ₑ ∂μ ≤ B := by
  by_cases ht : B = ⊤
  · rw [ht]; exact le_top
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top ((hB.trans_lt (lt_top_iff_ne_top.mpr ht)).ne)
  rw [← eLpNorm_one_eq_lintegral_enorm hm]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hB

theorem weighted_add_bound {μ : Measure X₀} {F G : X₀ → ℝ} {c : ℝ} {A B : ℝ≥0∞}
    (hm : Measurable F) (hF : ∫⁻ x, ‖F x‖ₑ ∂μ ≤ A) (hG : ∫⁻ x, ‖G x‖ₑ ∂μ ≤ B) :
    ∫⁻ x, ‖c * F x + G x‖ₑ ∂μ ≤ ‖c‖ₑ * A + B := by
  refine le_trans (lintegral_mono (fun x => enorm_add_le (c * F x) (G x))) ?_
  simp_rw [enorm_mul]
  rw [lintegral_add_left (show Measurable (fun x => ‖c‖ₑ * ‖F x‖ₑ) from measurable_const.mul hm.enorm),
    lintegral_const_mul' _ _ (enorm_ne_top)]
  exact add_le_add (mul_le_mul_right hF _) hG

#print axioms window_bound
#print axioms measurable_window
#print axioms unit_bound
#print axioms grad_l1
#print axioms weighted_add_bound
end Mid
end KineticRiesz.Pro.MainC
