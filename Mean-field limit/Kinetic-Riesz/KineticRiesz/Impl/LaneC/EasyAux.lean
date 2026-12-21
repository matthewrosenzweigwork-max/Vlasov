module

public import KineticRiesz.Frozen.LaneC.IsCb2Half
public import KineticRiesz.Frozen.LaneC.EasyHyp
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Lane C helpers for `thm_main_easy_implies_length` (eq:easy ⇒ eq:length, l.856-899; edge l.842-845)

Author: worker-C. Quarantined impl helper (namespace `KineticRiesz.Impl.LaneC.EasyAux`), not an anchor.
No sorry, no custom axioms. Definitions come from the frozen FREEZE-2 modules.

* R1: `easy_isProbDensity`, `easy_regularity` (IsProbDensity, C¹, locally Lipschitz derivative).
* R2: 1D tools `second_diff_ge`, `concave_lower`, `convex_lower`.
* R5: `lintegral_unit_le` — 1D bound ∫_{[a,a+1]} G^{-1/4}(G'')₊^{5/4} ≤ K(B,H) via Vitali covering
  (route deviation from the source's dyadic grids).
* R6: `lintegral_weighted_direction` — weighted bound along a fixed direction by translation-averaging
  over unit segments (route deviation from unit cubes).
* R4: `pointwise_hess_bound` — concave direction e_i ± e_j ⇒ pointwise bound, else a convex coordinate
  direction (route deviation from polarization); `hess_weighted_finite` is the R4-R6 target
  `∫⁻_{g>0} w g^{-1/4} ‖D²g‖^{5/4} < ⊤`, the interface consumed with lane D's R3.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal


namespace KineticRiesz.Impl.LaneC.EasyAux
open KineticRiesz
variable {d : ℕ}

theorem integrable_weight {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) : Integrable w := by
  obtain ⟨hpos, hC2, -, hint⟩ := hw
  refine hint.mono hC2.continuous.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hpos z), abs_of_nonneg]
  · nlinarith [hpos z, sq_nonneg ‖z.2‖]
  · have := hpos z; positivity

theorem easy_isProbDensity {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : EasyHyp d w f₀) : IsProbDensity f₀ := by
  obtain ⟨g, hg0, ⟨hgC, ⟨B, hB⟩, -⟩, hfg, hint⟩ := hf₀
  have hfeq : f₀ = fun z => w z * g z := funext hfg
  refine ⟨fun z => by rw [hfg]; exact mul_nonneg (hw.1 z).le (hg0 z), ?_, hint⟩
  rw [hfeq]
  refine ((integrable_weight hw).mul_const B).mono
    (hw.2.1.continuous.mul hgC.continuous).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hwz := hw.1 z
  have hgB : g z ≤ B := le_trans (le_abs_self _) (hB z).1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwz.le (hg0 z)),
    abs_of_nonneg (mul_nonneg hwz.le ((hg0 z).trans hgB))]
  exact mul_le_mul_of_nonneg_left hgB hwz.le

theorem easy_contDiff_two {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : EasyHyp d w f₀) : ContDiff ℝ 2 f₀ := by
  obtain ⟨g, -, ⟨hgC, -, -⟩, hfg, -⟩ := hf₀
  have hfeq : f₀ = fun z => w z * g z := funext hfg
  rw [hfeq]; exact ContDiff.mul hw.2.1 hgC

theorem easy_regularity {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : EasyHyp d w f₀) : ContDiff ℝ 1 f₀ ∧ LocallyLipschitz (fderiv ℝ f₀) := by
  have h2 := easy_contDiff_two hw hf₀
  exact ⟨h2.of_le (by norm_num), (ContDiff.fderiv_right (m := 1) h2 (by norm_num)).locallyLipschitz⟩

end KineticRiesz.Impl.LaneC.EasyAux

namespace KineticRiesz.Impl.LaneC.EasyAux
open KineticRiesz

/-- Second difference lower bound from a lower bound on `f''` (1D). -/
theorem second_diff_ge {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {t r m : ℝ} (hr : 0 ≤ r)
    (hm : ∀ s ∈ Icc (t - r) (t + r), m ≤ deriv^[2] f s) :
    m * r ^ 2 ≤ f (t + r) + f (t - r) - 2 * f t := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) :=
    (hf.iterate_deriv' 1 1).differentiable (by norm_num)
  set φ : ℝ → ℝ := fun s => f s - m / 2 * (s - t) ^ 2 with hφ
  have hφd : ∀ s, HasDerivAt φ (deriv f s - m * (s - t)) s := by
    intro s
    have h1 := (hd1 s).hasDerivAt
    have h2 : HasDerivAt (fun s => m / 2 * (s - t) ^ 2) (m * (s - t)) s := by
      have := ((hasDerivAt_id s).sub_const t).fun_pow 2
      convert this.const_mul (m / 2) using 1
      · funext x; simp
      · simp; ring
    exact h1.sub h2
  have hderφ : deriv φ = fun s => deriv f s - m * (s - t) := funext fun s => (hφd s).deriv
  have hφd2 : ∀ s, HasDerivAt (deriv φ) (deriv (deriv f) s - m) s := by
    intro s
    rw [hderφ, show (fun s => deriv f s - m * (s - t)) = deriv f - (fun s => m * (s - t)) from by
      funext x; simp]
    have h1 := (hd2 s).hasDerivAt
    have h2 : HasDerivAt (fun s => m * (s - t)) m s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul m
    exact h1.sub h2
  have hconv : ConvexOn ℝ (Icc (t - r) (t + r)) φ := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) ?_ ?_ ?_ ?_
    · exact (fun s => (hφd s).differentiableAt.continuousAt) |> fun h =>
        continuousOn_of_forall_continuousAt fun s _ => h s
    · exact fun s _ => (hφd s).differentiableAt.differentiableWithinAt
    · exact fun s _ => (hφd2 s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc (t - r) (t + r) := interior_subset hs
      have := (hφd2 s).deriv
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        Function.id_def] at this ⊢
      have h := hm s hs'
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        Function.id_def] at h
      rw [this]; linarith
  have hmem1 : t - r ∈ Icc (t - r) (t + r) := ⟨le_rfl, by linarith⟩
  have hmem2 : t + r ∈ Icc (t - r) (t + r) := ⟨by linarith, le_rfl⟩
  have key := hconv.2 hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (t - r) + (1 / 2 : ℝ) • (t + r) = t := by simp [smul_eq_mul]; ring
  rw [hmid] at key
  simp only [hφ, smul_eq_mul] at key
  nlinarith [key]

/-- Concave pointwise bound: a nonnegative function with `f'' ≤ -m` on `[t-r,t+r]` has
`f t ≥ m r² / 2`. -/
theorem concave_lower {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : ∀ s, 0 ≤ f s) {t r m : ℝ}
    (hr : 0 ≤ r) (hm : ∀ s ∈ Icc (t - r) (t + r), deriv^[2] f s ≤ -m) :
    m * r ^ 2 / 2 ≤ f t := by
  have hneg : ContDiff ℝ 2 (fun s => -f s) := hf.neg
  have hder : ∀ s, deriv^[2] (fun s => -f s) s = -deriv^[2] f s := by
    intro s
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    have : deriv (fun s => -f s) = fun s => -deriv f s := funext fun s => deriv.neg
    rw [this]; exact deriv.neg
  have := second_diff_ge hneg hr (m := m) fun s hs => by rw [hder]; linarith [hm s hs]
  nlinarith [hf0 (t + r), hf0 (t - r)]

/-- Strong convexity about a minimiser: if `m ≤ f''` on `[a,b]` and `f ≥ 0`, some `s₀ ∈ [a,b]` has
`m/4 (s-s₀)² ≤ f s` on `[a,b]`. -/
theorem convex_lower {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : ∀ s, 0 ≤ f s) {a b m : ℝ}
    (hab : a ≤ b) (hm : ∀ s ∈ Icc a b, m ≤ deriv^[2] f s) :
    ∃ s₀ ∈ Icc a b, ∀ s ∈ Icc a b, m / 4 * (s - s₀) ^ 2 ≤ f s := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    hf.continuous.continuousOn
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  have hsub : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → Icc u v ⊆ Icc a b :=
    fun u v hu hv _ x hx => ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩
  rcases le_total s s₀ with h | h
  · have key := second_diff_ge hf (t := (s + s₀) / 2) (r := (s₀ - s) / 2) (m := m) (by linarith)
      (fun x hx => hm x (hsub s s₀ hs hs₀ h ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have e1 : (s + s₀) / 2 + (s₀ - s) / 2 = s₀ := by ring
    have e2 : (s + s₀) / 2 - (s₀ - s) / 2 = s := by ring
    rw [e1, e2] at key
    have hmid : f s₀ ≤ f ((s + s₀) / 2) :=
      hmin ⟨by linarith [hs.1], by linarith [hs₀.2]⟩
    nlinarith [hf0 s₀]
  · have key := second_diff_ge hf (t := (s + s₀) / 2) (r := (s - s₀) / 2) (m := m) (by linarith)
      (fun x hx => hm x (hsub s₀ s hs₀ hs h ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have e1 : (s + s₀) / 2 + (s - s₀) / 2 = s := by ring
    have e2 : (s + s₀) / 2 - (s - s₀) / 2 = s₀ := by ring
    rw [e1, e2] at key
    have hmid : f s₀ ≤ f ((s + s₀) / 2) :=
      hmin ⟨by linarith [hs₀.1], by linarith [hs.2]⟩
    nlinarith [hf0 s₀]


/-! ## R5: one-dimensional integral bound -/

theorem integral_rpow_neg_half (L : ℝ) :
    ∫ x in (0 : ℝ)..L, x ^ (-(1 / 2 : ℝ)) = 2 * L ^ (1 / 2 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  ring

theorem lintegral_Icc_right_rpow (s₀ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ s in Icc s₀ (s₀ + L), ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (2 * L ^ (1 / 2 : ℝ)) := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint2 : IntervalIntegrable (fun s : ℝ => (s - s₀) ^ (-(1 / 2 : ℝ))) volume s₀ (s₀ + L) := by
    have := hint.comp_sub_right s₀
    simpa [add_comm] using this
  have hle : s₀ ≤ s₀ + L := by linarith
  rw [setLIntegral_congr_fun measurableSet_Icc
    (g := fun s => ENNReal.ofReal ((s - s₀) ^ (-(1 / 2 : ℝ))))
    (fun s hs => by rw [abs_of_nonneg (by linarith [hs.1])])]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) s₀]
    simp only [sub_self, add_sub_cancel_left]
    rw [integral_rpow_neg_half L]
  · exact (integrableOn_Icc_iff_integrableOn_Ioc).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hint2)
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs =>
      Real.rpow_nonneg (by linarith [hs.1]) _)

theorem lintegral_Icc_left_rpow (s₀ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ s in Icc (s₀ - L) s₀, ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (2 * L ^ (1 / 2 : ℝ)) := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint2 : IntervalIntegrable (fun s : ℝ => (s₀ - s) ^ (-(1 / 2 : ℝ))) volume (s₀ - L) s₀ := by
    have := hint.comp_sub_left s₀
    simpa using this.symm
  have hle : s₀ - L ≤ s₀ := by linarith
  rw [setLIntegral_congr_fun measurableSet_Icc
    (g := fun s => ENNReal.ofReal ((s₀ - s) ^ (-(1 / 2 : ℝ))))
    (fun s hs => by rw [abs_of_nonpos (by linarith [hs.2]), neg_sub])]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) s₀]
    simp only [sub_self, sub_sub_cancel]
    rw [integral_rpow_neg_half L]
  · exact (integrableOn_Icc_iff_integrableOn_Ioc).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hint2)
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs =>
      Real.rpow_nonneg (by linarith [hs.2]) _)

theorem lintegral_Icc_rpow_le (s₀ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ s in Icc (s₀ - L) (s₀ + L), ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) ≤
      ENNReal.ofReal (4 * L ^ (1 / 2 : ℝ)) := by
  have hsub : Icc (s₀ - L) (s₀ + L) ⊆ Icc (s₀ - L) s₀ ∪ Icc s₀ (s₀ + L) := by
    intro s hs
    rcases le_total s s₀ with h | h
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨h, hs.2⟩
  calc _ ≤ ∫⁻ s in Icc (s₀ - L) s₀ ∪ Icc s₀ (s₀ + L), ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) :=
        lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ = ENNReal.ofReal (2 * L ^ (1 / 2 : ℝ)) + ENNReal.ofReal (2 * L ^ (1 / 2 : ℝ)) := by
        rw [lintegral_Icc_left_rpow s₀ hL, lintegral_Icc_right_rpow s₀ hL]
    _ = ENNReal.ofReal (4 * L ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- The 1D integrand `G^{-1/4} (G'')_+^{5/4}` (zero where `G = 0`, since `0 ^ (-1/4) = 0`). -/
noncomputable def convexIntegrand (G : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (G s ^ (-(1 / 4 : ℝ)) * max (deriv^[2] G s) 0 ^ (5 / 4 : ℝ))

theorem lintegral_convex_piece {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (hG0 : ∀ s, 0 ≤ G s)
    {a b m M : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hM : ∀ s ∈ Icc a b, m ≤ deriv^[2] G s ∧ deriv^[2] G s ≤ M) :
    ∫⁻ s in Icc a b, convexIntegrand G s ≤
      ENNReal.ofReal ((m / 4) ^ (-(1 / 4 : ℝ)) * M ^ (5 / 4 : ℝ) * (4 * (b - a) ^ (1 / 2 : ℝ))) := by
  obtain ⟨s₀, hs₀, hlow⟩ := convex_lower hG hG0 hab (fun s hs => (hM s hs).1)
  have hMpos : 0 < M := lt_of_lt_of_le hm ((hM a ⟨le_rfl, hab⟩).1.trans (hM a ⟨le_rfl, hab⟩).2)
  set K : ℝ := (m / 4) ^ (-(1 / 4 : ℝ)) * M ^ (5 / 4 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hsub : Icc a b ⊆ Icc (s₀ - (b - a)) (s₀ + (b - a)) := fun s hs =>
    ⟨by linarith [hs.1, hs₀.2], by linarith [hs.2, hs₀.1]⟩
  have hne : ∀ᵐ s ∂volume, s ≠ s₀ := by
    rw [ae_iff]; simp [measure_singleton]
  have hpt : ∀ᵐ s ∂(volume.restrict (Icc a b)),
      convexIntegrand G s ≤ ENNReal.ofReal K * ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs hss
    rw [← ENNReal.ofReal_mul hK0, convexIntegrand]
    apply ENNReal.ofReal_le_ofReal
    have hu : 0 < |s - s₀| := abs_pos.2 (sub_ne_zero.2 hss)
    have hq : 0 < m / 4 * (s - s₀) ^ 2 := by positivity
    have h1 : G s ^ (-(1 / 4 : ℝ)) ≤ (m / 4) ^ (-(1 / 4 : ℝ)) * |s - s₀| ^ (-(1 / 2 : ℝ)) := by
      have e : (m / 4 * (s - s₀) ^ 2) ^ (-(1 / 4 : ℝ)) =
          (m / 4) ^ (-(1 / 4 : ℝ)) * |s - s₀| ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← sq_abs (s - s₀),
          ← Real.rpow_two, ← Real.rpow_mul hu.le]
        norm_num
      rw [← e]
      exact Real.rpow_le_rpow_of_nonpos hq (hlow s hs) (by norm_num)
    have h2 : max (deriv^[2] G s) 0 ^ (5 / 4 : ℝ) ≤ M ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow (le_max_right _ _) (max_le (hM s hs).2 hMpos.le) (by norm_num)
    calc G s ^ (-(1 / 4 : ℝ)) * max (deriv^[2] G s) 0 ^ (5 / 4 : ℝ)
        ≤ ((m / 4) ^ (-(1 / 4 : ℝ)) * |s - s₀| ^ (-(1 / 2 : ℝ))) * M ^ (5 / 4 : ℝ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = K * |s - s₀| ^ (-(1 / 2 : ℝ)) := by rw [hK]; ring
  calc ∫⁻ s in Icc a b, convexIntegrand G s
      ≤ ∫⁻ s in Icc a b, ENNReal.ofReal K * ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal K * ∫⁻ s in Icc a b, ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K * ∫⁻ s in Icc (s₀ - (b - a)) (s₀ + (b - a)),
          ENNReal.ofReal (|s - s₀| ^ (-(1 / 2 : ℝ))) := by
        gcongr
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (4 * (b - a) ^ (1 / 2 : ℝ)) := by
        gcongr; exact lintegral_Icc_rpow_le s₀ (by linarith)
    _ = _ := by rw [← ENNReal.ofReal_mul hK0]

/-- The Vitali radius constant. -/
noncomputable def vitC (H : ℝ) : ℝ := 1 / (20 * (H ^ 2 + 1))

/-- The constant of the local estimate. -/
noncomputable def vitK (H : ℝ) : ℝ :=
  (1 / 8 : ℝ) ^ (-(1 / 4 : ℝ)) * (3 / 2 : ℝ) ^ (5 / 4 : ℝ) * 4 * (10 * vitC H) ^ (1 / 2 : ℝ) / vitC H

theorem vitC_pos (H : ℝ) : 0 < vitC H := by unfold vitC; positivity

/-- Local estimate on `[t - 5r, t + 5r]`, `r = c G''(t)²`. -/
theorem lintegral_local {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (hG0 : ∀ s, 0 ≤ G s) {H : ℝ}
    (hH0 : 0 ≤ H) (hH : ∀ s t, |deriv^[2] G s - deriv^[2] G t| ≤ H * Real.sqrt |s - t|)
    {t : ℝ} (ht : 0 < deriv^[2] G t) :
    ∫⁻ s in Icc (t - 5 * (vitC H * (deriv^[2] G t) ^ 2)) (t + 5 * (vitC H * (deriv^[2] G t) ^ 2)),
        convexIntegrand G s ≤ ENNReal.ofReal (vitK H * (vitC H * (deriv^[2] G t) ^ 2)) := by
  set A := deriv^[2] G t with hA
  set c := vitC H with hc
  have hc0 : 0 < c := vitC_pos H
  set r := c * A ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hsq : H * Real.sqrt (5 * c) ≤ 1 / 2 := by
    have h1 : H * Real.sqrt (5 * c) = Real.sqrt (H ^ 2 * (5 * c)) := by
      rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH0]
    have h2 : H ^ 2 * (5 * c) ≤ (1 / 2) ^ 2 := by
      rw [hc, vitC]; rw [div_eq_mul_inv]
      have : 0 < H ^ 2 + 1 := by positivity
      field_simp; nlinarith
    rw [h1]; exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by norm_num)])
  have hsqrt5r : Real.sqrt (5 * r) = Real.sqrt (5 * c) * A := by
    rw [hr, show 5 * (c * A ^ 2) = (5 * c) * A ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq ht.le]
  have hbd : ∀ s ∈ Icc (t - 5 * r) (t + 5 * r), A / 2 ≤ deriv^[2] G s ∧ deriv^[2] G s ≤ 3 * A / 2 := by
    intro s hs
    have hst : |s - t| ≤ 5 * r := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e1 : H * Real.sqrt |s - t| ≤ A / 2 := by
      calc H * Real.sqrt |s - t| ≤ H * Real.sqrt (5 * r) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst) hH0
        _ = (H * Real.sqrt (5 * c)) * A := by rw [hsqrt5r]; ring
        _ ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right hsq ht.le
        _ = A / 2 := by ring
    have := (abs_le.1 ((hH s t).trans e1))
    constructor <;> linarith [this.1, this.2]
  have key := lintegral_convex_piece hG hG0 (a := t - 5 * r) (b := t + 5 * r) (m := A / 2)
    (M := 3 * A / 2) (by linarith) (by linarith) hbd
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have e2 : t + 5 * r - (t - 5 * r) = (10 * c) * A ^ 2 := by rw [hr]; ring
  rw [e2, Real.mul_rpow (by positivity) (by positivity),
    show (A ^ 2 : ℝ) = A ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul ht.le,
    show A / 2 / 4 = (1 / 8) * A by ring, show 3 * A / 2 = (3 / 2) * A by ring,
    Real.mul_rpow (by norm_num) ht.le, Real.mul_rpow (by norm_num) ht.le]
  rw [vitK, ← hc, hr]
  have hA1 : A ^ (-(1 / 4 : ℝ)) * A ^ (5 / 4 : ℝ) * A ^ ((2 : ℝ) * (1 / 2)) = A ^ (2 : ℝ) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num
  rw [show (A ^ 2 : ℝ) = A ^ (2 : ℝ) by rw [Real.rpow_two]]
  field_simp
  rw [← hA1]; ring_nf

/-- Unit-interval estimate (R5) by the Vitali covering. -/
theorem lintegral_unit_le {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (hG0 : ∀ s, 0 ≤ G s) {H B : ℝ}
    (hH0 : 0 ≤ H) (hH : ∀ s t, |deriv^[2] G s - deriv^[2] G t| ≤ H * Real.sqrt |s - t|)
    (hB : ∀ s, |deriv^[2] G s| ≤ B) (a : ℝ) :
    ∫⁻ s in Icc a (a + 1), convexIntegrand G s ≤
      ENNReal.ofReal (vitK H / 2) * ENNReal.ofReal (1 + 2 * (vitC H * B ^ 2)) := by
  set c := vitC H
  have hc0 : 0 < c := vitC_pos H
  set ρ : ℝ → ℝ := fun t => c * (deriv^[2] G t) ^ 2 with hρ
  set P : Set ℝ := {t | t ∈ Icc a (a + 1) ∧ 0 < deriv^[2] G t} with hP
  have hρR : ∀ t ∈ P, ρ t ≤ c * B ^ 2 := by
    intro t _
    have : (deriv^[2] G t) ^ 2 ≤ B ^ 2 := by
      have := hB t
      exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    exact mul_le_mul_of_nonneg_left this hc0.le
  obtain ⟨u, huP, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    P id ρ (c * B ^ 2) hρR 5 (by norm_num)
  have hρpos : ∀ t ∈ P, 0 < ρ t := fun t ht => by simp only [hρ]; have := ht.2; positivity
  have hcount : u.Countable := by
    refine (hdisj.mono fun b => Metric.ball_subset_closedBall).countable_of_isOpen
      (fun _ _ => Metric.isOpen_ball) (fun b hb => ⟨b, Metric.mem_ball_self (hρpos b (huP hb))⟩)
  set U : Set ℝ := ⋃ b ∈ u, Metric.closedBall b (5 * ρ b) with hU
  have hUm : MeasurableSet U := MeasurableSet.biUnion hcount fun _ _ => measurableSet_closedBall
  -- the integrand vanishes off `P`
  have hzero : ∀ s, ¬ 0 < deriv^[2] G s → convexIntegrand G s = 0 := by
    intro s hs
    rw [convexIntegrand, max_eq_right (not_lt.1 hs), Real.zero_rpow (by norm_num), mul_zero,
      ENNReal.ofReal_zero]
  have step1 : ∫⁻ s in Icc a (a + 1), convexIntegrand G s ≤ ∫⁻ s in U, convexIntegrand G s := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator hUm]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Icc a (a + 1)
    · by_cases hpos : 0 < deriv^[2] G s
      · obtain ⟨b, hb, hsub⟩ := hcov s ⟨hs, hpos⟩
        have hsU : s ∈ U := mem_biUnion hb (hsub (Metric.mem_closedBall_self (hρpos s ⟨hs, hpos⟩).le))
        rw [indicator_of_mem hs, indicator_of_mem hsU]
      · rw [indicator_of_mem hs, hzero s hpos]; exact bot_le
    · rw [indicator_of_notMem hs]; exact bot_le
  have step2 : ∫⁻ s in U, convexIntegrand G s ≤
      ∑' b : u, ∫⁻ s in Metric.closedBall (b : ℝ) (5 * ρ b), convexIntegrand G s := by
    have := hcount.to_subtype
    rw [hU, biUnion_eq_iUnion]
    exact lintegral_iUnion_le _ _
  have step3 : ∀ b ∈ u, ∫⁻ s in Metric.closedBall b (5 * ρ b), convexIntegrand G s ≤
      ENNReal.ofReal (vitK H / 2) * volume (Metric.closedBall b (ρ b)) := by
    intro b hb
    rw [Real.closedBall_eq_Icc, Real.volume_closedBall, ← ENNReal.ofReal_mul (by
      unfold vitK; have := vitC_pos H; positivity)]
    refine (lintegral_local hG hG0 hH0 hH (huP hb).2).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp only [hρ]; ring
  have step4 : ∑' b : u, ENNReal.ofReal (vitK H / 2) * volume (Metric.closedBall (b : ℝ) (ρ b)) =
      ENNReal.ofReal (vitK H / 2) * volume (⋃ b ∈ u, Metric.closedBall b (ρ b)) := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact (measure_biUnion hcount hdisj fun _ _ => measurableSet_closedBall).symm
  have step5 : volume (⋃ b ∈ u, Metric.closedBall b (ρ b)) ≤
      ENNReal.ofReal (1 + 2 * (c * B ^ 2)) := by
    have hsub : (⋃ b ∈ u, Metric.closedBall b (ρ b)) ⊆ Icc (a - c * B ^ 2) (a + 1 + c * B ^ 2) := by
      refine iUnion₂_subset fun b hb => ?_
      rw [Real.closedBall_eq_Icc]
      have h1 := hρR b (huP hb); have h2 := (huP hb).1
      exact Icc_subset_Icc (by linarith [h2.1]) (by linarith [h2.2])
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]; apply ENNReal.ofReal_le_ofReal; linarith
  calc ∫⁻ s in Icc a (a + 1), convexIntegrand G s ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ ∑' b : u, ENNReal.ofReal (vitK H / 2) * volume (Metric.closedBall (b : ℝ) (ρ b)) :=
        ENNReal.tsum_le_tsum fun b => step3 b b.2
    _ = _ := step4
    _ ≤ _ := by gcongr


/-! ## R6: slices, weight comparability, line averaging -/
section R6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slice_hasDerivAt {g : E → ℝ} (hg : Differentiable ℝ g) (z e : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g (z + t • e)) (fderiv ℝ g (z + t • e) e) t := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add z
  exact (hg (z + t • e)).hasFDerivAt.comp_hasDerivAt t h1

theorem slice_contDiff {g : E → ℝ} (hg : ContDiff ℝ 2 g) (z e : E) :
    ContDiff ℝ 2 (fun t : ℝ => g (z + t • e)) :=
  hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem slice_deriv2 {g : E → ℝ} (hg : ContDiff ℝ 2 g) (z e : E) (t : ℝ) :
    deriv^[2] (fun t : ℝ => g (z + t • e)) t = iteratedFDeriv ℝ 2 g (z + t • e) ![e, e] := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ g) :=
    (ContDiff.fderiv_right (m := 1) hg (by norm_num)).differentiable (by norm_num)
  have hder : deriv (fun t : ℝ => g (z + t • e)) = fun t => fderiv ℝ g (z + t • e) e :=
    funext fun t => (slice_hasDerivAt hd1 z e t).deriv
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (z + t • e) e)
      (fderiv ℝ (fderiv ℝ g) (z + t • e) e e) t := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add z
    have hc := (hd2 (z + t • e)).hasFDerivAt.comp_hasDerivAt t h1
    exact hc.clm_apply (hasDerivAt_const t e) |>.congr_deriv (by simp)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  rw [hder, h2.deriv, iteratedFDeriv_two_apply]
  simp

theorem abs_iteratedFDeriv_two_apply_le (g : E → ℝ) (y e : E) :
    |iteratedFDeriv ℝ 2 g y ![e, e]| ≤ ‖iteratedFDeriv ℝ 2 g y‖ * ‖e‖ ^ 2 := by
  have := (iteratedFDeriv ℝ 2 g y).le_opNorm ![e, e]
  rw [← Real.norm_eq_abs]
  refine this.trans (le_of_eq ?_)
  congr 1
  simp [Fin.prod_univ_two, sq]

theorem slice_holder {g : E → ℝ} (hg : ContDiff ℝ 2 g) {Hc : ℝ≥0}
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) (z e : E) (s t : ℝ) :
    |deriv^[2] (fun t : ℝ => g (z + t • e)) s - deriv^[2] (fun t : ℝ => g (z + t • e)) t| ≤
      ((Hc : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ 2) * Real.sqrt |s - t| := by
  rw [slice_deriv2 hg, slice_deriv2 hg]
  have hdiff := (iteratedFDeriv ℝ 2 g (z + s • e) - iteratedFDeriv ℝ 2 g (z + t • e)).le_opNorm ![e, e]
  have hdist := hH.dist_le (z + s • e) (z + t • e)
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have hzz : z + s • e - (z + t • e) = (s - t) • e := by rw [sub_smul]; abel
  rw [hzz, norm_smul, Real.norm_eq_abs] at hdist
  have hprod : ∏ i : Fin 2, ‖(![e, e] : Fin 2 → E) i‖ = ‖e‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
  rw [hprod] at hdiff
  have hsq : (|s - t| * ‖e‖) ^ ((1 / 2 : ℝ≥0) : ℝ) = ‖e‖ ^ (1 / 2 : ℝ) * Real.sqrt |s - t| := by
    rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _), Real.sqrt_eq_rpow]
    push_cast; ring
  rw [hsq] at hdist
  rw [← Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ 2 g (z + s • e) ![e, e] - iteratedFDeriv ℝ 2 g (z + t • e) ![e, e]‖
      = ‖(iteratedFDeriv ℝ 2 g (z + s • e) - iteratedFDeriv ℝ 2 g (z + t • e)) ![e, e]‖ := rfl
    _ ≤ ‖iteratedFDeriv ℝ 2 g (z + s • e) - iteratedFDeriv ℝ 2 g (z + t • e)‖ * ‖e‖ ^ 2 := hdiff
    _ ≤ ((Hc : ℝ) * (‖e‖ ^ (1 / 2 : ℝ) * Real.sqrt |s - t|)) * ‖e‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdist (by positivity)
    _ = _ := by ring


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weight comparability from `‖∇w‖ ≤ C w`. -/
theorem weight_le_exp {w : E → ℝ} (hpos : ∀ y, 0 < w y) (hd : Differentiable ℝ w) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ w y‖ ≤ C * w y) (y y' : E) :
    w y ≤ Real.exp (C * ‖y - y'‖) * w y' := by
  have hlog : ∀ x, HasFDerivAt (fun x => Real.log (w x)) ((w x)⁻¹ • fderiv ℝ w x) x :=
    fun x => (hd x).hasFDerivAt.log (hpos x).ne'
  have hb : ∀ x ∈ (univ : Set E), ‖fderiv ℝ (fun x => Real.log (w x)) x‖ ≤ C := by
    intro x _
    rw [(hlog x).fderiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos x)]
    rw [inv_mul_le_iff₀ (hpos x)]; linarith [hC x]
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => (hlog x).differentiableAt) hb
    convex_univ (mem_univ y') (mem_univ y)
  rw [Real.norm_eq_abs] at key
  have h1 : Real.log (w y) ≤ C * ‖y - y'‖ + Real.log (w y') := by
    linarith [le_abs_self (Real.log (w y) - Real.log (w y'))]
  calc w y = Real.exp (Real.log (w y)) := (Real.exp_log (hpos y)).symm
    _ ≤ Real.exp (C * ‖y - y'‖ + Real.log (w y')) := Real.exp_le_exp.2 h1
    _ = Real.exp (C * ‖y - y'‖) * w y' := by rw [Real.exp_add, Real.exp_log (hpos y')]

/-- Per-interval weighted bound: if `W s ≤ κ W s'` on `[0,1]`, then
`∫_{[0,1]} W F ≤ κ (∫_{[0,1]} F) (∫_{[0,1]} W)`. -/
theorem lintegral_weighted_unit {W : ℝ → ℝ} (hW : ContinuousOn W (Icc 0 1)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hcomp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, W s ≤ κ * W s') (F : ℝ → ℝ≥0∞) :
    ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (W s) * F s ≤
      ENNReal.ofReal κ * (∫⁻ s in Icc (0 : ℝ) 1, F s) * ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (W s) := by
  set m := ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (W s) with hm
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hfin : m ≠ ⊤ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
    calc m ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal M :=
          setLIntegral_mono' measurableSet_Icc fun s hs =>
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs))
      _ = ENNReal.ofReal M := by rw [setLIntegral_const, hvol, mul_one]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (W s) ≤ ENNReal.ofReal κ * m := by
    intro s hs
    calc ENNReal.ofReal (W s) = ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (W s) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ s' in Icc (0 : ℝ) 1, ENNReal.ofReal κ * ENNReal.ofReal (W s') :=
          setLIntegral_mono' measurableSet_Icc fun s' hs' => by
            rw [← ENNReal.ofReal_mul hκ]; exact ENNReal.ofReal_le_ofReal (hcomp s hs s' hs')
      _ = ENNReal.ofReal κ * m := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (W s) * F s
      ≤ ∫⁻ s in Icc (0 : ℝ) 1, (ENNReal.ofReal κ * m) * F s :=
        setLIntegral_mono' measurableSet_Icc fun s hs => mul_le_mul_left (hpt s hs) _
    _ = (ENNReal.ofReal κ * m) * ∫⁻ s in Icc (0 : ℝ) 1, F s :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    _ = _ := by ring


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Averaging along a direction (translation invariance + Tonelli). -/
theorem lintegral_line_average (μ : Measure E) [μ.IsAddLeftInvariant] [SFinite μ] (e : E)
    {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, (∫⁻ t in Icc (0 : ℝ) 1, Φ (z + t • e)) ∂μ = ∫⁻ z, Φ z ∂μ := by
  have hm : Measurable (Function.uncurry fun (z : E) (t : ℝ) => Φ (z + t • e)) :=
    hΦ.comp (by fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [add_comm _ (_ • e), lintegral_add_left_eq_self (μ := μ) (fun z => Φ z)]
  rw [setLIntegral_const, Real.volume_Icc]; simp

/-- R6: the directional integrand `w · g^{-1/4} (∂_e²g)_+^{5/4}` has finite weighted integral, with an
explicit bound by `∫ w`. -/
theorem lintegral_weighted_direction (μ : Measure E) [μ.IsAddLeftInvariant] [SFinite μ]
    {w g : E → ℝ} (hwpos : ∀ y, 0 < w y) (hwd : Differentiable ℝ w) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ w y‖ ≤ C * w y) (hg : ContDiff ℝ 2 g) (hg0 : ∀ y, 0 ≤ g y) {B : ℝ}
    (hB : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ B) {Hc : ℝ≥0}
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) (e : E) :
    ∫⁻ z, ENNReal.ofReal (w z) * ENNReal.ofReal (g z ^ (-(1 / 4 : ℝ)) *
        max (iteratedFDeriv ℝ 2 g z ![e, e]) 0 ^ (5 / 4 : ℝ)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C * ‖e‖)) *
        (ENNReal.ofReal (vitK ((Hc : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ 2) / 2) *
          ENNReal.ofReal (1 + 2 * (vitC ((Hc : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ 2) *
            (B * ‖e‖ ^ 2) ^ 2))) *
        ∫⁻ z, ENNReal.ofReal (w z) ∂μ := by
  set H' : ℝ := (Hc : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ 2 with hH'
  set Ku : ℝ≥0∞ := ENNReal.ofReal (vitK H' / 2) *
    ENNReal.ofReal (1 + 2 * (vitC H' * (B * ‖e‖ ^ 2) ^ 2)) with hKu
  have hC0 : 0 ≤ C := by
    by_contra h
    have := (norm_nonneg _).trans (hC 0)
    nlinarith [hwpos 0]
  have hwc : Continuous w := hwd.continuous
  have hD2 : Continuous fun y => iteratedFDeriv ℝ 2 g y ![e, e] := by
    simp_rw [iteratedFDeriv_two_apply]
    have hff : Continuous (fderiv ℝ (fderiv ℝ g)) :=
      (ContDiff.fderiv_right (m := 1) hg (by norm_num)).continuous_fderiv (by norm_num)
    exact (hff.clm_apply continuous_const).clm_apply continuous_const
  set Φ : E → ℝ≥0∞ := fun z => ENNReal.ofReal (w z) * ENNReal.ofReal (g z ^ (-(1 / 4 : ℝ)) *
      max (iteratedFDeriv ℝ 2 g z ![e, e]) 0 ^ (5 / 4 : ℝ)) with hΦ
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun z => g z ^ (-(1 / 4 : ℝ)) :=
      hg.continuous.measurable.pow_const _
    have h2 : Measurable fun z => max (iteratedFDeriv ℝ 2 g z ![e, e]) 0 ^ (5 / 4 : ℝ) :=
      (hD2.max continuous_const).measurable.pow_const _
    exact hwc.measurable.ennreal_ofReal.mul (h1.mul h2).ennreal_ofReal
  have hwm : Measurable fun z => ENNReal.ofReal (w z) := hwc.measurable.ennreal_ofReal
  -- per-line bound
  have hline : ∀ z, ∫⁻ t in Icc (0 : ℝ) 1, Φ (z + t • e) ≤
      ENNReal.ofReal (Real.exp (C * ‖e‖)) * Ku *
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w (z + t • e)) := by
    intro z
    set G : ℝ → ℝ := fun t => g (z + t • e)
    have hGc : ContDiff ℝ 2 G := slice_contDiff hg z e
    have hG0 : ∀ t, 0 ≤ G t := fun t => hg0 _
    have hGH : ∀ s t, |deriv^[2] G s - deriv^[2] G t| ≤ H' * Real.sqrt |s - t| :=
      slice_holder hg hH z e
    have hGB : ∀ s, |deriv^[2] G s| ≤ B * ‖e‖ ^ 2 := by
      intro s
      rw [slice_deriv2 hg]
      exact (abs_iteratedFDeriv_two_apply_le g _ e).trans
        (mul_le_mul_of_nonneg_right (hB _) (by positivity))
    have hunit := lintegral_unit_le hGc hG0 (by positivity) hGH hGB 0
    rw [zero_add] at hunit
    have heq : ∀ t, Φ (z + t • e) = ENNReal.ofReal (w (z + t • e)) * convexIntegrand G t := by
      intro t
      simp only [hΦ, convexIntegrand, G, slice_deriv2 hg]
    have hcomp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        w (z + s • e) ≤ Real.exp (C * ‖e‖) * w (z + s' • e) := by
      intro s hs s' hs'
      refine (weight_le_exp hwpos hwd hC _ _).trans (mul_le_mul_of_nonneg_right ?_ (hwpos _).le)
      apply Real.exp_le_exp.2
      have : z + s • e - (z + s' • e) = (s - s') • e := by rw [sub_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs]
      have hss : |s - s'| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hss (norm_nonneg e)).trans (by rw [one_mul])) hC0
    have hW : ContinuousOn (fun t : ℝ => w (z + t • e)) (Icc 0 1) :=
      (hwc.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    simp_rw [heq]
    calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w (z + t • e)) * convexIntegrand G t
        ≤ ENNReal.ofReal (Real.exp (C * ‖e‖)) * (∫⁻ t in Icc (0 : ℝ) 1, convexIntegrand G t) *
            ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w (z + t • e)) :=
          lintegral_weighted_unit hW (Real.exp_pos _).le hcomp _
      _ ≤ _ := by gcongr
  calc ∫⁻ z, Φ z ∂μ = ∫⁻ z, (∫⁻ t in Icc (0 : ℝ) 1, Φ (z + t • e)) ∂μ :=
        (lintegral_line_average μ e hΦm).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (C * ‖e‖)) * Ku *
          (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w (z + t • e))) ∂μ := lintegral_mono hline
    _ = ENNReal.ofReal (Real.exp (C * ‖e‖)) * Ku *
          ∫⁻ z, (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w (z + t • e))) ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    _ = _ := by rw [lintegral_line_average μ e hwm]

end R6


/-! ## R4: pointwise dichotomy -/
section R4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
open scoped BigOperators

/-- Operator-norm bound of a bilinear form by its values on a spanning family with coefficient
functionals bounded by the norm. -/
theorem bilin_norm_le_sum (e : ι → E) (c : E → ι → ℝ) (hrep : ∀ u, u = ∑ i, c u i • e i)
    (hc : ∀ u i, |c u i| ≤ ‖u‖) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖B‖ ≤ ∑ i, ∑ j, |B (e i) (e j)| := by
  have hS : 0 ≤ ∑ i, ∑ j, |B (e i) (e j)| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hS (norm_nonneg u)) fun v => ?_
  have hexp : B u v = ∑ i, ∑ j, c u i * c v j * B (e i) (e j) := by
    conv_lhs => rw [hrep u, hrep v]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, Real.norm_eq_abs]
  calc |∑ i, ∑ j, c u i * c v j * B (e i) (e j)|
      ≤ ∑ i, ∑ j, |c u i * c v j * B (e i) (e j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, ‖u‖ * ‖v‖ * |B (e i) (e j)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hc u i) (hc v j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = ∑ i, ∑ j, |B (e i) (e j)| * ‖u‖ * ‖v‖ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
    _ = (∑ i, ∑ j, |B (e i) (e j)|) * ‖u‖ * ‖v‖ := by
        simp only [Finset.sum_mul]

/-- The dichotomy constant. -/
noncomputable def dichoδ (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) ^ 2 + 1))

theorem dichoδ_pos (n : ℕ) : 0 < dichoδ n := by unfold dichoδ; positivity

/-- Pointwise dichotomy: a strongly concave direction `e i ± e j`, or a strongly convex
coordinate direction. -/
theorem bilin_dichotomy (e : ι → E) (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v, B u v = B v u)
    (hP : ‖B‖ ≤ ∑ i, ∑ j, |B (e i) (e j)|) (hA : 0 < ‖B‖) :
    (∃ i j, B (e i + e j) (e i + e j) < -(dichoδ (Fintype.card ι) * ‖B‖) ∨
        B (e i - e j) (e i - e j) < -(dichoδ (Fintype.card ι) * ‖B‖)) ∨
      ∃ i, dichoδ (Fintype.card ι) * ‖B‖ < B (e i) (e i) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  set δ := dichoδ (Fintype.card ι)
  set A := ‖B‖
  have hδ : 0 < δ := dichoδ_pos _
  have hpair : ∀ i j, |B (e i) (e j)| ≤ 3 / 2 * δ * A := by
    intro i j
    obtain ⟨hp, hm⟩ := h1 i j
    have ep : B (e i + e j) (e i + e j) = B (e i) (e i) + 2 * B (e i) (e j) + B (e j) (e j) := by
      simp only [map_add, ContinuousLinearMap.add_apply]; rw [hsym (e j) (e i)]; ring
    have em : B (e i - e j) (e i - e j) = B (e i) (e i) - 2 * B (e i) (e j) + B (e j) (e j) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; rw [hsym (e j) (e i)]; ring
    have hi := h2 i; have hj := h2 j
    rw [abs_le]; constructor <;> nlinarith
  have hcard : (∑ i : ι, ∑ j : ι, |B (e i) (e j)|) ≤ (Fintype.card ι : ℝ) ^ 2 * (3 / 2 * δ * A) := by
    calc (∑ i : ι, ∑ j : ι, |B (e i) (e j)|) ≤ ∑ i : ι, ∑ j : ι, (3 / 2 * δ * A) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = (Fintype.card ι : ℝ) ^ 2 * (3 / 2 * δ * A) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  have hlt : (Fintype.card ι : ℝ) ^ 2 * (3 / 2 * δ) < 1 := by
    simp only [δ, dichoδ]
    have : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 + 1 := by positivity
    rw [show (Fintype.card ι : ℝ) ^ 2 * (3 / 2 * (1 / (4 * ((Fintype.card ι : ℝ) ^ 2 + 1)))) =
      3 * (Fintype.card ι : ℝ) ^ 2 / (8 * ((Fintype.card ι : ℝ) ^ 2 + 1)) by field_simp; ring]
    rw [div_lt_one (by positivity)]; nlinarith
  have := hP.trans hcard
  nlinarith


/-- Concave direction ⇒ pointwise lower bound for `g`. -/
theorem concave_point {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hg0 : ∀ y, 0 ≤ g y) {Hc : ℝ≥0}
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) (z u : E) (hu : ‖u‖ ≤ 2) {m : ℝ}
    (hm : 0 < m) (hq : iteratedFDeriv ℝ 2 g z ![u, u] ≤ -m) :
    m ^ 5 / (64 * (8 * (Hc : ℝ) + 1) ^ 4) ≤ g z := by
  set G : ℝ → ℝ := fun t => g (z + t • u)
  set H' : ℝ := (Hc : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hH'le : H' ≤ 8 * (Hc : ℝ) := by
    have h1 : ‖u‖ ^ (1 / 2 : ℝ) ≤ 2 := by
      calc ‖u‖ ^ (1 / 2 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hu (by norm_num)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h2 : ‖u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u]
    have hc0 : (0 : ℝ) ≤ Hc := Hc.2
    calc H' = (Hc : ℝ) * (‖u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2) := by ring
      _ ≤ (Hc : ℝ) * (2 * 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by norm_num)) hc0
      _ = 8 * (Hc : ℝ) := by ring
  set K : ℝ := 8 * (Hc : ℝ) + 1
  have hK : 0 < K := by positivity
  set r : ℝ := (m / (2 * K)) ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have hG0' : deriv^[2] G 0 = iteratedFDeriv ℝ 2 g z ![u, u] := by
    rw [slice_deriv2 hg]; simp
  have hbd : ∀ t ∈ Icc (0 - r) (0 + r), deriv^[2] G t ≤ -(m / 2) := by
    intro t ht
    have habs : |t| ≤ r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsq : Real.sqrt |t - 0| ≤ m / (2 * K) := by
      rw [sub_zero]
      calc Real.sqrt |t| ≤ Real.sqrt r := Real.sqrt_le_sqrt habs
        _ = m / (2 * K) := Real.sqrt_sq (by positivity)
    have hhol := slice_holder hg hH z u t 0
    have h3 : H' * Real.sqrt |t - 0| ≤ m / 2 := by
      calc H' * Real.sqrt |t - 0| ≤ (8 * (Hc : ℝ)) * (m / (2 * K)) :=
            mul_le_mul hH'le hsq (Real.sqrt_nonneg _) (by positivity)
        _ ≤ K * (m / (2 * K)) :=
            mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (by positivity)
        _ = m / 2 := by field_simp
    have := (abs_le.1 (hhol.trans h3)).2
    rw [hG0'] at this
    linarith
  have key := concave_lower (slice_contDiff hg z u) (fun t => hg0 _) hr hbd
  rw [zero_smul, add_zero] at key
  refine le_trans (le_of_eq ?_) key
  simp only [r]; field_simp; ring

/-- The R4 constant. -/
noncomputable def dichoK (Hc : ℝ) (n : ℕ) : ℝ :=
  (dichoδ n ^ 5 / (64 * (8 * Hc + 1) ^ 4)) ^ (-(1 / 4 : ℝ))
/-- R4 pointwise bound: `g^{-1/4}‖D²g‖^{5/4} ≤ K + δ^{-5/4} Σ_i g^{-1/4} (∂²_{e_i} g)_+^{5/4}`. -/
theorem pointwise_hess_bound (e : ι → E) (c : E → ι → ℝ) (hrep : ∀ u, u = ∑ i, c u i • e i)
    (hc : ∀ u i, |c u i| ≤ ‖u‖) (he : ∀ i, ‖e i‖ ≤ 1) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ y, 0 ≤ g y) {Hc : ℝ≥0} (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) (z : E)
    (hz : 0 < g z) :
    g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ) ≤
      dichoK Hc (Fintype.card ι) + dichoδ (Fintype.card ι) ^ (-(5 / 4 : ℝ)) *
        ∑ i, g z ^ (-(1 / 4 : ℝ)) * max (iteratedFDeriv ℝ 2 g z ![e i, e i]) 0 ^ (5 / 4 : ℝ) := by
  set n := Fintype.card ι
  set δ := dichoδ n
  have hδ : 0 < δ := dichoδ_pos n
  set B := fderiv ℝ (fderiv ℝ g) z with hBdef
  have hnorm : ‖iteratedFDeriv ℝ 2 g z‖ = ‖B‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have happ : ∀ u v, iteratedFDeriv ℝ 2 g z ![u, v] = B u v := by
    intro u v; rw [iteratedFDeriv_two_apply]; simp [B]
  have hsym : ∀ u v, B u v = B v u := fun u v =>
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)) u v
  have hS0 : 0 ≤ ∑ i, g z ^ (-(1 / 4 : ℝ)) * max (iteratedFDeriv ℝ 2 g z ![e i, e i]) 0 ^ (5 / 4 : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ dichoK Hc n := by unfold dichoK; positivity
  have hRHS0 : 0 ≤ dichoK Hc n + δ ^ (-(5 / 4 : ℝ)) *
      ∑ i, g z ^ (-(1 / 4 : ℝ)) * max (iteratedFDeriv ℝ 2 g z ![e i, e i]) 0 ^ (5 / 4 : ℝ) := by
    positivity
  rw [hnorm]
  set A := ‖B‖ with hA
  rcases (norm_nonneg B).eq_or_lt with hA0 | hApos
  · have hA0' : A = 0 := by rw [hA]; exact hA0.symm
    rw [hA0', Real.zero_rpow (by norm_num), mul_zero]; exact hRHS0
  have hgpos : 0 < g z ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hz _
  have hA' : 0 < A := by rw [hA]; exact hApos
  rcases bilin_dichotomy e B hsym (bilin_norm_le_sum e c hrep hc B) hApos with
    ⟨i, j, hij⟩ | ⟨i, hi⟩
  · -- concave direction
    have hcase : ∃ u : E, ‖u‖ ≤ 2 ∧ B u u < -(δ * A) := by
      rcases hij with h | h
      · exact ⟨e i + e j, (norm_add_le _ _).trans (by linarith [he i, he j]), h⟩
      · exact ⟨e i - e j, (norm_sub_le _ _).trans (by linarith [he i, he j]), h⟩
    obtain ⟨u, hu, hBu⟩ := hcase
    have hlow := concave_point hg hg0 hH z u hu (m := δ * A) (mul_pos hδ hA')
      (by rw [happ]; exact hBu.le)
    set κ := δ ^ 5 / (64 * (8 * (Hc : ℝ) + 1) ^ 4) with hκ
    have hκ0 : 0 < κ := by positivity
    have hlow' : κ * A ^ 5 ≤ g z := by
      refine le_trans (le_of_eq ?_) hlow; rw [hκ]; ring
    have hpos5 : 0 < κ * A ^ 5 := mul_pos hκ0 (pow_pos hA' 5)
    have h1 : g z ^ (-(1 / 4 : ℝ)) ≤ (κ * A ^ 5) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos5 hlow' (by norm_num)
    have h2 : (κ * A ^ 5) ^ (-(1 / 4 : ℝ)) * A ^ (5 / 4 : ℝ) = dichoK Hc n := by
      rw [Real.mul_rpow hκ0.le (pow_pos hA' 5).le, show (A ^ 5 : ℝ) = A ^ (5 : ℝ) by norm_cast,
        ← Real.rpow_mul hA'.le, mul_assoc, ← Real.rpow_add hA']
      norm_num [dichoK, hκ, δ]
    calc g z ^ (-(1 / 4 : ℝ)) * A ^ (5 / 4 : ℝ)
        ≤ (κ * A ^ 5) ^ (-(1 / 4 : ℝ)) * A ^ (5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = dichoK Hc n := h2
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · -- convex coordinate direction
    set q := B (e i) (e i)
    have hq : 0 < q := lt_trans (by positivity) hi
    have hAq : A ≤ q / δ := by rw [le_div_iff₀ hδ]; linarith
    have h1 : A ^ (5 / 4 : ℝ) ≤ δ ^ (-(5 / 4 : ℝ)) * q ^ (5 / 4 : ℝ) := by
      calc A ^ (5 / 4 : ℝ) ≤ (q / δ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow hA'.le hAq (by norm_num)
        _ = δ ^ (-(5 / 4 : ℝ)) * q ^ (5 / 4 : ℝ) := by
          rw [Real.div_rpow hq.le hδ.le, Real.rpow_neg hδ.le]; ring
    have hterm : g z ^ (-(1 / 4 : ℝ)) * q ^ (5 / 4 : ℝ) ≤
        ∑ i, g z ^ (-(1 / 4 : ℝ)) * max (iteratedFDeriv ℝ 2 g z ![e i, e i]) 0 ^ (5 / 4 : ℝ) := by
      have hqi : g z ^ (-(1 / 4 : ℝ)) * q ^ (5 / 4 : ℝ) =
          g z ^ (-(1 / 4 : ℝ)) * max (iteratedFDeriv ℝ 2 g z ![e i, e i]) 0 ^ (5 / 4 : ℝ) := by
        rw [happ, max_eq_left hq.le]
      rw [hqi]
      exact Finset.single_le_sum (f := fun i => g z ^ (-(1 / 4 : ℝ)) *
        max (iteratedFDeriv ℝ 2 g z ![e i, e i]) 0 ^ (5 / 4 : ℝ))
        (fun i _ => by positivity) (Finset.mem_univ i)
    calc g z ^ (-(1 / 4 : ℝ)) * A ^ (5 / 4 : ℝ)
        ≤ g z ^ (-(1 / 4 : ℝ)) * (δ ^ (-(5 / 4 : ℝ)) * q ^ (5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hgpos.le
      _ = δ ^ (-(5 / 4 : ℝ)) * (g z ^ (-(1 / 4 : ℝ)) * q ^ (5 / 4 : ℝ)) := by ring
      _ ≤ δ ^ (-(5 / 4 : ℝ)) * ∑ i, g z ^ (-(1 / 4 : ℝ)) *
            max (iteratedFDeriv ℝ 2 g z ![e i, e i]) 0 ^ (5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
      _ ≤ _ := le_add_of_nonneg_left hK0

end R4


/-! ## R4 on phase space: coordinate family and the integral bound -/
section PhaseR4

variable {d : ℕ}

/-- Coordinate vectors of `Phase d`. -/
noncomputable def phaseE (d : ℕ) : Fin d ⊕ Fin d → Phase d
  | Sum.inl j => (EuclideanSpace.single j 1, 0)
  | Sum.inr j => (0, EuclideanSpace.single j 1)

/-- Coordinates of a phase. -/
noncomputable def phaseC (d : ℕ) (u : Phase d) : Fin d ⊕ Fin d → ℝ
  | Sum.inl j => u.1 j
  | Sum.inr j => u.2 j

theorem phase_rep (u : Phase d) : u = ∑ i, phaseC d u i • phaseE d i := by
  rw [Fintype.sum_sum_type]
  simp only [phaseC, phaseE]
  ext j
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero,
      Prod.fst_sum]
    have := congrArg (fun x : Pos d => x j) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u.1)
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add,
      Prod.snd_sum]
    have := congrArg (fun x : Pos d => x j) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u.2)
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm

theorem phase_coeff_le (u : Phase d) (i : Fin d ⊕ Fin d) : |phaseC d u i| ≤ ‖u‖ := by
  cases i with
  | inl j =>
    simp only [phaseC]
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le u.1 j).trans (norm_fst_le u)
  | inr j =>
    simp only [phaseC]
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le u.2 j).trans (norm_snd_le u)

theorem phase_e_norm (i : Fin d ⊕ Fin d) : ‖phaseE d i‖ ≤ 1 := by
  cases i with
  | inl j => simp [phaseE, Prod.norm_def]
  | inr j => simp [phaseE, Prod.norm_def]

theorem measurable_dirIntegrand {g : Phase d → ℝ} (hg : ContDiff ℝ 2 g) (e : Phase d) :
    Measurable fun z => ENNReal.ofReal (g z ^ (-(1 / 4 : ℝ)) *
      max (iteratedFDeriv ℝ 2 g z ![e, e]) 0 ^ (5 / 4 : ℝ)) := by
  have hD2 : Continuous fun y => iteratedFDeriv ℝ 2 g y ![e, e] := by
    simp_rw [iteratedFDeriv_two_apply]
    have hff : Continuous (fderiv ℝ (fderiv ℝ g)) :=
      (ContDiff.fderiv_right (m := 1) hg (by norm_num)).continuous_fderiv (by norm_num)
    exact (hff.clm_apply continuous_const).clm_apply continuous_const
  exact ((hg.continuous.measurable.pow_const _).mul
    ((hD2.max continuous_const).measurable.pow_const _)).ennreal_ofReal

/-- R4–R6 target (interface agreed with D's R3b). -/
theorem hess_weighted_finite {w g : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hg0 : ∀ z, 0 ≤ g z)
    (hg : IsCb2Half d g) :
    ∫⁻ z in {z | 0 < g z}, ENNReal.ofReal (w z * g z ^ (-(1 / 4 : ℝ)) *
      ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) < ⊤ := by
  obtain ⟨hgC, ⟨B, hB⟩, Hc, hH⟩ := hg
  obtain ⟨hpos, hwC, ⟨C, hC⟩, -⟩ := id hw
  have hC' : ∀ y, ‖fderiv ℝ w y‖ ≤ C * w y := fun y =>
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC y)
  have hwint : ∫⁻ z, ENNReal.ofReal (w z) < ⊤ :=
    (integrable_weight hw).lintegral_lt_top
  set ι := Fin d ⊕ Fin d
  set δ' : ℝ := dichoδ (Fintype.card ι) ^ (-(5 / 4 : ℝ))
  set K : ℝ := dichoK Hc (Fintype.card ι)
  set Y : ι → Phase d → ℝ≥0∞ := fun i z => ENNReal.ofReal (w z) * ENNReal.ofReal (g z ^ (-(1 / 4 : ℝ)) *
      max (iteratedFDeriv ℝ 2 g z ![phaseE d i, phaseE d i]) 0 ^ (5 / 4 : ℝ))
  have hwm : Measurable fun z => ENNReal.ofReal (w z) := hwC.continuous.measurable.ennreal_ofReal
  have hYm : ∀ i, Measurable (Y i) := fun i => hwm.mul (measurable_dirIntegrand hgC _)
  have hpt : ∀ z ∈ {z | 0 < g z}, ENNReal.ofReal (w z * g z ^ (-(1 / 4 : ℝ)) *
      ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) ≤
        ENNReal.ofReal K * ENNReal.ofReal (w z) + ENNReal.ofReal δ' * ∑ i, Y i z := by
    intro z hz
    have hb := pointwise_hess_bound (phaseE d) (phaseC d) phase_rep phase_coeff_le phase_e_norm
      hgC hg0 hH z hz
    have hw0 := (hpos z).le
    have hS : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ g z ^ (-(1 / 4 : ℝ)) *
        max (iteratedFDeriv ℝ 2 g z ![phaseE d i, phaseE d i]) 0 ^ (5 / 4 : ℝ) :=
      fun i _ => mul_nonneg (Real.rpow_nonneg (hg0 z) _) (Real.rpow_nonneg (le_max_right _ _) _)
    calc ENNReal.ofReal (w z * g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))
        ≤ ENNReal.ofReal (w z * (K + δ' * ∑ i, g z ^ (-(1 / 4 : ℝ)) *
            max (iteratedFDeriv ℝ 2 g z ![phaseE d i, phaseE d i]) 0 ^ (5 / 4 : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hw0
      _ = ENNReal.ofReal K * ENNReal.ofReal (w z) + ENNReal.ofReal δ' * ∑ i, Y i z := by
          have hK0 : 0 ≤ K := by simp only [K, dichoK]; exact Real.rpow_nonneg (by
            have := dichoδ_pos (Fintype.card ι); positivity) _
          have hδ0 : 0 ≤ δ' := Real.rpow_nonneg (dichoδ_pos _).le _
          have hsum0 : 0 ≤ ∑ i, g z ^ (-(1 / 4 : ℝ)) *
              max (iteratedFDeriv ℝ 2 g z ![phaseE d i, phaseE d i]) 0 ^ (5 / 4 : ℝ) :=
            Finset.sum_nonneg hS
          rw [mul_add, ENNReal.ofReal_add (mul_nonneg hw0 hK0)
              (mul_nonneg hw0 (mul_nonneg hδ0 hsum0)), Finset.mul_sum,
            Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
              mul_nonneg hw0 (mul_nonneg hδ0 (hS i (Finset.mem_univ i)))), Finset.mul_sum]
          congr 1
          · rw [ENNReal.ofReal_mul hw0]; ring
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Y]
            rw [show w z * (δ' * (g z ^ (-(1 / 4 : ℝ)) *
                max (iteratedFDeriv ℝ 2 g z ![phaseE d i, phaseE d i]) 0 ^ (5 / 4 : ℝ))) =
                δ' * (w z * (g z ^ (-(1 / 4 : ℝ)) *
                max (iteratedFDeriv ℝ 2 g z ![phaseE d i, phaseE d i]) 0 ^ (5 / 4 : ℝ))) by ring,
              ENNReal.ofReal_mul hδ0, ENNReal.ofReal_mul hw0]
  have hYfin : ∀ i, ∫⁻ z, Y i z < ⊤ := by
    intro i
    rw [Measure.volume_eq_prod]
    refine lt_of_le_of_lt (lintegral_weighted_direction ((volume : Measure (Pos d)).prod volume) hpos
      (hwC.differentiable (by norm_num)) hC' hgC hg0 (fun y => (hB y).2.2) hH (phaseE d i)) ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) hwint
  calc ∫⁻ z in {z | 0 < g z}, ENNReal.ofReal (w z * g z ^ (-(1 / 4 : ℝ)) *
        ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))
      ≤ ∫⁻ z in {z | 0 < g z}, (ENNReal.ofReal K * ENNReal.ofReal (w z) +
          ENNReal.ofReal δ' * ∑ i, Y i z) :=
        setLIntegral_mono' (isOpen_lt continuous_const hgC.continuous).measurableSet hpt
    _ ≤ ∫⁻ z, (ENNReal.ofReal K * ENNReal.ofReal (w z) + ENNReal.ofReal δ' * ∑ i, Y i z) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal K * (∫⁻ z, ENNReal.ofReal (w z)) + ENNReal.ofReal δ' * ∑ i, ∫⁻ z, Y i z := by
        rw [lintegral_add_left (hwm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ => hYm i]
    _ < ⊤ := by
        apply ENNReal.add_lt_top.2
        constructor
        · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwint
        · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun i _ => hYfin i)

end PhaseR4

end KineticRiesz.Impl.LaneC.EasyAux
