module

public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import KineticRiesz.Impl.LaneI.X7gIC3Fub
public import KineticRiesz.Frozen.Shared.rieszPotential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Group.Prod

/-!
# X7g IC.3a, items 1-4 of `serreStress_props` (source l.8935-8968)

Positive semidefiniteness, support in the convex hull, integrability of the entries and the trace identity
`int tr S = s * (1/2) iint g_s(x-x') rho(x) rho(x')`, for a continuous compactly supported `rho >= 0` and `0 < s < d`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Stress1

open MeasureTheory Set Metric KineticRiesz KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Aux KineticRiesz.Impl.LaneI.X7gIC3Fub

variable {d : ℕ}

/-- The kernel entry `y_k y_l / |y|^(s+2)`. -/
noncomputable def ker (s : ℝ) (k l : Fin d) (y : Pos d) : ℝ := y k * y l / ‖y‖ ^ (s + 2)

theorem measurable_coord (k : Fin d) : Measurable fun y : Pos d => y k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable

theorem measurable_ker (s : ℝ) (k l : Fin d) : Measurable (ker (d := d) s k l) := by
  unfold ker
  exact ((measurable_coord k).mul (measurable_coord l)).div (measurable_norm.pow_const _)

theorem ker_symm (s : ℝ) (k l : Fin d) (y : Pos d) : ker s k l y = ker s l k y := by
  unfold ker
  rw [mul_comm (y k)]

theorem abs_ker_le {s : ℝ} (hs : 0 < s) (k l : Fin d) (y : Pos d) :
    |ker s k l y| ≤ ‖y‖ ^ (-s) := kernel_entry_le hs y k l

theorem sum_ker_diag {s : ℝ} (hs : 0 < s) (y : Pos d) : ∑ k, ker s k k y = ‖y‖ ^ (-s) := by
  by_cases hy : y = 0
  · subst hy
    simp [ker, Real.zero_rpow (neg_ne_zero.2 hs.ne')]
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : ∑ k, ker s k k y = (∑ k, y k * y k) / ‖y‖ ^ (s + 2) := by
      unfold ker
      rw [Finset.sum_div]
    have h2 : ∑ k, y k * y k = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [h1, h2]
    have hp : 0 < ‖y‖ ^ (s + 2) := Real.rpow_pos_of_pos hn _
    rw [div_eq_iff hp.ne', ← Real.rpow_add hn]
    have : (-s + (s + 2)) = (2 : ℝ) := by ring
    rw [this]
    norm_num

theorem hd1_of {s : ℝ} (hs : 0 < s) (hsd : s < d) : 1 ≤ d := by
  have : (0 : ℝ) < d := hs.trans hsd
  exact_mod_cast this

/-- The `(u,y)`-integral of the `(k,l)` stress integrand at `x`. -/
noncomputable def Iint (s : ℝ) (ρ : Pos d → ℝ) (x : Pos d) (k l : Fin d) : ℝ :=
  ∫ q : ℝ × Pos d, ker s k l q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2)) ∂(UI.prod volume)

/-- Entry formula: `S_kl(x) = 1/2 int_{(u,y)} y_k y_l / |y|^(s+2) rho rho`. -/
theorem entry_eq {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (x : Pos d) (k l : Fin d) :
    serreStress s ρ x k l = (1 / 2 : ℝ) * Iint s ρ x k l := by
  have hint := integrable_fixed (hd1_of hs hsd) hsd hρ hρc (measurable_ker s k l)
    (fun y => abs_ker_le hs k l y) x
  have h := integral_prod _ hint
  simp only [serreStress, Matrix.of_apply, Iint]
  rw [h]
  rfl

theorem integrable_fixed' {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (x : Pos d) (k l : Fin d) :
    Integrable (fun q : ℝ × Pos d =>
      ker s k l q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))) (UI.prod volume) :=
  integrable_fixed (hd1_of hs hsd) hsd hρ hρc (measurable_ker s k l)
    (fun y => abs_ker_le hs k l y) x

theorem entry_symm {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (x : Pos d) (k l : Fin d) :
    serreStress s ρ x l k = serreStress s ρ x k l := by
  rw [entry_eq hs hsd hρ hρc, entry_eq hs hsd hρ hρc]
  unfold Iint
  congr 2
  ext q
  rw [ker_symm]

theorem quad_form (s : ℝ) (c : Fin d → ℝ) (y : Pos d) (W : ℝ) :
    ∑ k, ∑ l, (c k * c l) * (ker s k l y * W) = ((∑ k, c k * y k) ^ 2 / ‖y‖ ^ (s + 2)) * W := by
  rw [sq, Finset.sum_mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold ker
  ring

/-- Item 1: `S(x)` is positive semidefinite. -/
theorem posSemidef {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (x : Pos d) :
    (serreStress s ρ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext (fun k l => ?_), fun c => ?_⟩
  · rw [star_trivial]
    exact entry_symm hs hsd hρ hρc x k l
  · have hI := integrable_fixed' hs hsd hρ hρc x
    have e1 : ∫ q : ℝ × Pos d, ∑ k, ∑ l, (c k * c l) *
        (ker s k l q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))) ∂(UI.prod volume) =
        ∑ k, ∑ l, (c k * c l) * Iint s ρ x k l := by
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _
        (fun l _ => (hI k l).const_mul _))]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_finsetSum _ (fun l _ => (hI k l).const_mul _)]
      exact Finset.sum_congr rfl (fun l _ => integral_const_mul _ _)
    have key : star c ⬝ᵥ (serreStress s ρ x).mulVec c =
        (1 / 2 : ℝ) * ∫ q : ℝ × Pos d, ∑ k, ∑ l, (c k * c l) *
          (ker s k l q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))) ∂(UI.prod volume) := by
      rw [e1]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
        entry_eq hs hsd hρ hρc x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    rw [key]
    refine mul_nonneg (by norm_num) (integral_nonneg (fun q => ?_))
    simp only [Pi.zero_apply]
    rw [quad_form]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (hρ0 _) (hρ0 _))

/-- Item 2: `S(x) = 0` outside the convex hull of `{rho != 0}`. -/
theorem support_zero {s : ℝ} {ρ : Pos d → ℝ} (x : Pos d)
    (hx : x ∉ convexHull ℝ (Function.support ρ)) : serreStress s ρ x = 0 := by
  ext k l
  simp only [serreStress, Matrix.of_apply, Matrix.zero_apply]
  have h : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ y : Pos d,
      (y k * y l / ‖y‖ ^ (s + 2)) * (ρ (x + (1 - u) • y) * ρ (x - u • y)) = 0 := by
    intro u hu y
    by_contra hne
    have h0 : ρ (x + (1 - u) • y) * ρ (x - u • y) ≠ 0 := right_ne_zero_of_mul hne
    have h1 : ρ (x + (1 - u) • y) ≠ 0 := left_ne_zero_of_mul h0
    have h2 : ρ (x - u • y) ≠ 0 := right_ne_zero_of_mul h0
    apply hx
    have hx' : x = u • (x + (1 - u) • y) + (1 - u) • (x - u • y) := by module
    rw [hx']
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h2)
      hu.1.le (sub_nonneg.2 hu.2) (by ring)
  have h' : ∀ u ∈ Ioc (0 : ℝ) 1, ∫ y : Pos d,
      (y k * y l / ‖y‖ ^ (s + 2)) * (ρ (x + (1 - u) • y) * ρ (x - u • y)) = 0 := by
    intro u hu
    simp only [h u hu, integral_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc h']
  simp

/-- Item 3: every entry of `S` is integrable. -/
theorem entry_integrable {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (k l : Fin d) :
    Integrable (fun x => serreStress s ρ x k l) := by
  have h := (integrable_triple (hd1_of hs hsd) hsd hρ hρc (measurable_ker s k l)
    (fun y => abs_ker_le hs k l y)).integral_prod_left.const_mul (1 / 2 : ℝ)
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  exact (entry_eq hs hsd hρ hρc x k l).symm

theorem trace_eq {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (x : Pos d) :
    (serreStress s ρ x).trace = (1 / 2 : ℝ) * ∫ q : ℝ × Pos d,
      ‖q.2‖ ^ (-s) * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2)) ∂(UI.prod volume) := by
  have hI := integrable_fixed' hs hsd hρ hρc x
  have hsum := integral_finsetSum (μ := UI.prod volume) Finset.univ
    (f := fun (k : Fin d) (q : ℝ × Pos d) =>
      ker s k k q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))) (fun k _ => hI k k)
  simp only [Matrix.trace, Matrix.diag_apply, entry_eq hs hsd hρ hρc x]
  rw [← Finset.mul_sum]
  congr 1
  unfold Iint
  rw [← hsum]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun q => ?_))
  show ∑ k, ker s k k q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2)) =
    ‖q.2‖ ^ (-s) * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))
  rw [← Finset.sum_mul, sum_ker_diag hs]

theorem integral_trace {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) :
    ∫ x, (serreStress s ρ x).trace =
      (1 / 2 : ℝ) * ∫ y : Pos d, ‖y‖ ^ (-s) * ∫ x : Pos d, ρ (x + y) * ρ x := by
  have h1 : (fun x => (serreStress s ρ x).trace) = fun x => (1 / 2 : ℝ) * ∫ q : ℝ × Pos d,
      ‖q.2‖ ^ (-s) * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2)) ∂(UI.prod volume) :=
    funext (fun x => trace_eq hs hsd hρ hρc x)
  rw [h1, integral_const_mul]
  congr 1
  have hT := integrable_triple (hd1_of hs hsd) hsd hρ hρc (a := fun y : Pos d => ‖y‖ ^ (-s))
    (measurable_norm.pow_const _)
    (fun y => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)])
  rw [integral_integral_swap (f := fun (x : Pos d) (q : ℝ × Pos d) =>
    ‖q.2‖ ^ (-s) * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))) hT]
  have hq : ∀ q : ℝ × Pos d, ∫ x : Pos d,
      ‖q.2‖ ^ (-s) * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2)) =
      ‖q.2‖ ^ (-s) * ∫ x : Pos d, ρ (x + q.2) * ρ x := by
    intro q
    rw [integral_const_mul]
    congr 1
    rw [← integral_add_right_eq_self (μ := volume)
      (fun x : Pos d => ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2)) (q.1 • q.2)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    have e1 : x + q.1 • q.2 + (1 - q.1) • q.2 = x + q.2 := by module
    have e2 : x + q.1 • q.2 - q.1 • q.2 = x := by abel
    simp only [e1, e2]
  simp only [hq]
  have hprod : ∫ q : ℝ × Pos d, ‖q.2‖ ^ (-s) * (∫ x : Pos d, ρ (x + q.2) * ρ x) ∂(UI.prod volume) =
      (∫ _ : ℝ, (1 : ℝ) ∂UI) * ∫ y : Pos d, ‖y‖ ^ (-s) * ∫ x : Pos d, ρ (x + y) * ρ x := by
    rw [← integral_prod_mul]
    congr 1
    ext q
    simp
  have hone : ∫ _ : ℝ, (1 : ℝ) ∂UI = 1 := by
    simp [UI, measureReal_def]
  rw [hprod, hone, one_mul]

theorem integral_pair_eq {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) :
    ∫ q : Pos d × Pos d, ‖q.1 - q.2‖ ^ (-s) * (ρ q.1 * ρ q.2) =
      ∫ y : Pos d, ‖y‖ ^ (-s) * ∫ x : Pos d, ρ (x + y) * ρ x := by
  have hd := hd1_of hs hsd
  have hP : Integrable (fun p : Pos d × Pos d => ‖p.2‖ ^ (-s) * (ρ (p.1 + (1 : ℝ) • p.2) * ρ p.1))
      (volume.prod volume) :=
    integrable_pair hd hsd hρ hρc hρ hρc (by simp) (measurable_norm.pow_const _)
      (fun y => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)])
  have hP' : Integrable (fun p : Pos d × Pos d => ‖p.2‖ ^ (-s) * (ρ (p.1 + p.2) * ρ p.1))
      (volume.prod volume) := by
    simpa only [one_smul] using hP
  have hF : Integrable (fun q : Pos d × Pos d => ‖q.1 - q.2‖ ^ (-s) * (ρ q.1 * ρ q.2))
      (volume.prod volume) := by
    have := MeasurePreserving.integrable_comp_of_integrable (measurePreserving_prod_neg_add_swap
      (volume : Measure (Pos d)) (volume : Measure (Pos d))) hP'
    refine this.congr (Filter.Eventually.of_forall (fun q => ?_))
    simp only [Function.comp_apply, neg_add_eq_sub, add_sub_cancel]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hF]
  have hb : ∀ b : Pos d, ∫ a : Pos d, ‖a - b‖ ^ (-s) * (ρ a * ρ b) =
      ∫ y : Pos d, ‖y‖ ^ (-s) * (ρ (b + y) * ρ b) := by
    intro b
    rw [← integral_add_right_eq_self (μ := volume)
      (fun a : Pos d => ‖a - b‖ ^ (-s) * (ρ a * ρ b)) b]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only [add_sub_cancel_right, add_comm y b, add_sub_cancel_left]
  dsimp only
  simp only [hb]
  rw [integral_integral_swap (f := fun (b y : Pos d) => ‖y‖ ^ (-s) * (ρ (b + y) * ρ b)) hP']
  simp only [integral_const_mul]

/-- Item 4: `int tr S = s * (1/2) iint g_s(x - x') rho(x) rho(x')`. -/
theorem trace_integral {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) :
    ∫ x, (serreStress s ρ x).trace =
      s * ((1 / 2 : ℝ) * ∫ q : Pos d × Pos d, rieszPotential s (q.1 - q.2) * (ρ q.1 * ρ q.2)) := by
  have hpot : ∀ q : Pos d × Pos d, rieszPotential s (q.1 - q.2) * (ρ q.1 * ρ q.2) =
      (1 / s) * (‖q.1 - q.2‖ ^ (-s) * (ρ q.1 * ρ q.2)) := by
    intro q
    unfold rieszPotential
    simp only [hs.ne', if_false]
    field_simp
  simp only [hpot, integral_const_mul]
  rw [integral_pair_eq hs hsd hρ hρc, integral_trace hs hsd hρ hρc]
  field_simp

end KineticRiesz.Impl.LaneI.X7gIC3Stress1
