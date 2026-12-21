module

public import KineticRiesz.LaneG.Scaling
public import KineticRiesz.Frozen.Shared.KernelBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# th:failure, sub-chain (ii), node Fii1a: the Riesz force satisfies E's `KernelBounds`

Input of E's staged `exists_truncFlow` (Impl/LaneE/CriterionFlow.lean l.116). The force
`K_s(x) = |x|^{-s-2} x` is smooth off the origin and homogeneous of degree `-(s+1)`
(`rieszForce_smul`, staged LaneG.Scaling), so its `j`-th derivative is bounded by
`C |x|^{-(1+s+j)}` (scaling from the unit sphere).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter KineticRiesz.LaneG

variable {d : ℕ}

theorem contDiffAt_rieszForce_top (s : ℝ) {x : Pos d} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (rieszForce (d := d) s) x := by
  have hn : ContDiffAt ℝ n (fun y : Pos d => ‖y‖) x := contDiffAt_norm ℝ hx
  have hpos : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hp : ContDiffAt ℝ n (fun y : Pos d => ‖y‖ ^ (s + 2)) x := hn.rpow_const_of_ne hpos
  have hp0 : ‖x‖ ^ (s + 2) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _).ne'
  have hi : ContDiffAt ℝ n (fun y : Pos d => (‖y‖ ^ (s + 2))⁻¹) x := hp.inv hp0
  exact hi.smul contDiffAt_id

theorem contDiffOn_rieszForce (s : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (rieszForce (d := d) s) {0}ᶜ :=
  fun _ hx => (contDiffAt_rieszForce_top s hx).contDiffWithinAt

/-- Scaling identity: `K(z) = a^{-(s+1)} K(a⁻¹ z)` for `a > 0`. -/
theorem rieszForce_eq_scale (s : ℝ) {a : ℝ} (ha : 0 < a) (z : Pos d) :
    rieszForce s z = a ^ (-(s + 1)) • rieszForce s (a⁻¹ • z) := by
  rw [Scaling.rieszForce_smul s (inv_pos.2 ha), smul_smul, Real.inv_rpow ha.le, Real.rpow_neg ha.le,
    inv_inv, ← Real.rpow_neg ha.le, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_smul]

/-- `j`-th derivative at `y ≠ 0` from the unit sphere. -/
theorem norm_iteratedFDeriv_rieszForce_le (s : ℝ) (j : ℕ) {y : Pos d} (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ j (rieszForce (d := d) s) y‖ ≤
      ‖y‖ ^ (-(s + 1)) * (‖y‖⁻¹) ^ j *
        ‖iteratedFDeriv ℝ j (rieszForce (d := d) s) (‖y‖⁻¹ • y)‖ := by
  set a := ‖y‖ with ha_def
  have ha : 0 < a := norm_pos_iff.2 hy
  set L : Pos d ≃L[ℝ] Pos d :=
    (LinearEquiv.smulOfNeZero ℝ (Pos d) a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearEquiv with hL
  have hLapp : ∀ z, L z = a⁻¹ • z := fun z => rfl
  have hfun : rieszForce (d := d) s = (fun w => a ^ (-(s + 1)) • rieszForce s w) ∘ L := by
    funext z; simp only [Function.comp_apply, hLapp]; exact rieszForce_eq_scale s ha z
  have hu : L y ≠ 0 := by rw [hLapp]; exact smul_ne_zero (inv_ne_zero ha.ne') hy
  have h1 : iteratedFDeriv ℝ j (rieszForce (d := d) s) y =
      (iteratedFDeriv ℝ j (fun w => a ^ (-(s + 1)) • rieszForce (d := d) s w) (L y)).compContinuousLinearMap
        fun _ => (L : Pos d →L[ℝ] Pos d) := by
    conv_lhs => rw [hfun]
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    have := L.iteratedFDerivWithin_comp_right (fun w => a ^ (-(s + 1)) • rieszForce (d := d) s w)
      (s := univ) uniqueDiffOn_univ (x := y) (mem_univ _) j
    rwa [preimage_univ] at this
  have h2 : iteratedFDeriv ℝ j (fun w => a ^ (-(s + 1)) • rieszForce (d := d) s w) (L y) =
      a ^ (-(s + 1)) • iteratedFDeriv ℝ j (rieszForce (d := d) s) (L y) :=
    iteratedFDeriv_const_smul_apply' (contDiffAt_rieszForce_top s hu)
  have hLn : ‖(L : Pos d →L[ℝ] Pos d)‖ ≤ a⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 ha.le) fun z => by
      rw [ContinuousLinearEquiv.coe_coe, hLapp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
  rw [h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ha _), hLapp]
  have hpow : ‖(L : Pos d →L[ℝ] Pos d)‖ ^ j ≤ a⁻¹ ^ j := pow_le_pow_left₀ (norm_nonneg _) hLn j
  have := norm_nonneg (iteratedFDeriv ℝ j (rieszForce (d := d) s) (a⁻¹ • y))
  calc a ^ (-(s + 1)) * ‖iteratedFDeriv ℝ j (rieszForce (d := d) s) (a⁻¹ • y)‖ *
        ‖(L : Pos d →L[ℝ] Pos d)‖ ^ j
      ≤ a ^ (-(s + 1)) * ‖iteratedFDeriv ℝ j (rieszForce (d := d) s) (a⁻¹ • y)‖ * a⁻¹ ^ j :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The Riesz force satisfies E's `KernelBounds` for `s ≥ 0`. -/
theorem kernelBounds_rieszForce {s : ℝ} (hs : 0 ≤ s) :
    ∃ CK : ℝ, 0 ≤ CK ∧ KernelBounds s CK (rieszForce (d := d) s) := by
  have hcont : ∀ j : ℕ, ContinuousOn (fun y => iteratedFDeriv ℝ j (rieszForce (d := d) s) y)
      (Metric.sphere (0 : Pos d) 1) := by
    intro j
    have hc := (contDiffOn_rieszForce (d := d) s (n := (⊤ : ℕ∞))).continuousOn_iteratedFDerivWithin
      (m := j) (by exact_mod_cast le_top) (isOpen_compl_singleton.uniqueDiffOn)
    refine (hc.congr fun y hy => ?_).mono fun y hy => ?_
    · exact (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hy).symm
    · rintro (rfl : y = 0); simp at hy
  have hb : ∀ j : ℕ, ∃ M : ℝ, ∀ y ∈ Metric.sphere (0 : Pos d) 1,
      ‖iteratedFDeriv ℝ j (rieszForce (d := d) s) y‖ ≤ M := fun j =>
    (isCompact_sphere (0 : Pos d) 1).exists_bound_of_continuousOn (hcont j)
  choose M hM using hb
  refine ⟨max 0 (max (M 0) (max (M 1) (M 2))), le_max_left _ _, fun j hj => ?_⟩
  set CK := max 0 (max (M 0) (max (M 1) (M 2)))
  have hMj : ∀ y ∈ Metric.sphere (0 : Pos d) 1, ‖iteratedFDeriv ℝ j (rieszForce (d := d) s) y‖ ≤ CK := by
    intro y hy
    refine (hM j y hy).trans ?_
    interval_cases j <;> simp [CK]
  have key : ∀ y : Pos d, y ≠ 0 →
      ‖iteratedFDeriv ℝ j (rieszForce (d := d) s) y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j)) := by
    intro y hy
    have ha : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hu : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Pos d) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
    refine (norm_iteratedFDeriv_rieszForce_le s j hy).trans ?_
    have hpow : ‖y‖ ^ (-(s + 1)) * (‖y‖⁻¹) ^ j = ‖y‖ ^ (-(1 + s + j)) := by
      rw [← Real.rpow_natCast, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
      congr 1; ring
    rw [hpow, mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hMj _ hu) (Real.rpow_nonneg ha.le _)
  refine ⟨fun y hy _ => key y (norm_pos_iff.1 hy), fun y hy => ?_⟩
  have hy0 : y ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hy)
  refine (key y hy0).trans ?_
  have hle : ‖y‖ ^ (-(1 + s + j)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)
  have hCK : 0 ≤ CK := le_max_left _ _
  calc CK * ‖y‖ ^ (-(1 + s + j)) ≤ CK * 1 := mul_le_mul_of_nonneg_left hle hCK
    _ = CK := mul_one _

end KineticRiesz.Impl.LaneG.Failure
