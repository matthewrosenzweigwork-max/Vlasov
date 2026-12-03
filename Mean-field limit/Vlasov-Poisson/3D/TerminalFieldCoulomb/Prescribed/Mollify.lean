import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlow

/-!
# Spatial mollification of the prescribed field (advisory A6; manuscript the corresponding source passage, the corresponding source passage)

`spaceMollify ρ E r x = ∫ ρ(y) E(r, x - y) dy` for a probability density `ρ` on `ℝ³`.

`isC1SpaceField_spaceMollify`: if `E` is a `C¹` space field with `‖E‖ ≤ M`, then `E_ρ` is a
`C¹` space field with derivative `D E_ρ (r, x) = ∫ ρ(y) DE(r, x - y) dy`, `‖E_ρ‖ ≤ M`, every
global bound `‖DE‖ ≤ B` passes to `‖D E_ρ‖ ≤ B`, and every Lipschitz constant of `E(t, ·)`
passes to `E_ρ(t, ·)`. All bounds are independent of `ρ`, which gives the uniformity over the
mollifications `E_j` used at the corresponding source passage ("The bounds are unchanged for spatial mollifications").
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

/-- Spatial mollification `E_ρ(r, x) = ∫ ρ(y) E(r, x - y) dy`. -/
noncomputable def spaceMollify (ρ : Space → ℝ) (E : ℝ → Space → Space) : ℝ → Space → Space :=
  fun r x => ∫ y, ρ y • E r (x - y)

/-- Its spatial derivative `∫ ρ(y) DE(r, x - y) dy`. -/
noncomputable def spaceMollifyDeriv (ρ : Space → ℝ) (DE : ℝ → Space → Space →L[ℝ] Space) :
    ℝ → Space → Space →L[ℝ] Space :=
  fun r x => ∫ y, ρ y • DE r (x - y)

variable {ρ : Space → ℝ} {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- Pointwise domination `‖∫ ρ • G‖ ≤ ∫ ρ · K = K`. -/
theorem norm_integral_smul_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : Space → V} (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) {K : ℝ}
    (hG : ∀ y, ‖G y‖ ≤ K) : ‖∫ y, ρ y • G y‖ ≤ K := by
  calc ‖∫ y, ρ y • G y‖ ≤ ∫ y, ρ y * K :=
        norm_integral_le_of_norm_le (hρ.mul_const K) (Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
          exact mul_le_mul_of_nonneg_left (hG y) (hρ0 y))
    _ = K := by rw [integral_mul_const, hρ1, one_mul]

theorem integrable_smul_of_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : Space → V} (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hGm : Continuous G) {K : ℝ}
    (hG : ∀ y, ‖G y‖ ≤ K) : Integrable fun y => ρ y • G y :=
  (hρ.mul_const K).mono' (hρ.aestronglyMeasurable.smul hGm.aestronglyMeasurable)
    (Eventually.of_forall fun y => by
      show ‖ρ y • G y‖ ≤ ρ y * K
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
      exact mul_le_mul_of_nonneg_left (hG y) (hρ0 y))

/-- **Mollification preserves the `C¹` structure and the bounds** (advisory A6). -/
theorem isC1SpaceField_spaceMollify (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hE : IsC1SpaceField E DE) {M : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) :
    IsC1SpaceField (spaceMollify ρ E) (spaceMollifyDeriv ρ DE) ∧
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) ∧
      (∀ B : ℝ, (∀ r x, ‖DE r x‖ ≤ B) → ∀ r x, ‖spaceMollifyDeriv ρ DE r x‖ ≤ B) ∧
      (∀ (T : ℝ) (K : ℝ≥0), (∀ t ∈ Icc (-T) T, LipschitzWith K (E t)) →
        ∀ t ∈ Icc (-T) T, LipschitzWith K (spaceMollify ρ E t)) := by
  have hEc : ∀ r, Continuous (E r) := fun r =>
    hE.continuous.comp (continuous_const.prodMk continuous_id)
  have hDEc : Continuous (uncurry DE) := hE.continuous_deriv
  -- local bounds on `DE` from the Lipschitz constants
  have hDEb : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, ∀ x, ‖DE t x‖ ≤ K := fun T => by
    obtain ⟨K, hK⟩ := hE.lipschitz T
    exact ⟨K, fun t ht x => (hE.hasFDerivAt t x).le_of_lipschitz (hK t ht)⟩
  have hLip : ∀ (T : ℝ) (K : ℝ≥0), (∀ t ∈ Icc (-T) T, LipschitzWith K (E t)) →
      ∀ t ∈ Icc (-T) T, LipschitzWith K (spaceMollify ρ E t) := by
    intro T K hK t ht
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have hi : ∀ x, Integrable fun y => ρ y • E t (x - y) := fun x =>
      integrable_smul_of_bound hρ hρ0 ((hEc t).comp (continuous_const.sub continuous_id))
        (fun y => hM t _)
    rw [dist_eq_norm, spaceMollify, spaceMollify, ← integral_sub (hi x) (hi x')]
    simp_rw [← smul_sub]
    refine norm_integral_smul_le hρ hρ0 hρ1 fun y => ?_
    have := (hK t ht).dist_le_mul (x - y) (x' - y)
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at this
    exact this
  -- the four clauses
  have hcont : Continuous (uncurry (spaceMollify ρ E)) := by
    refine continuous_of_dominated (bound := fun y => ρ y * M)
      (F := fun (p : ℝ × Space) y => ρ y • E p.1 (p.2 - y)) (fun p => ?_) (fun p => ?_)
      (hρ.mul_const M) (Eventually.of_forall fun y => ?_)
    · exact hρ.aestronglyMeasurable.smul
        ((hEc p.1).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
        exact mul_le_mul_of_nonneg_left (hM _ _) (hρ0 y)
    · have hc : Continuous fun p : ℝ × Space => E p.1 (p.2 - y) :=
        hE.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      exact hc.const_smul (ρ y)
  have hderiv : ∀ t x, HasFDerivAt (spaceMollify ρ E t) (spaceMollifyDeriv ρ DE t x) x := by
    intro t x
    obtain ⟨K, hK⟩ := hDEb |t|
    have ht : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun y => ρ y * K) (F' := fun x y => ρ y • DE t (x - y)) univ_mem
      (Eventually.of_forall fun x => hρ.aestronglyMeasurable.smul
        ((hEc t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (integrable_smul_of_bound hρ hρ0 ((hEc t).comp (continuous_const.sub continuous_id))
        (fun y => hM t _))
      (hρ.aestronglyMeasurable.smul
        ((hDEc.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable))
      (Eventually.of_forall fun y x _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
        exact mul_le_mul_of_nonneg_left (hK t ht _) (hρ0 y))
      (hρ.mul_const K)
      (Eventually.of_forall fun y x _ =>
        ((hE.hasFDerivAt t (x - y)).comp x ((hasFDerivAt_id x).sub_const y)).const_smul (ρ y))
  have hdcont : Continuous (uncurry (spaceMollifyDeriv ρ DE)) := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    obtain ⟨K, hK⟩ := hDEb (|p₀.1| + 1)
    have hnear : ∀ᶠ p : ℝ × Space in 𝓝 p₀, p.1 ∈ Icc (-(|p₀.1| + 1)) (|p₀.1| + 1) := by
      have : Ioo (p₀.1 - 1) (p₀.1 + 1) ∈ 𝓝 p₀.1 := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds this] with p hp
      exact ⟨by linarith [hp.1, neg_abs_le p₀.1], by linarith [hp.2, le_abs_self p₀.1]⟩
    refine continuousAt_of_dominated (bound := fun y => ρ y * K)
      (F := fun (p : ℝ × Space) y => ρ y • DE p.1 (p.2 - y))
      (Eventually.of_forall fun p => hρ.aestronglyMeasurable.smul
        ((hDEc.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable))
      (hnear.mono fun p hp => Eventually.of_forall fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
        exact mul_le_mul_of_nonneg_left (hK _ hp _) (hρ0 y))
      (hρ.mul_const K) (Eventually.of_forall fun y => ?_)
    have hc : Continuous fun p : ℝ × Space => DE p.1 (p.2 - y) :=
      hDEc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact (hc.const_smul (ρ y)).continuousAt
  refine ⟨⟨⟨hcont, fun T => ?_⟩, hderiv, hdcont⟩, fun r x => ?_, fun B hB r x => ?_, hLip⟩
  · obtain ⟨K, hK⟩ := hE.lipschitz T
    exact ⟨K, hLip T K hK⟩
  · exact norm_integral_smul_le hρ hρ0 hρ1 fun y => hM r _
  · exact norm_integral_smul_le hρ hρ0 hρ1 fun y => hB r _

end TerminalFieldCoulomb.Prescribed
