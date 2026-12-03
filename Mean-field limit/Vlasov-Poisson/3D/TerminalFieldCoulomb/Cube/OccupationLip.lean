import Mathlib
import TerminalFieldCoulomb.Cube.OccupationTransition
import TerminalFieldCoulomb.Cube.OccupationNet

/-!
# Occupation after propagation: `x`-Lipschitz bound and the supremum over the ball (the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage): "On `B_{R_N}` each `A_{s,t}` is Lipschitz with constant `C a^{-4}`, independent of the
particle configuration.  A spatial net of mesh `N^{-10}` therefore gives …".

* `occ_mollScale_lip`: `|θ_a(x) - θ_a(y)| ≤ Lθ a^{-4} ‖x - y‖`, `Lθ` depending only on `θ`.
* `occU_lip`: `|occU(x)(z) - occU(y)(z)| ≤ Lθ a^{-4} ‖x - y‖`, uniformly in the Brownian space, `E`, `ν`,
  `s`, `t`, `z`.
* `occ_sup_tail`: the net and union bound for `A(x) = (1/N) Σ_i occU(x)(Z_i)`.
-/

namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey

/-- The mollifier is Lipschitz, with a constant depending only on `θ`. -/
theorem occ_exists_lip {θ : Space → ℝ} (hθ : IsRadialMollifier θ) :
    ∃ Lθ : ℝ, 0 ≤ Lθ ∧ ∀ x y, |θ x - θ y| ≤ Lθ * ‖x - y‖ := by
  have hc : HasCompactSupport θ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 1)
      (subset_tsupport θ |>.trans hθ.tsupport_subset)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc (hθ.smooth.of_le (m := 1) (by exact_mod_cast le_top)) one_ne_zero
  refine ⟨C, C.2, fun x y => ?_⟩
  have := hC.dist_le_mul x y
  simpa [Real.dist_eq, dist_eq_norm] using this

theorem occ_mollScale_lip {θ : Space → ℝ} {Lθ : ℝ} (hL : ∀ x y, |θ x - θ y| ≤ Lθ * ‖x - y‖)
    {a : ℝ} (ha : 0 < a) (x y : Space) :
    |mollScale θ a x - mollScale θ a y| ≤ (Lθ / a ^ 4) * ‖x - y‖ := by
  unfold mollScale
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (pow_pos ha 3))]
  have h := hL (a⁻¹ • x) (a⁻¹ • y)
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ha.le] at h
  calc (a ^ 3)⁻¹ * |θ (a⁻¹ • x) - θ (a⁻¹ • y)| ≤ (a ^ 3)⁻¹ * (Lθ * (a⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (Lθ / a ^ 4) * ‖x - y‖ := by field_simp

/-- **`x`-Lipschitz bound for `U = P_{s,t}[θ_a(x - ·)]`** (the corresponding source passage), uniform in everything but `θ`. -/
theorem occU_lip {θ : Space → ℝ} (hθ : IsRadialMollifier θ) :
    ∃ Lθ : ℝ, 0 ≤ Lθ ∧ ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
      [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space), IsBrownian3 P' B' → ∀ (ν : ℝ)
      (E : ℝ → Space → Space), IsLipSpaceField E → ∀ (s t : ℝ) {a : ℝ}, 0 < a →
      ∀ x y : Space, ∀ z : Phase1,
        |occU P' B' ν E s t θ a x z - occU P' B' ν E s t θ a y z| ≤ (Lθ / a ^ 4) * ‖x - y‖ := by
  obtain ⟨Lθ, hL0, hL⟩ := occ_exists_lip hθ
  refine ⟨Lθ, hL0, fun {Ω'} _ P' _ B' hB ν E hE s t a ha x y z => ?_⟩
  set w : Phase := WithLp.toLp 2 z
  obtain ⟨M, hM⟩ := hθ.exists_bound_mollScale ha
  have hmeas : ∀ x : Space, MeasureTheory.Integrable
      (fun ω => mollScale θ a (x - (presFlow E (noisePath B' ν ω) s w t).pos)) P' := by
    intro x
    have hc : Continuous fun u : Phase => mollScale θ a (x - u.pos) :=
      ((hθ.continuous_mollScale a).comp (continuous_const.sub continuous_pos))
    have hm := aestronglyMeasurable_presFlow (P := P') (B := B') (ν := ν) hE hB.1
      hB.ae_continuous hc s t w
    refine Integrable.of_bound (C := M)
      hm (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hM _
  unfold occU presTransition
  rw [← integral_sub (hmeas x) (hmeas y)]
  calc |∫ ω, (mollScale θ a (x - (presFlow E (noisePath B' ν ω) s w t).pos) -
          mollScale θ a (y - (presFlow E (noisePath B' ν ω) s w t).pos)) ∂P'|
      ≤ ∫ ω, |mollScale θ a (x - (presFlow E (noisePath B' ν ω) s w t).pos) -
          mollScale θ a (y - (presFlow E (noisePath B' ν ω) s w t).pos)| ∂P' :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (Lθ / a ^ 4) * ‖x - y‖ ∂P' := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
        refine (occ_mollScale_lip hL ha _ _).trans (le_of_eq ?_)
        simp
    _ = _ := by simp

/-- **Supremum over the ball** (the corresponding source passage--the corresponding source passage): if each `U x` is `L`-Lipschitz in `x` uniformly in the
argument, `L δ ≤ C₁`, and `P(A(x) > C₁) ≤ ε` for every `x` (`A(x) = (1/N) Σ_i U x (Z_i)`), then
`P(∃ x ∈ B_R, A(x) > 2C₁) ≤ (2⌈R/δ⌉+1)³ ε`. -/
theorem occ_sup_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (Z : Fin N → Ω → Phase1) (U : Space → Phase1 → ℝ) {L δ R C1 ε : ℝ} (hδ : 0 < δ)
    (hL0 : 0 ≤ L) (hLδ : L * δ ≤ C1) (hlip : ∀ x y z, |U x z - U y z| ≤ L * ‖x - y‖)
    (hP : ∀ x, P {ω | C1 < (1 / (N : ℝ)) * ∑ i, U x (Z i ω)} ≤ ENNReal.ofReal ε) :
    P {ω | ∃ x : Space, ‖x‖ ≤ R ∧ 2 * C1 < (1 / (N : ℝ)) * ∑ i, U x (Z i ω)} ≤
      ENNReal.ofReal ((2 * (⌈R / δ⌉₊ : ℝ) + 1) ^ 3) * ENNReal.ofReal ε := by
  obtain ⟨F, hcard, hF⟩ := occ_exists_net (R := R) hδ
  have hA : ∀ (ω : Ω) (x y : Space),
      |(1 / (N : ℝ)) * ∑ i, U x (Z i ω) - (1 / (N : ℝ)) * ∑ i, U y (Z i ω)| ≤ L * ‖x - y‖ := by
    intro ω x y
    by_cases hN : N = 0
    · subst hN; simp; positivity
    have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    calc 1 / (N : ℝ) * |∑ i, (U x (Z i ω) - U y (Z i ω))|
        ≤ 1 / (N : ℝ) * ∑ i : Fin N, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hlip x y _)) (by positivity)
      _ = L * ‖x - y‖ := by
          simp; field_simp
  have h := occ_net_union_bound P (A := fun ω x => (1 / (N : ℝ)) * ∑ i, U x (Z i ω)) hLδ hA F hF hL0 (fun y _ => hP y)
  refine h.trans (mul_le_mul' ?_ le_rfl)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

end TerminalFieldCoulomb.Cube
