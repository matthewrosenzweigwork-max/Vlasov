module

public import KineticRiesz.Impl.LaneA.LemEstForce
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Frozen.Shared.rieszField

/-!
# lem:est LE-9b, part 1b (author A): the field gap against a Lipschitz reference density

For a comparison flow `Ψ` in `IsCompFlow` and a reference density `f_t` that is `Λ`-Lipschitz, supported in
the ball of radius `R_f`, and transported by a reference map `Y` (`f_t (Y w) = f₀ w`; for the Vlasov flow,
`Y = Φ_t`), the mean field of `Ψ` differs from the reference field by at most
`W Λ γ · fieldConst d s (max R₁ R_f)`, where `γ` bounds the forward flow gap `‖Ψ_{j,0,t} w - Y w‖`,
`R₁` the supports of `μ_{j,t}`, and `W = ∑ |ω_j|`.

The constant depends on the reference density and on the support radii only, not on the comparison flow
(unlike `LemEstUniq.compField_sub_le`, whose constant is the Lipschitz constant of `μ_{j,t}`). This is the
field-gap input of the Lagrangian closeness Gronwall (LE-9b, notes/LE9B_ROUTE.txt, 9b-1b; source
l.4015-4021 with eq:gridconv for signed differences, here at order zero).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstCloseField

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- **LE-9b (1b).** Field gap of a comparison flow against a Lipschitz reference density. -/
theorem compField_sub_ref_le (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (ω : Fin n → ℝ)
    {ft : Phase d → ℝ} {Y : Phase d → Phase d} {Λ : ℝ≥0} {Af Rf R₁ γ : ℝ}
    (hftm : Measurable ft) (hftA : ∀ y, |ft y| ≤ Af) (hftR : ∀ y, ft y ≠ 0 → ‖y‖ ≤ Rf)
    (hftL : LipschitzWith Λ ft) (hY : ∀ w, ft (Y w) = f₀ w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hR₁ : ∀ j y, compDens f₀ Ψ j t y ≠ 0 → ‖y‖ ≤ R₁)
    (hgap : ∀ j w, ‖Ψ j 0 t w - Y w‖ ≤ γ) (x : Pos d) :
    ‖compField s f₀ ω Ψ t x - (∑ j, ω j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas ft)‖ ≤
      (∑ j, |ω j|) * ((Λ * γ) * fieldConst d s (max R₁ Rf)) := by
  have hT : 0 ≤ Tst := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  obtain ⟨B, R, hB⟩ := LemEstForce.compDens_bound_lipschitz hΨ
  obtain ⟨hBb, -, -⟩ := hB t ht
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  -- pointwise density gap
  have hpt : ∀ j y, |compDens f₀ Ψ j t y - ft y| ≤ Λ * γ := by
    intro j y
    set w := Ψ j t 0 y with hw
    have hy : Ψ j 0 t w = y := by
      have := congrFun (hΨ.flow_comp j t ht 0 h0 t ht) y
      rw [hΨ.flow_id j t ht] at this
      exact this
    have e1 : compDens f₀ Ψ j t y = ft (Y w) := by
      rw [hY w]; rfl
    rw [e1]
    conv_lhs => rw [← hy]
    have hl := hftL.dist_le_mul (Y w) (Ψ j 0 t w)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hgap j w) hΛ)
  have hmeas : ∀ j, Measurable (compDens f₀ Ψ j t) := fun j =>
    (((hΨ.regular.choose_spec.choose_spec j t ht).1).continuous).measurable
  have hterm : ∀ j, ‖∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Ψ j t)) -
      ∫ y, rieszForce s (x - y.1) ∂(densMeas ft)‖ ≤ (Λ * γ) * fieldConst d s (max R₁ Rf) := by
    intro j
    rw [integral_densMeas_kernel (hmeas j), integral_densMeas_kernel hftm]
    have hR1 : ∀ y, max (compDens f₀ Ψ j t y) 0 ≠ 0 → ‖y‖ ≤ max R₁ Rf := fun y hy =>
      (hR₁ j y (fun h => hy (by rw [h, max_self]))).trans (le_max_left _ _)
    have hR2 : ∀ y, max (ft y) 0 ≠ 0 → ‖y‖ ≤ max R₁ Rf := fun y hy =>
      (hftR y (fun h => hy (by rw [h, max_self]))).trans (le_max_right _ _)
    have hB1 : ∀ y, |max (compDens f₀ Ψ j t y) 0| ≤ |B| := fun y => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans ((hBb j y).trans (le_abs_self _))) (abs_nonneg _)
    have hB2 : ∀ y, |max (ft y) 0| ≤ |Af| := fun y => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans ((hftA y).trans (le_abs_self _))) (abs_nonneg _)
    have i1 := integrable_phase_kernel hd hs0 hsd ((hmeas j).max measurable_const) hB1 hR1 x
    have i2 := integrable_phase_kernel hd hs0 hsd (hftm.max measurable_const) hB2 hR2 x
    rw [← integral_sub i1 i2]
    have e : (fun y : Phase d => max (compDens f₀ Ψ j t y) 0 • rieszForce s (x - y.1) -
        max (ft y) 0 • rieszForce s (x - y.1)) =
        fun y => (max (compDens f₀ Ψ j t y) 0 - max (ft y) 0) • rieszForce s (x - y.1) :=
      funext fun y => (sub_smul _ _ _).symm
    rw [e]
    refine norm_integral_phase_kernel_le hd hs0 hsd (fun y => ?_) (fun y hy => ?_) x
    · exact (abs_max_sub_max_le_abs _ _ _).trans (hpt j y)
    · by_cases h1 : max (compDens f₀ Ψ j t y) 0 = 0
      · exact hR2 y (fun h2 => hy (by rw [h1, h2, sub_self]))
      · exact hR1 y h1
  unfold compField
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _)

/-- The reference field of the Vlasov flow in the `densMeas` form used above, given the density of
`pushDensity f₀ Φ t` (B2, `rieszCharSol_bump_smooth`, first conjunct). -/
theorem rieszField_pushDensity_eq {s : ℝ} {f₀ ft : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {t : ℝ}
    (hpush : pushDensity f₀ Φ t = volume.withDensity (ENNReal.ofReal ∘ ft)) (x : Pos d) :
    rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x =
      ∫ y, rieszForce s (x - y.1) ∂(densMeas ft) := by
  rw [hpush]
  unfold rieszField
  have hm : AEStronglyMeasurable (fun y : Pos d => rieszForce s (x - y))
      (Measure.map Prod.fst (volume.withDensity (ENNReal.ofReal ∘ ft))) :=
    ((KineticRiesz.LaneA.measurable_rieszForce s).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact integral_map measurable_fst.aemeasurable hm

end KineticRiesz.Impl.LaneA.LemEstCloseField
