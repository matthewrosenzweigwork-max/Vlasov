module

public import KineticRiesz.Impl.LaneC.ShiftsJ
public import KineticRiesz.Impl.LaneC.LemFieldderVelJacU
public import KineticRiesz.Impl.LaneA.KernelGradBound

/-!
# eq:twohit, second conjunct: flow rows (source l.2049-2054)

- `vel_row`: `z ↦ V_{u,t}(z) - v` is `Cv |u - t|`-Lipschitz (`∂_v ∂_u Y = Id + O(h²)`, `∂_x ∂_u Y = O(h)`).
- `dq_row`: the difference quotient `(X_{u,t} - X_{u',t})/(u - u') - v` is `Cv σ`-Lipschitz for lags `≤ σ`
  ("averaging the second line over the intervening times").
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The velocity row of the two-time flow. -/
theorem vel_row (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase d,
      ‖((flowAt Zf u t z).2 - z.2) - ((flowAt Zf u t z').2 - z'.2)‖ ≤ Cv * |u - t| * ‖z - z'‖ := by
  obtain ⟨-, ⟨Lf, hLf⟩, -⟩ := LemFieldderAux.flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith
  obtain ⟨LF, -, hLF, -⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  refine ⟨(LF : ℝ) * Lf, by positivity, fun u hu t ht z z' => ?_⟩
  set g : ℝ → Pos d := fun r => ((flowAt Zf r t z).2 - z.2) - ((flowAt Zf r t z').2 - z'.2) with hg
  have hder : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt g
      (vlasovForce K (f r) (flowAt Zf r t z).1 - vlasovForce K (f r) (flowAt Zf r t z').1) (Icc 0 T) r := by
    intro r hr
    have h1 := ShiftsAux.flowAt_hasDerivWithinAt hZ ht z hr
    have h2 := ShiftsAux.flowAt_hasDerivWithinAt hZ ht z' hr
    have e1 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt r h1
    have e2 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt r h2
    convert (e1.sub_const z.2).sub (e2.sub_const z'.2) using 1 <;> rfl
  have hbd : ∀ r ∈ Icc (0 : ℝ) T,
      ‖vlasovForce K (f r) (flowAt Zf r t z).1 - vlasovForce K (f r) (flowAt Zf r t z').1‖ ≤
        (LF : ℝ) * Lf * ‖z - z'‖ := by
    intro r hr
    have h3 : ‖(flowAt Zf r t z).1 - (flowAt Zf r t z').1‖ ≤ Lf * ‖z - z'‖ := by
      have := (hLf r t).dist_le_mul z z'
      rw [dist_eq_norm, dist_eq_norm] at this
      exact (norm_fst_le (flowAt Zf r t z - flowAt Zf r t z')).trans this
    have h4 := (hLF r hr).dist_le_mul (flowAt Zf r t z).1 (flowAt Zf r t z').1
    rw [dist_eq_norm, dist_eq_norm] at h4
    refine h4.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 LF.2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc 0 (T : ℝ)) ht hu
  have hgt : g t = 0 := by
    simp only [hg, LemFieldderAux.flowAt_self hZ, sub_self]
  rw [hgt, sub_zero, Real.norm_eq_abs] at hmv
  rw [mul_right_comm ((LF : ℝ) * Lf)]
  simpa only [hg] using hmv

/-- The difference quotient of the positions: `X_{u,t} - X_{u',t} - (u-u') v` is `Cv σ |u-u'|`-Lipschitz
for `u, u'` within `σ` of `t`. -/
theorem dq_row (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ σ u u' : ℝ, u ∈ Icc (max (t - σ) 0) t →
      u' ∈ Icc (max (t - σ) 0) t → ∀ z z' : Phase d,
      ‖((flowAt Zf u t z).1 - (flowAt Zf u' t z).1 - (u - u') • z.2) -
          ((flowAt Zf u t z').1 - (flowAt Zf u' t z').1 - (u - u') • z'.2)‖ ≤
        Cv * σ * |u - u'| * ‖z - z'‖ := by
  obtain ⟨Cv, hCv, hrow⟩ := vel_row hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cv, hCv, fun t ht σ u u' hu hu' z z' => ?_⟩
  have hsub : uIcc u u' ⊆ Icc (max (t - σ) 0) t := uIcc_subset_Icc hu hu'
  have hsubT : Icc (max (t - σ) 0) t ⊆ Icc (0 : ℝ) T := fun r hr =>
    ⟨(le_max_right _ _).trans hr.1, hr.2.trans ht.2⟩
  set k : ℝ → Pos d := fun r => (flowAt Zf r t z).1 - (flowAt Zf r t z').1 - r • (z.2 - z'.2) with hk
  have hder : ∀ r ∈ uIcc u u', HasDerivWithinAt k
      (((flowAt Zf r t z).2 - z.2) - ((flowAt Zf r t z').2 - z'.2)) (uIcc u u') r := by
    intro r hr
    have hrT := hsubT (hsub hr)
    have h1 := ShiftsAux.hasDerivWithinAt_phase_fst (ShiftsAux.flowAt_hasDerivWithinAt hZ ht z hrT)
    have h2 := ShiftsAux.hasDerivWithinAt_phase_fst (ShiftsAux.flowAt_hasDerivWithinAt hZ ht z' hrT)
    have h3 := ((hasDerivAt_id r).smul_const (z.2 - z'.2)).hasDerivWithinAt (s := Icc (0 : ℝ) T)
    have := ((h1.sub h2).sub h3).mono (hsub.trans hsubT)
    convert this using 1 <;> first | rfl | (simp only [one_smul]; abel)
  have hbd : ∀ r ∈ uIcc u u', ‖((flowAt Zf r t z).2 - z.2) - ((flowAt Zf r t z').2 - z'.2)‖ ≤
      Cv * σ * ‖z - z'‖ := by
    intro r hr
    have hr' := hsub hr
    have hrT := hsubT hr'
    refine (hrow r hrT t ht z z').trans ?_
    have hab : |r - t| ≤ σ := by
      rw [abs_of_nonpos (by linarith [hr'.2])]
      linarith [(le_max_left (t - σ) 0).trans hr'.1]
    have := mul_le_mul_of_nonneg_left hab hCv
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc u u')
    right_mem_uIcc left_mem_uIcc
  have e : ((flowAt Zf u t z).1 - (flowAt Zf u' t z).1 - (u - u') • z.2) -
      ((flowAt Zf u t z').1 - (flowAt Zf u' t z').1 - (u - u') • z'.2) = k u - k u' := by
    simp only [hk, sub_smul, smul_sub]
    abel
  rw [e, mul_right_comm (Cv * σ)]
  simpa only [Real.norm_eq_abs] using hmv

end KineticRiesz.Impl.LaneC.PropGradientAux
