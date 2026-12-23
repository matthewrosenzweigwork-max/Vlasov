module

public import KineticRiesz.Impl.LaneD.RegularAvgFar
public import KineticRiesz.Impl.LaneD.QInverse

/-!
# L3 (eq:regularavg), author A: the near part, integration by parts in `v`

For a bounded `C¹` potential `Φ` (`|Φ| ≤ A₀`, `‖DΦ‖ ≤ A₁`) and `w`, `amp` as in `hL3`:
`DΦ(w v)(amp v) = Dψ(v)(b v)` with `ψ = Φ ∘ w`, `b = (Dw)⁻¹ amp`, and integrating by parts in
each coordinate direction,
`|∫ DΦ(w v)(amp v) dv| ≤ d A₀ ((4M + 2)/τ) Mamp ∫ ⟨v⟩^{-(d+1)}`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.RegularAvg

open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneD.QInverse

variable {d : ℕ}

theorem norm_iteratedFDeriv_two_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (v : E) :
    ‖iteratedFDeriv ℝ 2 g v‖ = ‖fderiv ℝ (fderiv ℝ g) v‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem near_ibp {τ M A0 A1 Mamp : ℝ} (hτ : 0 < τ) {w amp : Pos d → Pos d} (hw : ContDiff ℝ 2 w)
    (hamp : ContDiff ℝ 1 amp)
    (hw1 : ∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2)
    (hw2 : ∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ)
    (hab : ∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1)))
    {Φ : Pos d → ℝ} (hΦ : Differentiable ℝ Φ) (hA0 : ∀ p, |Φ p| ≤ A0)
    (hA1 : ∀ p, ‖fderiv ℝ Φ p‖ ≤ A1) :
    Integrable (fun v => fderiv ℝ Φ (w v) (amp v)) ∧
      |∫ v, fderiv ℝ Φ (w v) (amp v)| ≤
        d * (A0 * ((4 * M + 2) / τ * Mamp * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)))) := by
  set ω : Pos d → ℝ := fun v => (1 + ‖v‖) ^ (-((d : ℝ) + 1)) with hω
  have hωi : Integrable ω := KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight
  have hω0 : ∀ v, 0 ≤ ω v := fun v => Real.rpow_nonneg (by positivity) _
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hw2 0)
    exact nonneg_of_mul_nonneg_left this hτ
  have hA0' : 0 ≤ A0 := (abs_nonneg _).trans (hA0 0)
  have hA1' : 0 ≤ A1 := (norm_nonneg _).trans (hA1 0)
  set Q : Pos d → Pos d →L[ℝ] Pos d := fderiv ℝ w with hQ
  have hQc : ContDiff ℝ 1 Q := hw.fderiv_right (m := 1) (by norm_num)
  have hQd : ∀ v, HasFDerivAt Q (fderiv ℝ Q v) v := fun v =>
    (hQc.differentiable one_ne_zero v).hasFDerivAt
  have hQ2 : ∀ v, ‖fderiv ℝ Q v‖ ≤ M * τ := fun v => by
    have h := hw2 v
    rw [norm_iteratedFDeriv_two_eq] at h
    exact h
  have hunit : ∀ v, IsUnit (Q v) ∧ ‖Ring.inverse (Q v)‖ ≤ 2 / τ := fun v =>
    qinv_isUnit_norm_le hτ (hw1 v)
  have hQn : ∀ v, ‖Q v‖ ≤ 3 * τ / 2 := fun v => by
    have h := hw1 v
    have hid : ‖τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      exact mul_le_of_le_one_right hτ.le ContinuousLinearMap.norm_id_le
    have : Q v = (Q v + τ • ContinuousLinearMap.id ℝ (Pos d)) -
        τ • ContinuousLinearMap.id ℝ (Pos d) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith
  -- the inverse and `b`
  choose DI hDI hDIn using fun v => hasFDerivAt_inverse_comp_norm_le (hQd v) (hunit v).1
  have hDIb : ∀ v, ‖DI v‖ ≤ 4 * M / τ := fun v => by
    refine (hDIn v).trans ?_
    have h1 : ‖Ring.inverse (Q v)‖ ^ 2 ≤ (2 / τ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hunit v).2 2
    calc ‖Ring.inverse (Q v)‖ ^ 2 * ‖fderiv ℝ Q v‖ ≤ (2 / τ) ^ 2 * (M * τ) :=
          mul_le_mul h1 (hQ2 v) (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
      _ = 4 * M / τ := by field_simp; ring
  set b : Pos d → Pos d := fun v => Ring.inverse (Q v) (amp v) with hb
  have hampd : ∀ v, HasFDerivAt amp (fderiv ℝ amp v) v := fun v =>
    (hamp.differentiable one_ne_zero v).hasFDerivAt
  have hbd : ∀ v, HasFDerivAt b ((Ring.inverse (Q v)).comp (fderiv ℝ amp v) +
      (DI v).flip (amp v)) v := fun v => (hDI v).clm_apply (hampd v)
  have hbn : ∀ v, ‖b v‖ ≤ 2 / τ * (Mamp * ω v) := fun v => by
    refine ((Ring.inverse (Q v)).le_opNorm _).trans ?_
    exact mul_le_mul (hunit v).2 (by linarith [hab v, norm_nonneg (fderiv ℝ amp v)])
      (norm_nonneg _) (by positivity)
  have hDbn : ∀ v, ‖fderiv ℝ b v‖ ≤ (4 * M + 2) / τ * (Mamp * ω v) := fun v => by
    rw [(hbd v).fderiv]
    have hD : ∀ h, ‖((Ring.inverse (Q v)).comp (fderiv ℝ amp v) + (DI v).flip (amp v)) h‖ ≤
        (2 / τ * ‖fderiv ℝ amp v‖ + 4 * M / τ * ‖amp v‖) * ‖h‖ := fun h => by
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
      refine (norm_add_le _ _).trans ?_
      have e1 : ‖Ring.inverse (Q v) (fderiv ℝ amp v h)‖ ≤ 2 / τ * ‖fderiv ℝ amp v‖ * ‖h‖ :=
        ((Ring.inverse (Q v)).le_opNorm _).trans (by
          rw [mul_assoc]
          exact mul_le_mul (hunit v).2 ((fderiv ℝ amp v).le_opNorm h) (norm_nonneg _)
            (by positivity))
      have e2 : ‖DI v h (amp v)‖ ≤ 4 * M / τ * ‖amp v‖ * ‖h‖ := by
        refine ((DI v h).le_opNorm _).trans ?_
        calc ‖DI v h‖ * ‖amp v‖ ≤ (‖DI v‖ * ‖h‖) * ‖amp v‖ :=
              mul_le_mul_of_nonneg_right ((DI v).le_opNorm h) (norm_nonneg _)
          _ ≤ (4 * M / τ * ‖h‖) * ‖amp v‖ := by
              gcongr; exact hDIb v
          _ = _ := by ring
      linarith
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hD).trans ?_
    have := hab v
    have h4 : 2 / τ ≤ (4 * M + 2) / τ := div_le_div_of_nonneg_right (by linarith) hτ.le
    have h5 : 4 * M / τ ≤ (4 * M + 2) / τ := div_le_div_of_nonneg_right (by linarith) hτ.le
    calc 2 / τ * ‖fderiv ℝ amp v‖ + 4 * M / τ * ‖amp v‖
        ≤ (4 * M + 2) / τ * ‖fderiv ℝ amp v‖ + (4 * M + 2) / τ * ‖amp v‖ := by
          gcongr
      _ = (4 * M + 2) / τ * (‖amp v‖ + ‖fderiv ℝ amp v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- `ψ = Φ ∘ w`
  have hwd : ∀ v, HasFDerivAt w (Q v) v := fun v =>
    ((hw.differentiable (by norm_num)) v).hasFDerivAt
  set ψ : Pos d → ℝ := fun v => Φ (w v) with hψ
  have hψd : ∀ v, HasFDerivAt ψ ((fderiv ℝ Φ (w v)).comp (Q v)) v := fun v =>
    (hΦ (w v)).hasFDerivAt.comp v (hwd v)
  have hψc : Continuous ψ := hΦ.continuous.comp (hw.continuous)
  have hψb : ∀ v, |ψ v| ≤ A0 := fun v => hA0 _
  have hDψ : ∀ v, ‖fderiv ℝ ψ v‖ ≤ A1 * (3 * τ / 2) := fun v => by
    rw [(hψd v).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hA1 _) (hQn v) (norm_nonneg _) hA1')
  -- coordinates
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have he1 : ∀ i, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  set bi : Fin d → Pos d → ℝ := fun i v => inner ℝ (e i) (b v) with hbi
  have hbid : ∀ i v, HasFDerivAt (bi i) ((innerSL ℝ (e i)).comp (fderiv ℝ b v)) v :=
    fun i v => (innerSL ℝ (e i)).hasFDerivAt.comp v (hbd v).differentiableAt.hasFDerivAt
  have hbic : ∀ i, Continuous (bi i) := fun i =>
    continuous_const.inner (continuous_iff_continuousAt.2 fun v => (hbd v).continuousAt)
  have hbin : ∀ i v, |bi i v| ≤ 2 / τ * (Mamp * ω v) := fun i v => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he1, one_mul]; exact hbn v
  have hDbin : ∀ i v, |fderiv ℝ (bi i) v (e i)| ≤ (4 * M + 2) / τ * (Mamp * ω v) := fun i v => by
    rw [(hbid i v).fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he1, one_mul]
    refine ((fderiv ℝ b v).le_opNorm _).trans ?_
    rw [he1, mul_one]; exact hDbn v
  have hpt : ∀ v, fderiv ℝ Φ (w v) (amp v) = ∑ i, bi i v * fderiv ℝ ψ v (e i) := fun v => by
    have hinv : Q v (b v) = amp v := by
      show Q v (Ring.inverse (Q v) (amp v)) = amp v
      rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ (hunit v).1]
      rfl
    rw [(hψd v).fderiv, ← hinv, ← ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← e.sum_repr' (b v)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  -- integrability of the pieces
  have hcω : ∀ c : ℝ, Integrable (fun v => c * (Mamp * ω v)) := fun c =>
    (hωi.const_mul Mamp).const_mul c
  have I2 : ∀ i, Integrable (fun v => bi i v * fderiv ℝ ψ v (e i)) := fun i => by
    refine (hcω (2 / τ * (A1 * (3 * τ / 2)))).mono'
      ((hbic i).aestronglyMeasurable.mul (measurable_fderiv_apply_const ℝ ψ (e i)).aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |fderiv ℝ ψ v (e i)| ≤ A1 * (3 * τ / 2) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ ψ v).le_opNorm _).trans ?_
      rw [he1, mul_one]; exact hDψ v
    calc |bi i v| * |fderiv ℝ ψ v (e i)| ≤ (2 / τ * (Mamp * ω v)) * (A1 * (3 * τ / 2)) :=
          mul_le_mul (hbin i v) h2 (abs_nonneg _) ((abs_nonneg _).trans (hbin i v))
      _ = _ := by ring
  have I1 : ∀ i, Integrable (fun v => fderiv ℝ (bi i) v (e i) * ψ v) := fun i => by
    refine (hcω ((4 * M + 2) / τ * A0)).mono'
      ((measurable_fderiv_apply_const ℝ (bi i) (e i)).aestronglyMeasurable.mul
        hψc.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |fderiv ℝ (bi i) v (e i)| * |ψ v| ≤ ((4 * M + 2) / τ * (Mamp * ω v)) * A0 :=
          mul_le_mul (hDbin i v) (hψb v) (abs_nonneg _) ((abs_nonneg _).trans (hDbin i v))
      _ = _ := by ring
  have I3 : ∀ i, Integrable (fun v => bi i v * ψ v) := fun i => by
    refine (hcω (2 / τ * A0)).mono'
      ((hbic i).aestronglyMeasurable.mul hψc.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |bi i v| * |ψ v| ≤ (2 / τ * (Mamp * ω v)) * A0 :=
          mul_le_mul (hbin i v) (hψb v) (abs_nonneg _) ((abs_nonneg _).trans (hbin i v))
      _ = _ := by ring
  have hfun : (fun v => fderiv ℝ Φ (w v) (amp v)) = fun v => ∑ i, bi i v * fderiv ℝ ψ v (e i) :=
    funext hpt
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun i _ => I2 i, ?_⟩
  rw [integral_finset_sum _ fun i _ => I2 i]
  have hibp : ∀ i, ∫ v, bi i v * fderiv ℝ ψ v (e i) = -∫ v, fderiv ℝ (bi i) v (e i) * ψ v :=
    fun i => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (I1 i) (I2 i) (I3 i)
      (fun v _ => (hbid i v).differentiableAt) (fun v _ => (hψd v).differentiableAt)
  have hone : ∀ i, |∫ v, bi i v * fderiv ℝ ψ v (e i)| ≤
      A0 * ((4 * M + 2) / τ * Mamp * ∫ v, ω v) := fun i => by
    rw [hibp i, abs_neg]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ v, |fderiv ℝ (bi i) v (e i) * ψ v| ≤ ∫ v, (4 * M + 2) / τ * A0 * (Mamp * ω v) :=
          integral_mono (I1 i).abs (hcω _) fun v => by
            rw [abs_mul]
            calc |fderiv ℝ (bi i) v (e i)| * |ψ v| ≤ ((4 * M + 2) / τ * (Mamp * ω v)) * A0 :=
                  mul_le_mul (hDbin i v) (hψb v) (abs_nonneg _) ((abs_nonneg _).trans (hDbin i v))
              _ = _ := by ring
      _ = A0 * ((4 * M + 2) / τ * Mamp * ∫ v, ω v) := by
          rw [integral_const_mul, integral_const_mul]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end KineticRiesz.Impl.LaneD.RegularAvg
