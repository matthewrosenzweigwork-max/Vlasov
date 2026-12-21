module

public import KineticRiesz.Pro.PropAverage

/-! # The inhomogeneous remainder in the packet proof, lines 7511–7513
This is the term before the common factor λ. Both integrations are genuine.
The majorant is integrable with a bound uniform as the terminal time tends to 1. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Propagator
open MeasureTheory Set Filter KineticRiesz KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneH.Packet

variable {d : ℕ} {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {τ T s δ L B C M : ℝ}

theorem compact_remainder {S : Set (Pos d)} {b : Pos d → V →L[ℝ] ℝ}
    {U : Pos d → P} {Γ : P → (V →L[ℝ] V)} {R : P → V}
    (hS : IsCompact S) (hb : CkBOn 2 L b) (hbs : ∀ ξ ∉ S, b ξ = 0)
    (hΓ : CkBOn 2 B Γ) (hR : ∀ p, ‖R p‖ ≤ C) :
    |∫ ξ, b ξ (Γ (U ξ) (R (U ξ)))| ≤ volume.real S * (L * (B * C)) := by
  have hL := (norm_nonneg _).trans (norm_inst hb 0)
  have hB := (norm_nonneg _).trans (norm_inst hΓ 0)
  have hi : Integrable (S.indicator (fun _ => L * (B * C))) :=
    (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun ξ => ?_)).trans ?_
  · by_cases hξ : ξ ∈ S
    · rw [indicator_of_mem hξ]
      exact ((b ξ).le_opNorm _).trans (mul_le_mul (norm_inst hb ξ)
        (((Γ (U ξ)).le_opNorm _).trans (mul_le_mul (norm_inst hΓ _) (hR _) (norm_nonneg _) hB))
        (norm_nonneg _) hL)
    · rw [indicator_of_notMem hξ, hbs ξ hξ, zero_apply, norm_zero]
  · rw [integral_indicator_const _ hS.measurableSet, smul_eq_mul]

theorem contracted_cont {Γ : ℝ → ℝ → P → (V →L[ℝ] V)} {R : ℝ → P → V} {U : Pos d → P}
    (hτ : τ ∈ Icc (0 : ℝ) T) (hU : Continuous U)
    (hΓc : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × ℝ × P => iteratedFDeriv ℝ i (Γ q.1 q.2.1) q.2.2)
      {q : ℝ × ℝ × P | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ T})
    (hRc : ContinuousOn (fun q : ℝ × P => R q.1 q.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (fun u ξ => Γ τ u (U ξ) (R u (U ξ)))) (Icc 0 τ ×ˢ univ) := by
  have hΓ : ContinuousOn (fun q : ℝ × P => Γ τ q.1 q.2) (Icc 0 τ ×ˢ univ) :=
    (cont_zero (hΓc 0 (by decide))).comp (continuousOn_const.prodMk continuousOn_id)
      (fun q hq => ⟨hq.1.1, hq.1.2, hτ.2⟩)
  exact (hΓ.clm_apply (hRc.mono (prod_mono (Icc_subset_Icc_right hτ.2) (Subset.refl _)))).comp
      (continuous_fst.prodMk (hU.comp continuous_snd)).continuousOn (fun q hq => ⟨hq.1,mem_univ _⟩)

theorem contracted_int {Γ : ℝ → ℝ → P → (V →L[ℝ] V)} {R : ℝ → P → V} {U : Pos d → P}
    {b : Pos d → V →L[ℝ] ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) T) (h1 : T < 1) (s : ℝ) (hU : Continuous U)
    (hb : Continuous b) (hbs : HasCompactSupport b)
    (hΓc : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × ℝ × P => iteratedFDeriv ℝ i (Γ q.1 q.2.1) q.2.2)
      {q : ℝ × ℝ × P | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ T})
    (hRc : ContinuousOn (fun q : ℝ × P => R q.1 q.2) (Icc 0 T ×ˢ univ)) :
    IntervalIntegrable (fun u => (1-u)^(s-2) * ∫ ξ, b ξ (Γ τ u (U ξ) (R u (U ξ)))) volume 0 τ := by
  have ha : ContinuousOn (fun u => (1-u)^(s-2)) (Icc 0 τ) := by
    refine (continuousOn_const.sub continuousOn_id).rpow_const ?_
    intro u hu
    exact Or.inl (sub_ne_zero.mpr ((hu.2.trans hτ.2).trans_lt h1).ne')
  exact avg_int hτ.1 ha hb hbs (contracted_cont hτ hU hΓc hRc)

theorem remainder_bound {S : Set (Pos d)} {b : Pos d → V →L[ℝ] ℝ}
    {U : Pos d → P} {Γ : ℝ → ℝ → P → (V →L[ℝ] V)} {R : ℝ → P → V}
    (hτ : τ ∈ Icc (0 : ℝ) T) (h1 : T < 1) (hd : δ < s) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hS : IsCompact S) (hb : CkBOn 2 L b) (hbs : ∀ ξ ∉ S, b ξ = 0) (hU : Continuous U)
    (hΓ : ∀ v ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc v T, CkBOn 2 (B * (u-v)) (Γ u v))
    (hR : ∀ u ∈ Icc (0 : ℝ) T, ∀ p : P, ‖R u p‖ ≤ C * M * (1 - u) ^ (-δ))
    (hΓc : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × ℝ × P => iteratedFDeriv ℝ i (Γ q.1 q.2.1) q.2.2)
      {q : ℝ × ℝ × P | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ T})
    (hRc : ContinuousOn (fun q : ℝ × P => R q.1 q.2) (Icc 0 T ×ˢ univ)) :
    IntervalIntegrable (fun u => (1-u)^(s-2) * ∫ ξ, b ξ (Γ τ u (U ξ) (R u (U ξ)))) volume 0 τ ∧
    |∫ u in (0 : ℝ)..τ, (1-u)^(s-2) * ∫ ξ, b ξ (Γ τ u (U ξ) (R u (U ξ)))| ≤
      volume.real S * L * B * C * M / (s-δ) := by
  have hc : HasCompactSupport b := HasCompactSupport.of_support_subset_isCompact hS
    (fun ξ hξ => Classical.byContradiction fun hh => hξ (hbs ξ hh))
  refine ⟨contracted_int hτ h1 s hU hb.1.continuous hc hΓc hRc, ?_⟩
  let A := volume.real S * L * B * C * M
  have hvol : 0 ≤ volume.real S := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hi : ContinuousOn (fun u => A * (1-u)^(s-1-δ)) (uIcc 0 τ) := by
    rw [uIcc_of_le hτ.1]
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const ?_)
    intro u hu
    exact Or.inl (sub_ne_zero.mpr ((hu.2.trans hτ.2).trans_lt h1).ne')
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ.1 ?_ hi.intervalIntegrable).trans ?_
  · refine Eventually.of_forall fun u hu => ?_
    have hu' : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le,hu.2.trans hτ.2⟩
    have hp : 0 < 1-u := sub_pos.mpr (hu'.2.trans_lt h1)
    have hz := compact_remainder (U := U) hS hb hbs (hΓ u hu' τ ⟨hu.2,hτ.2⟩) (hR u hu')
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1-u)^(s-2))]
    refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
    calc
      _ ≤ (1-u)^(s-2) * (volume.real S *
          (L * (B * (1-u) * (C * M * (1-u)^(-δ))))) := by
        have : τ-u ≤ 1-u := sub_le_sub (hτ.2.trans h1.le) le_rfl
        gcongr
      _ = _ := by
        rw [show (1-u)^(s-1-δ) = (1-u)^(1 : ℝ) * (1-u)^(s-2) * (1-u)^(-δ) by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]
          congr 1
          ring, Real.rpow_one]
        unfold A
        ring
  · rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_one_sub_rpow_le hd (hτ.2.trans h1.le)) hA).trans ?_
    exact le_of_eq (by unfold A; ring)

#print axioms remainder_bound
end KineticRiesz.Pro.Propagator
end
