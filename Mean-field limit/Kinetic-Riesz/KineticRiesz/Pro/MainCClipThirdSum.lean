module
public import KineticRiesz.Pro.MainCDelete
public import KineticRiesz.Pro.MainCKept

/-! Line 233. Pass the per-scale bound on the clipped force, uniformly in time,
to the sum over any of the moving ranges (manuscript lines 3101–3109).
This argument needs no joint measurability in time. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {T : ℝ≥0}

theorem force_clip_sum_decay (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ)
    {ξ C c₂ γ : ℝ} {m : ℕ} (hc₂ : 0 < c₂) (hγ : 0 < γ)
    {D : ℕ → Finset ℕ} {S : (N : ℕ) → ℕ → ℝ × Config d N → ℝ}
    (h : ∀ᶠ N in atTop, ∀ n ∈ D N, (N:ℝ)^(-c₂) ≤ (2:ℝ)^(-(n:ℝ)) ∧
      ∀ t ∈ Icc (0:ℝ) T, Measurable (fun Z => S N n (t,Z)) ∧
      ∫⁻ Z, clipCostAt (amplitude ξ m n) (S N n (t,Z))
        (ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) Z) ∂prodLaw (f t) N ≤
          ENNReal.ofReal (C * (N:ℝ)^(-γ))) :
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z, ∑ n ∈ D N,
      clipCostAt (amplitude ξ m n) (S N n (t,Z))
        (ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) Z)
      ∂prodLaw (f t) N) atTop (𝓝 0) := by
  let U := fun (N n : ℕ) (t : ℝ) (Z : Config d N) =>
    if amplitude ξ m n < |S N n (t,Z)| then
      |ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) Z| else (0:ℝ)
  have he (N n : ℕ) (t : ℝ) (Z : Config d N) :
      clipCostAt (amplitude ξ m n) (S N n (t,Z))
        (ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) Z) = ‖U N n t Z‖ₑ := by
    unfold clipCostAt U
    rw [Real.enorm_of_nonneg (by split <;> positivity)]
  simp_rw [he]
  refine dyadic_decay_tendsto (U := U) (C := C) hc₂ hγ (p := 1) le_rfl hf₀ hsol ?_
  filter_upwards [h] with N hN
  intro n hn
  refine ⟨(hN n hn).1,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hg := (hsol.regular t ht).1
  have hk := (Kr_continuous hχ hK2.continuousOn (by positivity : 0 < (2:ℝ)^(-(n:ℝ)))).measurable
  have hf := measurable_fluct hg hk (measurable_force hg.continuous.measurable hk)
  obtain ⟨hS,hb⟩ := (hN n hn).2 t ht
  have hm : Measurable (U N n t) :=
    Measurable.ite (measurableSet_lt measurable_const hS.abs)
      (measurable_ustat hf).abs measurable_const
  rw [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
  simp_rw [he] at hb
  exact hb

#print axioms force_clip_sum_decay
end KineticRiesz.Pro.MainC
