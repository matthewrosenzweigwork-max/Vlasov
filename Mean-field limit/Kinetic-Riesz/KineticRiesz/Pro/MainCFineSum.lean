module
public import KineticRiesz.Pro.MainCKept
public import KineticRiesz.Impl.LaneE.CriterionStop

/-! Summation of dyadic material-derivative errors on an interval of retained
scales, manuscript lines 3100–3116. The constant can depend on parameters
chosen before N. No assumption of joint measurability in time is needed. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Fine
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {T : ℝ≥0}

theorem material_meas (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (S : ℝ × Config d N → ℝ) (t : ℝ) :
    Measurable (material K S t) :=
  (measurable_fderiv_apply_field S (measurable_pairField ((N:ℝ)-1)⁻¹ hK2)).comp
    (measurable_const.prodMk measurable_id)

theorem sum_interval (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ)
    {C c₁ c₂ γ : ℝ} {i N₀ : ℕ} (hc₂ : 0 < c₂) (hγ : 0 < γ)
    {S : (N : ℕ) → ℕ → ℝ × Config d N → ℝ}
    (h : ∀ᶠ N : ℕ in atTop, 2 ≤ N → ∀ n : ℕ, i ≤ n →
      (N:ℝ)^(-c₂) ≤ (2:ℝ)^(-(n:ℝ)) → (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₁) →
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∫⁻ z,
      ‖ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) z - material K (S N n) t z‖ₑ
        ∂prodLaw (f t) N ≤ ENNReal.ofReal (C * (N:ℝ)^(-γ))) :
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₂ \ kept i N₀ N c₁,
      ‖ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) z - material K (S N n) t z‖ₑ
      ∂prodLaw (f t) N) atTop (𝓝 0) := by
  let U := fun (N n : ℕ) (t : ℝ) (z : Config d N) =>
    ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) z - material K (S N n) t z
  refine dyadic_decay_tendsto (U := U) (C := C) hc₂ hγ (p := 1) le_rfl hf₀ hsol ?_
  filter_upwards [h] with N hN
  intro n hn
  obtain ⟨hn₂,hn₁⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨h2,h0,hi,hr₂⟩ := mem_kept.mp hn₂
  have hr₁ : (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₁) :=
    lt_of_not_ge fun he => hn₁ (mem_kept.mpr ⟨h2,h0,hi,he⟩)
  refine ⟨hr₂,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,hN h2 n hi hr₂ hr₁] with t ht hb
  have hg := (hsol.regular t ht).1
  have hk := (Kr_continuous hχ hK2.continuousOn (by positivity : 0 < (2:ℝ)^(-(n:ℝ)))).measurable
  have hf := measurable_fluct hg hk (measurable_force hg.continuous.measurable hk)
  have hm : Measurable (U N n t) :=
    (measurable_ustat hf).sub (material_meas hK2 (S N n) t)
  rw [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
  exact hb

#print axioms material_meas
#print axioms sum_interval
end KineticRiesz.Pro.MainC.Fine
