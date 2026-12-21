module

public import KineticRiesz.Ext.KRDJFlow.ProductBound
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weak and classical multitime laws agree on complex product tests up to
the mass of initial configurations failing to survive. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config


theorem error_on_bad_set {E : Type} [MeasurableSpace E] {Q : Measure E} [IsFiniteMeasure Q]
    {A : Set E} (hA : MeasurableSet A) {u v : E → ℂ} {M : ℝ}
    (hu : AEStronglyMeasurable u Q) (hv : AEStronglyMeasurable v Q)
    (hbu : ∀ᵐ z ∂Q, ‖u z‖ ≤ M) (hbv : ∀ᵐ z ∂Q, ‖v z‖ ≤ M)
    (he : ∀ᵐ z ∂Q, z ∈ A → u z = v z) :
    ‖(∫ z, u z ∂Q) - ∫ z, v z ∂Q‖ ≤ 2 * M * (Q Aᶜ).toReal := by
  have hiu : Integrable u Q := (integrable_const M).mono' hu hbu
  have hiv : Integrable v Q := (integrable_const M).mono' hv hbv
  rw [← integral_sub hiu hiv]
  have hib : Integrable (Aᶜ.indicator fun _ : E => 2 * M) Q :=
    (integrable_const _).indicator hA.compl
  refine le_trans (norm_integral_le_of_norm_le hib ?_) (le_of_eq ?_)
  · filter_upwards [hbu,hbv,he] with z hzu hzv hze
    by_cases hz : z ∈ A
    · rw [indicator_of_notMem (show z ∉ Aᶜ from not_not.mpr hz),hze hz,sub_self,norm_zero]
    rw [indicator_of_mem (show z ∈ Aᶜ from hz),two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hzu hzv)
  · rw [integral_indicator hA.compl, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]

theorem initial_density_integral {F0 : Config d N → ℝ} (hi : Integrable F0)
    (hn : 0 ≤ᵐ[volume] F0) (u : Config d N → ℂ) :
    (∫ z, u z ∂(volume.withDensity (fun z => ENNReal.ofReal (F0 z)))) =
      ∫ z, u z * (F0 z : ℂ) := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hn] with z hz
  rw [ENNReal.toReal_ofReal hz,Complex.real_smul,mul_comm]

theorem product_comparison {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T : ℝ}
    (hweak : WeakTrace (N := N) K T)
    {F0 : Config d N → ℝ} {F : ℝ → Config d N → ℝ}
    {Γ : (m : ℕ) → (Fin m → ℝ) → Measure (Fin m → Config d N)}
    {Q : Measure (Config d N)} [IsProbabilityMeasure Q]
    (hQ : Q = volume.withDensity (fun z => ENNReal.ofReal (F0 z)))
    (hΓ : IsMultiTimeExtension K F0 F Γ)
    {m : ℕ} (t : Fin m → Icc (0:ℝ) T) (hm : 1 ≤ m) (hmono : StrictMono t)
    (h : Fin m → BoundedContinuousFunction (Config d N) ℂ)
    (hsymm : ∀ j (σ : Equiv.Perm (Fin N)) Z, h j (Z ∘ σ) = h j Z)
    {B : Fin m → ℝ} (hb : ∀ j z, ‖h j z‖ ≤ B j) :
    ‖(∫ Y, ∏ j, h j (Y j) ∂Γ m (fun j => (t j : ℝ))) -
      ∫ z, ∏ j, h j (particlePath (newtonField K) T z (t j)) ∂Q‖ ≤
        2 * (∏ j, B j) * (Q {z | ¬ SurvivesOn (newtonField K) T z}).toReal := by
  let τ := fun j => (t j : ℝ)
  have ht : ∀ j, 0 ≤ τ j := fun j => (t j).2.1
  have hτ : StrictMono τ := fun _ _ hij => hmono hij
  let j₀ : Fin m := ⟨0,hm⟩
  obtain ⟨Φ,_,hΦ,hid⟩ := hΓ.2.2.2.2.2 m τ h hm hτ ht hsymm
  have hu : AEStronglyMeasurable (Φ j₀ 0) volume := ((hΦ j₀).2.2.2.1 0 (ht j₀)).1
  have hA : Q ≪ volume := by
    rw [hQ]
    exact withDensity_absolutelyContinuous _ _
  have hchange : (∫ z, Φ j₀ 0 z ∂Q) = ∫ z, Φ j₀ 0 z * (F0 z : ℂ) := by
    rw [hQ]
    exact initial_density_integral hΓ.1.1.1.1 hΓ.1.2.2.2.1 _
  have hT : 0 ≤ T := (t j₀).2.1.trans (t j₀).2.2
  obtain ⟨hS,hp⟩ := measurable_particlePath (N := N) ((N:ℝ)-1)⁻¹ hK2 hKb hs hT
  have hv : Measurable (fun z => ∏ j, h j (particlePath (newtonField K) T z (t j))) :=
    Finset.measurable_prod _ fun j _ => (h j).continuous.measurable.comp (hp _)
  have hbu := backward_bound hm hτ ht h hΦ hb
  have he := survivor_product hK2 hKb hs hweak hm hτ (fun j => (t j).2) h hΦ
  have hbv : ∀ z, ‖∏ j, h j (particlePath (newtonField K) T z (t j))‖ ≤ ∏ j, B j := by
    intro z
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  rw [hid,← hchange]
  exact error_on_bad_set hS (hu.mono_ac hA) hv.aestronglyMeasurable
    (hA.ae_le hbu) (Eventually.of_forall hbv) (hA.ae_le he)

#check product_comparison
#print axioms product_comparison
end KineticRiesz.Pro.DJ
