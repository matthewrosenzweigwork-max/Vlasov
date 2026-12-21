module
public import KineticRiesz.Ext.KRDJ.Endpoint
public import KineticRiesz.Ext.KRDJFlow.Compare
public import KineticRiesz.Ext.KRTight.Permutation
public import KineticRiesz.Frozen.LaneC.ThmMain

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.DJ
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config
variable {d : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {q : ℝ}
    {s CK : ℝ} {f : ℝ → Phase d → ℝ}
    {ζN : (N : ℕ) → Config d N → C(Icc (0:ℝ) T, Hq d q)}
    {ηN : (N : ℕ) → Icc (0:ℝ) T → Config d N → Hq d q}
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]


theorem dj_test
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (hζ : ∀ N Z t φ, ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ)
    (hc : ∀ N t, Continuous (ηN N t))
    (hη : ∀ N t Z φ, ((ηN N t Z : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = configFluct f N t Z φ)
    (N : ℕ) {F0 : Config d N → ℝ} {F : ℝ → Config d N → ℝ}
    {Γ : (m : ℕ) → (Fin m → ℝ) → Measure (Fin m → Config d N)}
    (hQ : Q N = volume.withDensity (fun z => ENNReal.ofReal (F0 z)))
    (hΓ : IsMultiTimeExtension K F0 F Γ)
    (hz : AEMeasurable (ζN N) (Q N))
    {m : ℕ} (t : Fin m → Icc (0:ℝ) T) (hm : 1 ≤ m) (hmono : StrictMono t)
    (g : Fin m → BoundedContinuousFunction (Hq d q) ℝ) :
    ‖(∫ Y, ∏ j, g j (ηN N (t j) (Y j)) ∂Γ m (fun j => (t j : ℝ))) -
      ∫ z, ∏ j, g j (ζN N z (t j)) ∂Q N‖ ≤ 4 * (∏ j, ‖g j‖) *
      ((Q N) {z | ¬ SurvivesOn (newtonField K) T z}).toReal := by
  classical
  let h (j : Fin m) : BoundedContinuousFunction (Config d N) ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => (g j (ηN N (t j) z) : ℂ))
      (Complex.continuous_ofReal.comp ((g j).continuous.comp (hc N _))) ‖g j‖
      (fun _ => by rw [Complex.norm_real];exact (g j).norm_coe_le_norm _)
  have hs' (j : Fin m) (σ : Equiv.Perm (Fin N)) (Z : Config d N) :
      h j (Z ∘ σ) = h j Z := by
    change (g j (ηN N (t j) (Z ∘ σ)) : ℂ) = _
    rw [eta_perm_of_pairing hη]
    rfl
  have hb (j : Fin m) (z : Config d N) : ‖h j z‖ ≤ ‖g j‖ := by
    change ‖(g j (ηN N (t j) z) : ℂ)‖ ≤ _
    rw [Complex.norm_real]; exact (g j).norm_coe_le_norm _
  have h1 := product_comparison hK2 hKb hs (pullback hK2) hQ hΓ t hm hmono h hs' hb
  obtain ⟨hS,hp⟩ := measurable_particlePath (N := N) ((N:ℝ)-1)⁻¹ hK2 hKb hs T.2
  let u (z : Config d N) := ∏ j, h j (particlePath (newtonField K) T z (t j))
  let v (z : Config d N) := ∏ j, (g j (ζN N z (t j)) : ℂ)
  have hu : Measurable u :=
    Finset.measurable_prod _ fun j _ => (h j).continuous.measurable.comp (hp _)
  have hv : AEMeasurable v (Q N) := by
    have H : Continuous (fun p : C(Icc (0:ℝ) T, Hq d q) => ∏ j, (g j (p (t j)) : ℂ)) :=
      continuous_finsetProd _ fun j _ =>
        Complex.continuous_ofReal.comp ((g j).continuous.comp (continuous_eval_const _))
    exact H.measurable.comp_aemeasurable hz
  have hbu (z) : ‖u z‖ ≤ ∏ j, ‖g j‖ := by
    unfold u
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  have hbv (z) : ‖v z‖ ≤ ∏ j, ‖g j‖ := by
    unfold v
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => by
      rw [Complex.norm_real]; exact (g j).norm_coe_le_norm _)
  have he (z : Config d N) (hz : SurvivesOn (newtonField K) T z) : u z = v z := by
    have hz' : SurvivesUniquelyOn (newtonField K) T z :=
      (survivesUniquelyOn_iff ((N:ℝ)-1)⁻¹ hK2 hKb hs T z).mpr hz
    apply Finset.prod_congr rfl
    intro j _
    obtain ⟨ψ,hψ⟩ := exists_dense_schwartz d
    have e : ζN N z (t j) = ηN N (t j) (particlePath (newtonField K) T z (t j)) := by
      refine hq_eq_of_pairing ψ hψ _ _ (fun n => ?_)
      unfold KineticRiesz.Fluct.pairing
      rw [hζ,hη]
      simp only [empFluct,ite_eq_left hz']
      rfl
    rw [e]
    rfl
  have h2 := error_on_bad_set (Q:=Q N) hS hu.aestronglyMeasurable hv.aestronglyMeasurable
    (Eventually.of_forall hbu) (Eventually.of_forall hbv) (Eventually.of_forall he)
  rw [← dist_eq_norm] at h1 h2
  have h3 := (dist_triangle _ (∫ z, u z ∂Q N) _).trans (add_le_add h1 h2)
  rw [dist_eq_norm] at h3
  change ‖(∫ Y, ∏ j, (g j (ηN N (t j) (Y j)) : ℂ) ∂Γ m (fun j => (t j : ℝ))) -
    (∫ z, ∏ j, (g j (ζN N z (t j)) : ℂ) ∂Q N)‖ ≤
    2 * (∏ j, ‖g j‖) * ((Q N) {z | ¬ SurvivesOn (newtonField K) T z}).toReal +
    2 * (∏ j, ‖g j‖) * ((Q N) {z | ¬ SurvivesOn (newtonField K) T z}).toReal at h3
  simp_rw [← Complex.ofReal_prod, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real] at h3
  exact h3.trans_eq (by ring)
#print axioms dj_test
end KineticRiesz.Pro.Fluct
