module
public import KineticRiesz.Ext.KRDJ.Products
public import KineticRiesz.Ext.FExtend.Product
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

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

theorem dj_extension
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (hζ : ∀ N Z t φ, ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ)
    (hc : ∀ N t, Continuous (ηN N t))
    (hη : ∀ N t Z φ, ((ηN N t Z : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = configFluct f N t Z φ)
    (hbreak : Tendsto (fun N => Q N {z | ¬ SurvivesOn (newtonField K) T z}) atTop (𝓝 0))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → C(Icc (0:ℝ) T, Hq d q)}
    (hconv : TendstoInDistribution ζN atTop ζ Q P)
    (F0 : (N : ℕ) → Config d N → ℝ) (F : (N : ℕ) → ℝ → Config d N → ℝ)
    (Γ : (N : ℕ) → (m : ℕ) → (Fin m → ℝ) → Measure (Fin m → Config d N))
    (hQ : ∀ N, Q N = volume.withDensity (fun z => ENNReal.ofReal (F0 N z)))
    (hΓ : ∀ N, IsMultiTimeExtension K (F0 N) (F N) (Γ N))
    (m : ℕ) (t : Fin m → Icc (0:ℝ) T) (hm : 1 ≤ m) (hmono : StrictMono t)
    (φ : BoundedContinuousFunction (Fin m → Hq d q) ℝ) :
    Tendsto (fun N => ∫ Y, φ (fun j => ηN N (t j) (Y j)) ∂(Γ N m (fun j => (t j : ℝ))))
      atTop (𝓝 (∫ ω, φ (fun j => ζ ω (t j)) ∂P)) := by
  letI : MeasurableSpace (Hq d q) := borel _
  letI : BorelSpace (Hq d q) := ⟨rfl⟩
  let A (N : ℕ) := Γ N m (fun j => (t j : ℝ))
  have hA (N : ℕ) : IsFiniteMeasure (A N) :=
    (hΓ N).2.1 m _ hm (fun i j h => hmono h) (fun j => (t j).2.1)
  let H (N : ℕ) (Y : Fin m → Config d N) (j : Fin m) := ηN N (t j) (Y j)
  have hH (N : ℕ) : Continuous (H N) :=
    continuous_pi fun j => (hc N _).comp (continuous_apply j)
  let J (p : C(Icc (0:ℝ) T, Hq d q)) (j : Fin m) := p (t j)
  have hJ : Continuous J := continuous_pi fun j => continuous_eval_const _
  have hmeas := hJ.measurable.comp_aemeasurable hconv.aemeasurable_limit
  let μ (N : ℕ) := (A N).map (H N)
  let ν := P.map (J ∘ ζ)
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,preimage_univ,measure_univ]
  have hμ (N : ℕ) : IsFiniteMeasure (μ N) := by unfold μ; infer_instance
  have hprod (g : Fin m → BoundedContinuousFunction (Hq d q) ℝ) :
      Tendsto (fun N => ∫ y, ∏ j, g j (y j) ∂μ N) atTop (𝓝 (∫ y, ∏ j, g j (y j) ∂ν)) := by
    have hg : Continuous (fun y : Fin m → Hq d q => ∏ j, g j (y j)) :=
      continuous_finsetProd _ fun j _ => (g j).continuous.comp (continuous_apply j)
    let G := BoundedContinuousFunction.ofNormedAddCommGroup _ (hg.comp hJ)
      (∏ j, ‖g j‖) (fun p => by
        dsimp only [Function.comp_apply]
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
          (g j).norm_coe_le_norm _)
    have hG := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv.tendsto G
    change Tendsto (fun N => ∫ y, G y ∂(Q N).map (ζN N)) atTop
      (𝓝 (∫ y, G y ∂P.map ζ)) at hG
    rw [integral_map hconv.aemeasurable_limit G.continuous.aestronglyMeasurable] at hG
    have hZ (N : ℕ) : AEMeasurable (ζN N) (Q N) := hconv.1 N
    simp_rw [integral_map (hZ _) G.continuous.aestronglyMeasurable] at hG
    have hb : Tendsto (fun N => (Q N {z | ¬ SurvivesOn (newtonField K) T z}).toReal)
        atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbreak
      rw [ENNReal.toReal_zero] at h
      exact h
    have herr : Tendsto (fun N => (∫ y, ∏ j, g j (H N y j) ∂A N) -
        ∫ z, G (ζN N z) ∂Q N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have he := hb.const_mul (4 * ∏ j, ‖g j‖)
      rw [mul_zero] at he
      exact squeeze_zero (fun _ => norm_nonneg _) (fun N =>
        dj_test hK2 hKb hs hζ hc hη N (hQ N) (hΓ N) (hZ N) t hm hmono g) he
    unfold μ ν
    simp_rw [integral_map hmeas hg.aestronglyMeasurable,
      integral_map (hH _).measurable.aemeasurable hg.aestronglyMeasurable]
    have h := herr.add hG
    simp only [sub_add_cancel,zero_add] at h
    exact h
  have h := product_extension μ ν hprod φ
  unfold μ ν at h
  simp_rw [integral_map hmeas φ.continuous.aestronglyMeasurable,
    integral_map (hH _).measurable.aemeasurable φ.continuous.aestronglyMeasurable] at h
  exact h

#print axioms dj_extension
end KineticRiesz.Pro.Fluct
