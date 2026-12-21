module
public import KineticRiesz.Pro.PrManyAcceptKernel
public import KineticRiesz.Pro.ClassSample
public import KineticRiesz.Impl.LaneE.X5aMoll

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t s r E L η : ℝ} {side : Fin n → Fin q → ℕ}

theorem density_product_pi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {ρ : α → ℝ≥0∞}
    (hρ : Measurable ρ) [IsFiniteMeasure (ν.withDensity ρ)] (k : ℕ) :
    ((Measure.pi fun _ : Fin k => ν).withDensity (fun z => ∏ i, ρ (z i))) =
      Measure.pi (fun _ : Fin k => ν.withDensity ρ) := by
  classical
  refine (Measure.pi_eq fun U hU => ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hU)]
  simp_rw [withDensity_apply _ (hU _),← lintegral_indicator (hU _)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hU)]
  let f (i : Fin k) := (U i).indicator ρ
  let X (i : Fin k) (z : Fin k → α) := f i (z i)
  have hf (i) : Measurable (f i) := hρ.indicator (hU i)
  have hXi : iIndepFun X (Measure.pi fun _ : Fin k => ν) :=
    (restore_iIndep_pi ν k).comp f hf
  have hlin := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hXi
    (fun i => (hf i).comp (measurable_pi_apply i))
  have hv (i : Fin k) : (∫⁻ z, X i z ∂(Measure.pi fun _ : Fin k => ν)) = ∫⁻ z, f i z ∂ν := by
    have hm := measurePreserving_eval (μ := fun _ : Fin k => ν) i
    calc
      _ = ∫⁻ z, f i z ∂((Measure.pi fun _ : Fin k => ν).map fun a => a i) :=
        (lintegral_map (hf i) hm.measurable).symm
      _ = _ := congrArg (fun m : Measure α => ∫⁻ z, f i z ∂m) hm.map_eq
  have hlin' : (∫⁻ z, ∏ i, X i z ∂(Measure.pi fun _ : Fin k => ν)) =
      ∏ i, ∫⁻ z, f i z ∂ν :=
    hlin.trans (Finset.prod_congr rfl (fun i _ => hv i))
  refine (lintegral_congr fun z => ?_).trans hlin'
  by_cases hz : z ∈ univ.pi U
  · rw [Set.indicator_of_mem hz]
    exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (mem_univ_pi.mp hz i) ρ).symm
  · rw [Set.indicator_of_notMem hz]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hz (mem_univ_pi.mpr h))
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi ρ)).symm

theorem thin_one_eq (hb : BumpWith q hq c h μ) (hu : 0 < u) :
    (densMeas μ).withDensity (fun z => ENNReal.ofReal (retentionFactor μ u z)) = densMeas (kept μ u) := by
  unfold densMeas
  rw [← withDensity_mul _ (bump_contDiff hb (n := 0)).continuous.measurable.ennreal_ofReal
    (measurable_retentionFactor hb).ennreal_ofReal]
  congr 1
  funext z
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (bump_nonneg hb z),retentionFactor_mul hb hu]

theorem thin_prod_eq (hb : BumpWith q hq c h μ) (hu : 0 < u) (k : ℕ) :
    thinReps μ u (prodLaw μ k) = Measure.pi (fun _ : Fin k => densMeas (kept μ u)) := by
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hR : IsFiniteMeasure ((densMeas μ).withDensity (fun z => ENNReal.ofReal (retentionFactor μ u z))) := by
    apply isFiniteMeasure_of_le (densMeas μ)
    calc
      _ ≤ (densMeas μ).withDensity (fun _ => 1) :=
        withDensity_mono (ae_of_all _ fun z => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (retentionFactor_bounds hb hu z).2)
      _ = _ := withDensity_one
  unfold thinReps prodLaw
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (retentionFactor_bounds hb hu _).1)]
  rw [density_product_pi _ (measurable_retentionFactor hb).ennreal_ofReal,thin_one_eq hb hu]

theorem thin_prod_mass (hb : BumpWith q hq c h μ) (hu : 0 < u) :
    thinReps μ u (prodLaw μ k) univ = (ENNReal.ofReal (massKept μ u))^k := by
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hFi : IsFiniteMeasure (densMeas (kept μ u)) := by
    rw [← thin_one_eq hb hu]
    apply isFiniteMeasure_of_le (densMeas μ)
    calc
      _ ≤ (densMeas μ).withDensity (fun _ => 1) :=
        withDensity_mono (ae_of_all _ fun z => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (retentionFactor_bounds hb hu z).2)
      _ = _ := withDensity_one
  rw [thin_prod_eq hb hu,Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  have hi : Integrable (kept μ u) (volume : Measure (Phase d)) :=
    (kept_smooth hb u).continuous.integrable_of_hasCompactSupport (kept_support hb hu)
  rw [densMeas,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
      (shave_bounds hu (bump_nonneg hb z)).1)] <;> rfl

def selected (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N) (Z : Config d n) : Config d k :=
  fun i => Z (e (b i)).1

def selectedDisplay (hq : 2*q ≤ d) (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N)
    (p : Config d k × Config d N) : Config d k :=
  fun i => phaseRotation q hq (gridAngle (e (b i)).2) (p.1 i + p.2 (b i))

theorem selectedDisplay_meas (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N) :
    Measurable (selectedDisplay hq e b) :=
  measurable_pi_iff.mpr fun i => (KineticRiesz.Impl.LaneE.X5a.rotME q hq (gridAngle (e (b i)).2)).measurable.comp
    (((measurable_pi_apply _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd))

/-- Discard the acceptance components at unobserved representatives. Injectivity
of the selected grid list is the only input; the original center law is arbitrary. -/
theorem thin_selected_map_le (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N)
    (hsel : Function.Injective (fun i => (e (b i)).1))
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (R : Measure (Config d n)) :
    (thinReps μ u R).map (selected e b) ≤ thinReps μ u (R.map (selected e b)) := by
  have hm : Measurable (selected (d := d) e b) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e (b i)).1
  let g : Fin k ↪ Fin n := ⟨fun i => (e (b i)).1,hsel⟩
  unfold thinReps
  have hw : Measurable (fun z : Config d k => ENNReal.ofReal (∏ i, retentionFactor μ u (z i))) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun i _ => (measurable_retentionFactor hb).comp (measurable_pi_apply i))
  have hpush := map_density_pullback R hm hw
  rw [← hpush]
  refine Measure.map_mono (withDensity_mono (ae_of_all _ fun Z => ENNReal.ofReal_le_ofReal ?_)) hm
  let v := fun j : Fin n => retentionFactor μ u (Z j)
  change ∏ j, v j ≤ ∏ i, v (g i)
  rw [← Finset.prod_map]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
    (fun i _ => (retentionFactor_bounds hb hu (Z i)).1)
    (fun i _ _ => (retentionFactor_bounds hb hu (Z i)).2)

end KineticRiesz.Pro.PrMany
