module
public import KineticRiesz.Pro.PrManyAssembly
public import KineticRiesz.Pro.PrManyMass
public import KineticRiesz.Pro.ThMainAdm
public import KineticRiesz.Pro.ClassTrimRates

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c t : ℝ} {side : Fin n → Fin q → ℕ}

theorem raw_support_from_dom (hb : BumpWith q hq c h μ) {R : Measure (Config d n)}
    {C : ℝ≥0∞} (hR : ∀ i, R.map (fun z => z i) ≤ C • densMeas μ) :
    ∃ B : ℝ, ∀ᵐ z ∂R, ∀ i, ‖z i‖ ≤ B := by
  obtain ⟨B,hB⟩ := bump_exists_radius hb
  have hm := (bump_contDiff hb (n := 0)).continuous.measurable.ennreal_ofReal
  have hμ : ∀ᵐ z ∂densMeas μ, ‖z‖ ≤ B := by
    unfold densMeas
    rw [ae_withDensity_iff hm]
    exact ae_of_all _ fun z hz => le_of_not_gt fun hh => hz (by rw [hB z hh,ENNReal.ofReal_zero])
  refine ⟨B,ae_all_iff.mpr fun i => ?_⟩
  have he := (restore_ac_of_le_smul (hR i)).ae_le hμ
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable he

theorem experiment_injective (hd : 1 ≤ d) (e : Fin N ≃ Vertex side)
    {R : Measure (Config d n)} [IsProbabilityMeasure R]
    {f : Config d N → ℝ} (hf : GoodNoise e t f) {B : ℝ} (hB : ∀ᵐ z ∂R, ∀ i, ‖z i‖ ≤ B) :
    ∀ᵐ ξ ∂rawExperiment e R f, Function.Injective (fun a => (arrayMap hq ξ a).1) := by
  obtain ⟨fA,-,-,-,he⟩ := rawExperiment_smooth (hq := hq) e hf hB
  have hA : ∀ᵐ Z ∂(rawExperiment e R f).map (labelled hq e), NoCollision Z := by
    rw [he]
    have hac : configMeas fA ≪ (volume : Measure (Config d N)) :=
      withDensity_absolutelyContinuous _ _
    exact hac.ae_le (ae_iff.mpr (KineticRiesz.Impl.LaneG.Failure.volume_collision hd))
  filter_upwards [ae_of_ae_map (labelled_measurable hq e).aemeasurable hA] with ξ hξ
  intro a b hab
  obtain ⟨i,rfl⟩ := e.surjective a
  obtain ⟨j,rfl⟩ := e.surjective b
  exact congrArg e (by_contra fun hij => hξ i j hij hab)

theorem raw_experiment_prob (e : Fin N ≃ Vertex side)
    {R : Measure (Config d n)} [IsProbabilityMeasure R] {f : Config d N → ℝ}
    (hf : GoodNoise e t f) : IsProbabilityMeasure (rawExperiment e R f) := by
  have h := hf.2.2.2.1
  unfold rawExperiment
  exact (Measure.isProbabilityMeasure_map_iff (latent_meas e).aemeasurable).2 inferInstance

/-- Eventual noise and input-representative law suffice for the literal th:class input.
For small N the already proved collision-free dummy fills the dependent data type. -/
theorem admissible_raw_extend (hd : 1 ≤ d) (hq0 : 0 < q) {θ : ℝ} {nG : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {P : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    (hgood : ∀ᶠ N in atTop, IsProbabilityMeasure (P N) ∧
      (∀ᵐ ξ ∂P N, Function.Injective (fun a => (arrayMap hq ξ a).1)) ∧
      (∀ᵐ ξ ∂P N, NoiseOK θ ξ.2.1 ξ.2.2)) :
    ∃ Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N)),
      AdmData hq θ nG side Ξ ∧ ∀ᶠ N in atTop, Ξ N = P N := by
  classical
  choose x hx using fun N => KineticRiesz.Pro.ThMain.dummy hd hq (side N)
  let good (N : ℕ) := IsProbabilityMeasure (P N) ∧
    ∀ᵐ ξ ∂P N, Function.Injective (fun a => (arrayMap hq ξ a).1)
  let Ξ (N : ℕ) := if good N then P N else Measure.dirac (x N)
  have hEq : ∀ᶠ N in atTop, Ξ N = P N := hgood.mono fun N hN => if_pos ⟨hN.1,hN.2.1⟩
  refine ⟨Ξ,⟨?_,?_,?_,fun hz => absurd hz hq0.ne'⟩,hEq⟩
  · intro N
    unfold Ξ
    split
    · rename_i hN
      exact hN.1
    · infer_instance
  · intro N
    unfold Ξ
    split
    · rename_i hN
      exact hN.2
    · have hm : MeasurableSet {ξ : DataSp d q (nG N) (side N) |
          Function.Injective (fun a => (arrayMap hq ξ a).1)} := by
        simp only [Function.Injective,Set.ofPred_forall]
        refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab,imp_false]
          exact (measurableSet_eq_fun (KineticRiesz.Pro.ThMain.array_vertex_meas hq a).fst (KineticRiesz.Pro.ThMain.array_vertex_meas hq b).fst).compl
      exact (ae_dirac_iff hm).mpr (hx N)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hEq,hgood] with N hn hg
    rw [hn]
    exact (ae_iff.mp hg.2.2).symm

theorem smooth_proc_tv {nG : ℕ → ℕ}
    {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    (P : (N : ℕ) → Measure (DataSp d q (nG N) (sd N)))
    (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (hR : ∀ N, (P N).map Prod.fst ≤ R N)
    (hm : Tendsto (fun N => P N univ) atTop (𝓝 1)) :
    Tendsto (fun N => etvDist (((P N) univ)⁻¹ • (P N).map Prod.fst) (R N)) atTop (𝓝 0) := by
  have hmaps (N : ℕ) : (P N).map Prod.fst univ = P N univ :=
    (Measure.map_apply measurable_fst MeasurableSet.univ).trans (by simp)
  have hh := tv_retained_limit R (fun N => (P N).map Prod.fst) hR (by simpa only [hmaps] using hm)
  simpa only [hmaps] using hh

end KineticRiesz.Pro.PrMany
