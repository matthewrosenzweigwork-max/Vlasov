module
public import KineticRiesz.Impl.LaneH.SlowUltra.ShiftEntropy
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveSmoothLaw
public import KineticRiesz.Impl.LaneH.SlowUltra.ShiftGeometry

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff
variable {d N : ℕ}

theorem measurable_shifted_family (P : Measure (Config d N)) [SFinite P] :
    Measurable (fun u : Phase d => P.map (shiftConfig u)) := by
  have hm : Measurable (fun p : Phase d × Config d N => shiftConfig p.1 p.2) :=
    measurable_pi_iff.2 (fun i => ((measurable_pi_apply i).comp measurable_snd).add measurable_fst)
  exact Measure.measurable_of_measurable_coe _ (fun S hS => by
    simp_rw [Measure.map_apply (measurePreserving_shiftConfig _).measurable hS]
    exact measurable_measure_prodMk_left (hm hS))

theorem sharedShiftLaw_prob_sym (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hP : IsSymmetric P) (R : Measure (Phase d)) [IsProbabilityMeasure R] :
    IsProbabilityMeasure (sharedShiftLaw P R) ∧ IsSymmetric (sharedShiftLaw P R) := by
  have hm := measurable_shifted_family P
  have hF (u : Phase d) : IsProbabilityMeasure (P.map (shiftConfig u)) :=
    (Measure.isProbabilityMeasure_map_iff (measurePreserving_shiftConfig u).measurable.aemeasurable).2 inferInstance
  rw [sharedShiftLaw_eq_bind]
  refine ⟨⟨?_⟩,bind_isSymmetric R hm ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    have he (u : Phase d) : P.map (shiftConfig u) univ = 1 := have := hF u; measure_univ
    simp only [he,lintegral_const,measure_univ,mul_one]
  · intro u
    exact map_isSymmetric_of_equivariant hP (measurePreserving_shiftConfig u).measurable (fun _ _ => rfl)

theorem sharedShiftLaw_eq_integral (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (R : Measure (Phase d)) [IsProbabilityMeasure R] {v : Config d N → ℝ} (hv : Measurable v)
    (hI : Integrable v (sharedShiftLaw P R)) :
    (∫ Z,v Z ∂sharedShiftLaw P R) = ∫ u, (∫ Z, v (shiftConfig u Z) ∂P) ∂R := by
  have hS : Measurable (fun p : Config d N × Phase d => shiftConfig p.2 p.1) :=
    measurable_pi_iff.2 (fun i => ((measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  unfold sharedShiftLaw at hI ⊢
  rw [integral_map hS.aemeasurable hv.aestronglyMeasurable]
  exact integral_prod_symm _ ((integrable_map_measure hv.aestronglyMeasurable hS.aemeasurable).1 hI)

theorem sharedShiftLaw_eval (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (R : Measure (Phase d)) [IsProbabilityMeasure R] (i : Fin N) :
    (sharedShiftLaw P R).map (Function.eval i) =
      ((P.map (Function.eval i)).prod R).map (fun p : Phase d × Phase d => p.1+p.2) := by
  have hS : Measurable (fun p : Config d N × Phase d => shiftConfig p.2 p.1) :=
    measurable_pi_iff.2 (fun i => ((measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  have hAdd : Measurable (fun p : Phase d × Phase d => p.1+p.2) := measurable_fst.add measurable_snd
  unfold sharedShiftLaw
  rw [Measure.map_map (measurable_pi_apply i) hS]
  conv_rhs =>
    rw [← Measure.map_id (μ := R),Measure.map_prod_map P R (measurable_pi_apply i) measurable_id,
        Measure.map_map hAdd ((measurable_pi_apply i).prodMap measurable_id)]
  rfl

theorem sharedShiftLaw_dom_volume (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (R : Measure (Phase d)) [IsProbabilityMeasure R] {C : ℝ≥0∞}
    (hdom : P ≤ C • volume) : sharedShiftLaw P R ≤ C • volume := by
  rw [sharedShiftLaw_eq_bind]
  exact bind_le_smul_volume (measurable_shifted_family P)
    (ae_of_all _ fun u => map_to_volume_dom (measurePreserving_shiftConfig u) hdom)

theorem sharedShiftLaw_everyLabel (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (R : Measure (Phase d)) [IsProbabilityMeasure R] {K : Set (Phase d)} (hK : IsCompact K)
    (hP : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) {r : ℝ} (hR : ∀ᵐ u ∂R, ‖u‖ ≤ r) :
    ∀ᵐ Z ∂sharedShiftLaw P R, Z ∈ everyLabel N (shiftEnvelope K r) := by
  have hS : Measurable (fun p : Config d N × Phase d => shiftConfig p.2 p.1) :=
    measurable_pi_iff.2 (fun i => ((measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  rw [sharedShiftLaw,ae_map_iff hS.aemeasurable]
  · filter_upwards [QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst : QuasiMeasurePreserving Prod.fst (P.prod R) P) hP,
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd : QuasiMeasurePreserving Prod.snd (P.prod R) R) hR] with p h1 h2 i
    exact shiftEnvelope_mem_of_add (h1 i) h2
  · exact measurable_everyLabel (shiftEnvelope_compact hK r).isClosed.measurableSet N

theorem sharedShiftLaw_kl_upper {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {K : Set (Phase d)} (hK : MeasurableSet K) {B : ℝ} (hB : 1 ≤ B)
    (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) (R : Measure (Phase d)) [IsProbabilityMeasure R]
    (hR : ∀ᵐ u ∂R, ∀ z ∈ K, f z ≤ B*f (z+u)) :
    klDiv (sharedShiftLaw P R) (prodLaw f N) ≤
      klDiv P (prodLaw f N) + ENNReal.ofReal ((N:ℝ)*Real.log B) := by
  have hQ := LaneE.prodLaw_isProbabilityMeasure hf N
  let F := fun u : Phase d => P.map (shiftConfig u)
  have hPm (u : Phase d) : IsProbabilityMeasure (F u) :=
    (Measure.isProbabilityMeasure_map_iff (measurePreserving_shiftConfig u).measurable.aemeasurable).2 inferInstance
  let κ := probKernelOfFamily F (measurable_shifted_family P) hPm
  have hκ := probKernelOfFamily_markov F (measurable_shifted_family P) hPm
  have he : sharedShiftLaw P R = (R ⊗ₘ κ).snd := by
    rw [sharedShiftLaw_eq_bind,Measure.snd_compProd]
    rfl
  have hk := klDiv_joint_le_conditional_average R κ (prodLaw f N)
    (hR.mono fun u hu => shiftConfig_klDiv_upper hf hfm hK u hB hu P hP)
  have hm := klDiv_map_le (R ⊗ₘ κ) (R.prod (prodLaw f N)) measurable_snd
  rw [← Measure.snd,← Measure.snd,Measure.snd_prod,← he] at hm
  rw [lintegral_const,measure_univ,mul_one] at hk
  exact hm.trans hk

theorem sharedShiftLaw_marg_kl_upper {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {K : Set (Phase d)} (hK : MeasurableSet K) {B : ℝ} (hB : 1 ≤ B)
    {k : ℕ} (hk : k ≤ N) (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) (R : Measure (Phase d)) [IsProbabilityMeasure R]
    (hR : ∀ᵐ u ∂R, ∀ z ∈ K, f z ≤ B*f (z+u)) :
    klDiv (margLE k hk (sharedShiftLaw P R)) (prodLaw f k) ≤
      klDiv (margLE k hk P) (prodLaw f k) + ENNReal.ofReal ((k:ℝ)*Real.log B) := by
  have : IsProbabilityMeasure (margLE k hk P) := by unfold margLE; infer_instance
  rw [sharedShiftLaw_marg]
  exact sharedShiftLaw_kl_upper hf hfm hK hB _ (margLE_everyLabel hK hP k hk) R hR

end KineticRiesz.Impl.LaneH.SlowUltra
