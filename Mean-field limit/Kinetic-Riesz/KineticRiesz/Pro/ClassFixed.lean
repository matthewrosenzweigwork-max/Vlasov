module
public import KineticRiesz.Pro.ClassRegular
public import KineticRiesz.Pro.ClassFew
public import KineticRiesz.Pro.ThMainRestore
public import KineticRiesz.Impl.LaneG.FailEntSymm

/-! Representative, pair and one-particle bounds on the actual experiment. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneG.FailEnt
attribute [local instance] phaseHaar configHaar
variable {d q n N k m : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {u c t : ℝ}
variable {side : Fin n → Fin q → ℕ} (e : Fin N ≃ Vertex side)
variable {f : Config d N → ℝ}

theorem raw_experiment (hN : 1 ≤ N) (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u) (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2) :
    ThMain.rawQ μ (massKept μ u) (arrayLaw hq N (experiment e μ u f)) := by
  obtain ⟨A,hs,hc,hn,he⟩ := smooth_display e hb hu hM hf
  have := experiment_prob e hb hu hM hf
  have hm : Measurable (labelled hq e) := labelled_measurable hq e
  have : IsProbabilityMeasure ((experiment e μ u f).map (labelled hq e)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hEq : configMeas (symmDens A) = arrayLaw hq N (experiment e μ u f) := by
    rw [array_symm e, he]
    exact (symmLaw_withDensity_ofReal symmetric_volume hs.continuous.measurable hn).symm
  obtain ⟨hs',hc'⟩ := smooth_relabel hs hc
  refine ⟨hN, symmDens A,?_,?_,hs',hc',symmDens_nonneg hn,hEq,?_⟩
  · rw [hEq,array_symm e]; exact isProbabilityMeasure_symmLaw _
  · rw [hEq,array_symm e]; exact isSymmetric_symmLaw _
  · rw [hEq]
    exact array_first e hS hb hu hM hf ht hmargin _

theorem experiment_noise {θ : ℝ} (hf : GoodNoise e t f) (ht : 0 < t)
    (hsmall : 2*t ≤ Real.exp (-(n:ℝ)^θ)) (r : Phase d → ℝ) (u : ℝ) :
    ∀ᵐ ξ ∂experiment e r u f, NoiseOK θ ξ.2.1 ξ.2.2 := by
  let B := {ξ : DataSp d q n side | NoiseOK θ ξ.2.1 ξ.2.2}
  have hm : MeasurableSet B := by
    unfold B NoiseOK
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_fun_sum
    intro k _
    have hc := (KineticRiesz.Impl.LaneA.ThClassBetween.dftL (d := d) k).continuous_of_finiteDimensional
    have h1 : Measurable (fun x : DataSp d q n side => ‖gridDFT (x.2.1 i) k‖) :=
      hc.norm.measurable.comp (by fun_prop : Measurable (fun x : DataSp d q n side => x.2.1 i))
    have h2 : Measurable (fun x : DataSp d q n side => ‖gridDFT (x.2.2 i) k‖) :=
      hc.norm.measurable.comp (by fun_prop : Measurable (fun x : DataSp d q n side => x.2.2 i))
    exact measurable_const.mul ((measurable_const.mul h1).add h2)
  refine (ae_map_iff (latent_meas e).aemeasurable hm).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (config_supported hf.1.continuous.measurable)]
    with p hp
  have hpad : pad (Module.finrank ℝ (Config d N)) ≤ 1 := by
    unfold pad
    rw [div_le_iff₀ (by positivity)]
    simp
  exact gauge_noise e p.2 (((hf.2.2.2.2.1 _ hp).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) ht.le)).trans hsmall)

theorem experiment_rep_bound (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u) (hf : GoodNoise e t f)
    (hl : 1 / 2 ≤ massKept μ u ^ n) :
    (experiment e μ u f).map Prod.fst ≤ (2 : ℝ≥0∞) • prodLaw μ n := by
  have hg := twist_good hb hu hM (0 : Fin n → Fin q → ℝ) 0
    (fun _ _ => by simp; positivity)
  have he : twist hq (0 : Fin n → Fin q → ℝ) 0 = id := by
    funext z i
    simp [twist,phaseRotation,KineticRiesz.Impl.LaneA.ThClassWithinGrid.rot_zero]
  rw [he,Measure.map_id] at hg
  rw [experiment_reps e μ u hf]
  apply hg.trans
  have hle : (ENNReal.ofReal (massKept μ u)⁻¹)^n ≤ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), inv_pow]
    exact (ENNReal.ofReal_le_ofReal (show (massKept μ u ^ n)⁻¹ ≤ 2 by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith)).trans (by norm_num)
  exact fun s => mul_le_mul_left hle _

end KineticRiesz.Pro.Class
