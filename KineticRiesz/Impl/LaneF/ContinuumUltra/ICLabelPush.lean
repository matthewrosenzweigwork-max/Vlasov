module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICRestrictedDensity
public import KineticRiesz.Impl.LaneK.X7gJoint
public import KineticRiesz.Impl.LaneK.X7gGP5a

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric Filter KineticRiesz
open KineticRiesz.Impl.LaneI.X7gIC5 KineticRiesz.Impl.LaneK.X7gJoint KineticRiesz.Impl.LaneK.X7gGP5a
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The spatial density of a restricted pushforward in the nonnegative form used by Tonelli. -/
@[expose] def labelDensityE (A : Set (Phase d)) (f₀ : Phase d → ℝ) (Yi : ℝ → Phase d → Phase d)
    (t : ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (A.indicator f₀ (Yi t (x, v)))

theorem measurable_labelDensityE {A : Set (Phase d)} (hA : MeasurableSet A)
    {f₀ : Phase d → ℝ} (hf0 : Measurable f₀) {Yi : ℝ → Phase d → Phase d}
    (hYi : Measurable (Function.uncurry Yi)) :
    Measurable (Function.uncurry (labelDensityE A f₀ Yi)) := by
  have hY : Measurable (fun p : (ℝ × Pos d) × Pos d => Yi p.1.1 (p.1.2, p.2)) :=
    hYi.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Pos d => (p.1.1, (p.1.2, p.2)))
  exact ((hf0.indicator hA).ennreal_ofReal.comp hY).lintegral_prod_right'

theorem labelDensityE_eq_ofReal {A : Set (Phase d)} {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) {Yi : ℝ → Phase d → Phase d} {t : ℝ} {x : Pos d}
    (hi : Integrable (fun v => A.indicator f₀ (Yi t (x, v)))) :
    labelDensityE A f₀ Yi t x = ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi 0 t) x) := by
  have he : (fun v => labelDensity A f₀ Yi 0 t (x, v)) =
      (fun v => A.indicator f₀ (Yi t (x, v))) := by
    funext v
    simp [labelDensity, galShift]
  rw [spatialDensity, he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun v => indicator_nonneg (fun z _ => hf0 z) (Yi t (x, v)))]
  rfl

/-- Pushforward of the original labels, tested against every nonnegative measurable spatial
observable. This gives both the conserved submass and each interaction integral. -/
theorem labelDensityE_test {A : Set (Phase d)} (hA : MeasurableSet A)
    {f₀ : Phase d → ℝ} (hf0 : Measurable f₀) {Y Yi : ℝ → Phase d → Phase d}
    {t : ℝ} (hYi : Measurable (Yi t)) (hinv : Function.LeftInverse (Yi t) (Y t))
    (hY : MeasurableEmbedding (Y t)) (hmp : MeasurePreserving (Y t) volume volume)
    {ψ : Pos d → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, labelDensityE A f₀ Yi t x * ψ x =
      ∫⁻ z in A, ENNReal.ofReal (f₀ z) * ψ (Y t z).1 := by
  let G := fun w : Phase d => ENNReal.ofReal (A.indicator f₀ (Yi t w))
  have hG : Measurable G := (hf0.indicator hA).ennreal_ofReal.comp hYi
  calc ∫⁻ x, labelDensityE A f₀ Yi t x * ψ x
      = ∫⁻ x, ∫⁻ v, G (x, v) * ψ x := by
        refine lintegral_congr fun x => ?_
        exact (lintegral_mul_const (ψ x) (hG.comp measurable_prodMk_left)).symm
    _ = ∫⁻ w : Phase d, G w * ψ w.1 := by
        rw [Measure.volume_eq_prod]
        exact (lintegral_prod _ ((hG.mul (hψ.comp measurable_fst)).aemeasurable)).symm
    _ = ∫⁻ z, G (Y t z) * ψ (Y t z).1 :=
        (hmp.lintegral_comp_emb hY _).symm
    _ = ∫⁻ z in A, ENNReal.ofReal (f₀ z) * ψ (Y t z).1 := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun z => ?_
        simp only [G, hinv z]
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz, indicator_of_mem hz]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.ofReal_zero, zero_mul]

theorem labelDensityE_add_compl {A : Set (Phase d)} (hA : MeasurableSet A)
    {f₀ : Phase d → ℝ} (hf0m : Measurable f₀) {Yi : ℝ → Phase d → Phase d}
    {t : ℝ} (hYi : Measurable (Yi t)) (x : Pos d) :
    labelDensityE A f₀ Yi t x + labelDensityE Aᶜ f₀ Yi t x =
      ∫⁻ v, ENNReal.ofReal (f₀ (Yi t (x, v))) := by
  unfold labelDensityE
  rw [← lintegral_add_left (f := fun v => ENNReal.ofReal (A.indicator f₀ (Yi t (x, v))))
    ((hf0m.indicator hA).ennreal_ofReal.comp (hYi.comp measurable_prodMk_left))]
  refine lintegral_congr fun v => ?_
  by_cases hv : Yi t (x, v) ∈ A
  · rw [indicator_of_mem hv, indicator_of_notMem (show Yi t (x, v) ∉ Aᶜ from fun h => h hv), ENNReal.ofReal_zero,
      add_zero]
  · rw [indicator_of_notMem hv, indicator_of_mem (show Yi t (x, v) ∈ Aᶜ from hv), ENNReal.ofReal_zero,
      zero_add]

/-- Fix a continuous representative of the force along the checked characteristics, then Tonelli
exchanges the original-label and time integrals. No spatial differentiability of a label cutoff
is needed. -/
theorem label_time_cost {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hfm : Measurable f₀) (hf0 : ∀ z, 0 ≤ f₀ z)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {A : Set (Phase d)} (_hA : MeasurableSet A) :
    ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in A, ENNReal.ofReal (f₀ z) *
        ENNReal.ofReal ‖rieszFieldSmooth s (f t) (Φ t z).1‖ =
      ∫⁻ z in A, ENNReal.ofReal (accel s f Φ b z * f₀ z) := by
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  let K : ℝ × Pos d → Pos d := fun p => rieszFieldSmooth s (f (pr b hb p.1)) p.2
  let X : ℝ × Phase d → Pos d := fun p => (Φ (pr b hb p.1) p.2).1
  let E : ℝ × Phase d → ℝ := fun p => ‖K (p.1, X p)‖
  have hK : Continuous K := continuous_field_pr hs0 hsd hb hf
  have hΦu : Continuous (fun p : ℝ × Phase d => Φ (pr b hb p.1) p.2) :=
    continuous_charFlow_joint hr hb hf hΦ
  have hX : Continuous X := continuous_fst.comp hΦu
  have hc : Continuous (fun p : ℝ × Phase d => (p.1, X p)) := continuous_fst.prodMk hX
  have hEc : Continuous E := (hK.comp hc).norm
  have hE : ∀ t ∈ Ioo (0 : ℝ) b, ∀ z, E (t,z) = ‖rieszFieldSmooth s (f t) (Φ t z).1‖ :=
    fun t ht z => by simp [E, K, X, pr_eq_self hb (Ioo_subset_Icc_self ht)]
  have hm : Measurable (Function.uncurry (fun t z => ENNReal.ofReal (f₀ z) * ENNReal.ofReal (E (t,z)))) :=
    (hfm.ennreal_ofReal.comp measurable_snd).mul hEc.measurable.ennreal_ofReal
  calc
    _ = ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in A, ENNReal.ofReal (f₀ z) * ENNReal.ofReal (E (t,z)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact lintegral_congr fun z => by rw [hE t ht z]
    _ = ∫⁻ z in A, ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (f₀ z) * ENNReal.ofReal (E (t,z)) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      refine lintegral_congr fun z => ?_
      have hEZ : Continuous (fun t => E (t, z)) := hEc.comp (continuous_id.prodMk continuous_const)
      have hI : IntegrableOn (fun t => E (t,z)) (Ioo (0 : ℝ) b) :=
        (hEZ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [lintegral_const_mul _ hEZ.measurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => norm_nonneg _),
        ← ENNReal.ofReal_mul (hf0 z), mul_comm (f₀ z)]
      unfold accel
      rw [intervalIntegral.integral_of_le hb.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      congr 1
      exact congrArg (fun c : ℝ => c * f₀ z)
        (setIntegral_congr_fun measurableSet_Ioo (fun t ht => hE t ht z))

end KineticRiesz.Impl.LaneF.ContinuumUltra
