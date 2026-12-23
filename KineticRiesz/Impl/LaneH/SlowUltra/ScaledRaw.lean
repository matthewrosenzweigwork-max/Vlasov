module
public import KineticRiesz.Impl.LaneH.SlowUltra.RawCompact
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeEnergy
public import KineticRiesz.LaneG.FailureAssemblyGen
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG.Scaling InformationTheory
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem map_eval_scale_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {N : ℕ}
    (P : Measure (Config d N)) (i : Fin N) :
    (P.map (scaleMap a b)).map (fun Z => Z i) =
      (P.map (fun Z => Z i)).map (phaseScale d ha hb) := by
  rw [Measure.map_map (measurable_pi_apply i) (measurable_scaleMap a b),
    Measure.map_map (phaseScale d ha hb).continuous.measurable (measurable_pi_apply i)]
  rfl

theorem noCollision_scale_two {a b : ℝ} (ha : a ≠ 0) {N : ℕ} {Z : Config d N}
    (h : NoCollision Z) : NoCollision (scaleMap a b Z) := by
  intro i j hij he
  exact h i j hij (smul_right_injective _ ha he)

theorem le_prodLaw_noCollision {f : Phase d → ℝ} (hd : 1 ≤ d) (hf : IsProbDensity f)
    (hfm : Measurable f) {N : ℕ} {P : Measure (Config d N)} {C : ℝ≥0∞}
    (hP : P ≤ C • prodLaw f N) : ∀ᵐ Z ∂P, NoCollision Z := by
  have hc : ∀ᵐ Z ∂prodLaw f N, NoCollision Z := by
    rw [← densLaw_prodDens hf.1 hfm]
    exact ae_noCollision_densLaw hd (prodDens f N)
  apply ae_iff.2
  apply le_antisymm ((hP _).trans_eq ?_) bot_le
  rw [Measure.smul_apply, ae_iff.1 hc, smul_zero]
  rfl

theorem margLE_map_scale_two {a b : ℝ} {N k : ℕ} (hk : k ≤ N) (P : Measure (Config d N)) :
    margLE k hk (P.map (scaleMap a b)) = (margLE k hk P).map (scaleMap a b) := by
  have hm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  unfold margLE
  rw [Measure.map_map hm (measurable_scaleMap a b),Measure.map_map (measurable_scaleMap a b) hm]
  rfl

theorem klDiv_margLE_scale_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : Phase d → ℝ}
    (hf : IsProbDensity f) (hfm : Measurable f) {N k : ℕ} (hk : k ≤ N)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] :
    klDiv (margLE k hk (P.map (scaleMap a b))) (prodLaw (pushDens (phaseScale d ha hb) f) k) =
      klDiv (margLE k hk P) (prodLaw f k) := by
  have : IsFiniteMeasure (margLE k hk P) := by unfold margLE; infer_instance
  have := LaneE.prodLaw_isProbabilityMeasure hf k
  rw [margLE_map_scale_two,← prodLaw_map_scaleMap hfm k ha hb,klDiv_map_scaleMap ha hb]

theorem prodLaw_map_dom_scale_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : Phase d → ℝ}
    (hfm : Measurable f) {N : ℕ} {Q : Measure (Config d N)} {C : ℝ≥0∞} (hQ : Q ≤ C • prodLaw f N) :
    Q.map (scaleMap a b) ≤ C • prodLaw (pushDens (phaseScale d ha hb) f) N := by
  rw [← prodLaw_map_scaleMap hfm N ha hb,← Measure.map_smul]
  · exact Measure.map_mono hQ (measurable_scaleMap a b)
  · exact (measurable_scaleMap a b).aemeasurable

/-- Transformed first marginal, with exactly the same domination factor. -/
theorem eval_map_dom_scale_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : Phase d → ℝ}
    (hfm : Measurable f) {N : ℕ} {Q : Measure (Config d N)} {C : ℝ≥0∞}
    (i : Fin N) (hQ : Q.map (fun Z => Z i) ≤ C • densMeas f) :
    (Q.map (scaleMap a b)).map (fun Z => Z i) ≤ C • densMeas (pushDens (phaseScale d ha hb) f) := by
  rw [map_eval_scale_two ha hb,densMeas_pushDens hfm ha hb,← Measure.map_smul]
  · exact Measure.map_mono hQ (phaseScale d ha hb).continuous.measurable
  · exact (phaseScale d ha hb).continuous.aemeasurable

theorem CompactStage.rawObservation {s T ε : ℝ} (hd : 3 ≤ d) (hs : 0 < s) (hT : 0 < T)
    (hlife : EqLifeRange d s) (hε : 0 ≤ ε) {f G₀ : Phase d → ℝ} (hG : IsProbDensity G₀)
    {k : ℕ} (t : CompactStage (by omega : 2 ≤ d) s f G₀ k ε)
    {ψ χ φ : Pos d → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ) (hψc : HasCompactSupport ψ)
    (hodd : ∀ x, ψ (swapFirstTwo (by omega : 2 ≤ d) x) = -ψ x)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ x, χ x ≤ 1)
    {ca : ℝ} (hca : 0 ≤ ca) (hφ : φ = fun x => ca*ψ x + χ x/2)
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hPOC : ∀ (g : Phase d → ℝ) (F : ℝ → Phase d → ℝ),
      IsProbDensity g → ContDiff ℝ ∞ g → HasCompactSupport g → IsUniqueSmoothSol s g 0 T F →
      Tendsto (productMeanAt s hT.le (fun z => φ z.1) g) atTop (𝓝 (∫ z, φ z.1 * F T z)))
    {a : ℝ} (ha : 0 < a) (hr : T^2 * a^(s+2) = 1)
    {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀) (hf₀m : Measurable f₀)
    {C : ℝ≥0} (hQ : ∀ N, t.Q N ≤ (C^N : ℝ≥0) • prodLaw f₀ N) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ hN : 0 < N,
      (∫ Z, φ (a⁻¹ • (phaseAtOne s Z ⟨0,hN⟩).1) ∂((t.Q N).map (scaleMap a (a*T)))) ≤
        1/2 + ca*(L:ℝ)*t.h*(1 + 2*(vlasovEnergy s f + 2*ε))+δ := by
  obtain ⟨m,hm,ht⟩ := compact_stage_limit hd hs hT hlife hε hG t hψ hψc hodd hχ hχc hχ1 hca hφ hφ01 hPOC
  filter_upwards [ht.eventually (eventually_le_nhds (lt_add_of_pos_right _ hδ))] with N hN' hN
  have hnc : ∀ᵐ Z ∂t.Q N, NoCollision Z :=
    le_prodLaw_noCollision (by omega : 1 ≤ d) hf₀ hf₀m (hQ N)
  have hmap := unit_time_test_map hs hT ha hr hnc (fun z => φ z.1)
  have hDA (z : Phase d) : φ ((phaseScale d ha.ne' (mul_pos ha hT).ne').symm z).1 = φ (a⁻¹ • z.1) := by
    rw [phaseScale_symm_two]
  simp_rw [hDA] at hmap
  have he : (∫ Z, φ (a⁻¹ • (phaseAtOne s Z ⟨0,hN⟩).1) ∂((t.Q N).map (scaleMap a (a*T)))) =
      ∫ Z, particleTestAt s hT.le (fun z => φ z.1) N Z ∂t.Q N := by
    simpa only [particleTestAt,dite_eq_left hN,phaseAtOne,KineticRiesz.LaneG.timeOne] using hmap
  rw [he]
  exact hN'.trans (by gcongr)
end KineticRiesz.Impl.LaneH.SlowUltra
