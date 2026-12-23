module
public import KineticRiesz.Impl.LaneH.SlowUltra.ContinuumEnergyPhysical
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeMeanEnergyAt

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem prodLaw_noCollision_measure_zero {g : Phase d → ℝ} (hd : 1 ≤ d)
    (hg : IsProbDensity g) (hgm : Measurable g) (N : ℕ) :
    prodLaw g N ({Z : Config d N | NoCollision Z}ᶜ) = 0 := by
  have he : densLaw (prodDens g N) = prodLaw g N := densLaw_prodDens hg.1 hgm N
  rw [← he]
  exact ae_iff.1 (ae_noCollision_densLaw hd (prodDens g N))

theorem CompactStage.centralLaw_ae_noCollision {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hG : ContDiff ℝ ∞ G₀) (hGP : IsProbDensity G₀) (N : ℕ) :
    ∀ᵐ Z ∂A.centralLaw N, NoCollision Z := by
  let g : PacketParams d A.L → Phase d → ℝ := gZero G₀ A.ℓ
  let B : Set (Config d N) := {Z : Config d N | NoCollision Z}ᶜ
  have hB : MeasurableSet B := (isOpen_noCollision d N).measurableSet.compl
  have hGm : Measurable (Function.uncurry g) := A.measurable_central hG
  have hM : Measurable (fun w => prodLaw (g w) N) := measurable_pi_densMeas hGm N
  have hZ (w : PacketParams d A.L) : prodLaw (g w) N B = 0 := by
    have hg : IsProbDensity (g w) := G4b.isProbDensity_gZero A.hL hGP A.hℓ w
    have hM : Measurable (fun z : Phase d => (w,z)) := measurable_prodMk_left
    have hc : Measurable (Function.uncurry g ∘ (fun z : Phase d => (w,z))) := hGm.comp hM
    have hm : Measurable (g w) := hc
    exact prodLaw_noCollision_measure_zero (by omega : 1 ≤ d) hg hm N
  apply ae_iff.2
  change (A.π.bind (fun w => prodLaw (g w) N)) B = 0
  rw [Measure.bind_apply hB hM.aemeasurable]
  simp only [hZ,lintegral_zero]

/-- The original compact cloud (unconditioned or jointly conditioned) has an
actual finite energy bound, transferred to the same sampled physical law.
No product data at the observation time is substituted for these endpoints. -/
theorem CompactStage.joint_particle_energy {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s) (hε : 0 ≤ ε)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop,
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂A.particleJointLaw N) ≤
        ENNReal.ofReal (2*ε+δ) ∧
      let P := ProbabilityTheory.cond (A.centralLaw N) (A.jointEvent N)
      IsProbabilityMeasure P ∧ (∀ᵐ Z ∂P, NoCollision Z) ∧ Integrable (particleEnergy s) P ∧
      (∫ Z, particleEnergy s Z ∂P) ≤ vlasovEnergy s f + 2*ε+δ := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have hPr := A.centralLaw_probability hG hGP
  have hL := A.jointEvent_probability_tendsto hMain hs hr hG hGK hGP
  let p := fun N => A.centralLaw N (A.jointEvent N)
  have hp : Tendsto (fun N => (p N)⁻¹) atTop (𝓝 1) := by
    exact (by simpa only [inv_one] using hL.inv)
  let b := ENNReal.ofReal (2*ε+δ/2)
  have hlim : Tendsto (fun N => (p N)⁻¹*b) atTop (𝓝 b) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul hp (Or.inl one_ne_zero)
      (tendsto_const_nhds (x := b)) (Or.inr ENNReal.one_ne_top)
  have hb : b < ENNReal.ofReal (2*ε+δ) := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith)
  filter_upwards [A.central_energy_error_large hs hsd hε hG hGK hGP (show 0<δ/2 by positivity),
    hL.eventually (eventually_gt_nhds (show (0:ℝ≥0∞) < 1 by simp)),
    hlim.eventually (eventually_lt_nhds hb)] with N hN hpN hN'
  let P := ProbabilityTheory.cond (A.centralLaw N) (A.jointEvent N)
  have hPP : IsProbabilityMeasure P := ProbabilityTheory.cond_isProbabilityMeasure hpN.ne'
  let Δ := fun Z : Config d N => ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f|
  have hΔm : Measurable Δ := (((particleEnergy_measurable s N).sub_const _).abs).ennreal_ofReal
  have hΔ : (∫⁻ Z, Δ Z ∂P) ≤ ENNReal.ofReal (2*ε+δ) := by
    unfold P ProbabilityTheory.cond
    rw [lintegral_smul_measure,smul_eq_mul]
    exact (mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hN) _).trans hN'.le
  have hNC : ∀ᵐ Z ∂P, NoCollision Z :=
    Measure.ae_smul_measure (ae_restrict_of_ae (A.centralLaw_ae_noCollision hG hGP N)) _
  have hD : Integrable (fun Z => |particleEnergy s Z-vlasovEnergy s f|) P := by
    refine ⟨hΔm.ennreal_toReal.aestronglyMeasurable.congr (ae_of_all _ fun Z => ENNReal.toReal_ofReal (abs_nonneg _)),?_⟩
    simp only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs,abs_abs]
    exact hΔ.trans_lt ENNReal.ofReal_lt_top
  have hJ : Integrable (fun Z => particleEnergy s Z-vlasovEnergy s f) P := (integrable_norm_iff ((particleEnergy_measurable s N).sub_const _).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs] using hD)
  have hI : Integrable (particleEnergy s) P :=
    (hJ.add (integrable_const _)).congr (ae_of_all _ fun Z => sub_add_cancel ..)
  have hE : (∫ Z, particleEnergy s Z ∂P) ≤ vlasovEnergy s f + 2*ε+δ := by
    have hA := integral_mono hJ hD (fun Z => le_abs_self (particleEnergy s Z-vlasovEnergy s f))
    rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hD.aestronglyMeasurable] at hA
    have hD' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΔ
    rw [ENNReal.toReal_ofReal (by positivity)] at hD'
    linarith
  refine ⟨?_,hPP,hNC,hI,hE⟩
  unfold CompactStage.particleJointLaw
  let G := fun x : ℝ => ENNReal.ofReal |x-vlasovEnergy s f|
  have hGm : Measurable G := (measurable_id.sub_const _).abs.ennreal_ofReal
  change (∫⁻ Z, G (particleEnergy s Z) ∂eqTwoLaw (swapIso hd) P (endFlow d N s (-A.h))
    (endFlow d N s A.h)) ≤ ENNReal.ofReal (2*ε+δ)
  rw [lintegral_eqTwoLaw_energy hs hsd _ _ hGm]
  exact hΔ

end KineticRiesz.Impl.LaneH.SlowUltra
