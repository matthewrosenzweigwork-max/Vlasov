module
public import KineticRiesz.Impl.LaneH.SlowUltra.ActualMixtures
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyMeasurableKernel

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH ProbabilityTheory InformationTheory
open KineticRiesz.Impl.LaneH KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal ContDiff
variable {d N : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem prodLaw_le_volume_of_cap {g : Phase d → ℝ} (hg : IsProbDensity g) {B : ℝ}
    (_hB : 0 ≤ B) (hgB : ∀ z, g z ≤ B) :
    prodLaw g N ≤ ENNReal.ofReal (B^N) • (volume : Measure (Config d N)) := by
  rw [prodLaw_eq_withDensity hg,← withDensity_const]
  apply withDensity_mono
  filter_upwards with Z
  apply ENNReal.ofReal_le_ofReal
  unfold prodDensity
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod₀ (fun j _ => hg.1 (Z j)) (fun j _ => hgB (Z j)) :
      ∏ j : Fin N, g (Z j) ≤ ∏ _ : Fin N, B)

theorem bind_le_smul_volume {π : Measure Ω} [IsProbabilityMeasure π] {P : Ω → Measure X}
    (hPm : Measurable P) {Q : Measure X} {C : ℝ≥0∞} (hC : ∀ᵐ w ∂π, P w ≤ C • Q) :
    π.bind P ≤ C • Q := by
  apply Measure.le_iff.2
  intro S hS
  rw [Measure.bind_apply hS hPm.aemeasurable]
  have h := lintegral_mono_ae (hC.mono fun w hw => hw S)
  simpa only [lintegral_const,measure_univ,mul_one] using h

theorem map_to_volume_dom {X : Type*} [MeasurableSpace X] {m P : Measure X} {F : X → X}
    (hF : MeasurePreserving F m m) {C : ℝ≥0∞} (hP : P ≤ C • m) :
    P.map F ≤ C • m := by
  have h := Measure.map_mono hP hF.measurable
  rw [Measure.map_smul _ hF.measurable.aemeasurable,hF.map_eq] at h
  exact h

theorem branchConfig_measurePreserving (hd : 2 ≤ d) (b : Bool) :
    MeasurePreserving (branchConfig hd b N) volume volume :=
  volume_preserving_pi (fun _ : Fin N => branchPhase_mp hd b)

theorem CompactStage.particlePositiveLaw_dom_volume {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hA : A.CenterBounded)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ N, A.particlePositiveLaw N ≤ ENNReal.ofReal (B^N) • volume := by
  have := A.hπ
  have hBool : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  obtain ⟨B,R,V,hB,hR,hV,hEnv⟩ := A.central_envelope hd hA hs hsd hG hGK hGP
  refine ⟨B,hB,fun N => ?_⟩
  rw [← A.positiveEnd_bind_eq hs hsd hG hGP]
  apply bind_le_smul_volume (A.positiveEndLaw_measurable hs hsd hG N)
  apply ae_prodBool
  filter_upwards [hEnv] with w hw b
  unfold CompactStage.positiveEndLaw
  let t := branchTime A.h b
  have h1 := map_to_volume_dom (endFlow_measurePreserving (N:=N) hs hsd t)
    (prodLaw_le_volume_of_cap (N:=N) hw.2.1 hB.le hw.2.2.2.1)
  exact map_to_volume_dom (branchConfig_measurePreserving hd b) h1

theorem prodLaw_ref_pos_dom_of_volume_dom {f : Phase d → ℝ} (hf : IsProbDensity f) (_hfm : Measurable f)
    {m : ℝ} (hm : 0 < m) {K : Set (Phase d)} (hK : MeasurableSet K)
    (hfK : ∀ z ∈ K, m ≤ f z) {P : Measure (Config d N)} {C : ℝ≥0∞}
    (hP : P ≤ C • volume) (hPK : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) :
    P ≤ (C * (ENNReal.ofReal (m^N))⁻¹) • prodLaw f N := by
  let A := everyLabel N K
  have hA := measurable_everyLabel hK N
  apply Measure.le_iff.2
  intro S hS
  have he : P.restrict A = P := Measure.restrict_eq_self_of_ae_mem hPK
  have hPS : P S = P (S∩A) := by rw [← Measure.restrict_apply hS,he]
  have hLo : ENNReal.ofReal (m^N) * (volume : Measure (Config d N)) (S∩A) ≤ prodLaw f N S := by
    rw [prodLaw_eq_withDensity hf,withDensity_apply _ hS,← setLIntegral_const]
    calc
      _ ≤ ∫⁻ Z in S∩A, ENNReal.ofReal (prodDensity f Z) := by
        apply setLIntegral_mono' (hS.inter hA)
        intro Z hZ
        apply ENNReal.ofReal_le_ofReal
        unfold prodDensity
        simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          (Finset.prod_le_prod₀ (fun _ _ => hm.le) (fun j _ => hfK _ (hZ.2 j)) :
            ∏ _ : Fin N,m ≤ ∏ j : Fin N,f (Z j))
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
  have hmN : ENNReal.ofReal (m^N) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hm N)).ne'
  rw [hPS,Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ C * (volume : Measure (Config d N)) (S∩A) := hP _
    _ = (C*(ENNReal.ofReal (m^N))⁻¹) *
          (ENNReal.ofReal (m^N)*(volume : Measure (Config d N)) (S∩A)) := by
      rw [mul_assoc,← mul_assoc ((ENNReal.ofReal (m^N))⁻¹),ENNReal.inv_mul_cancel hmN ENNReal.ofReal_ne_top,one_mul]
    _ ≤ _ := mul_le_mul_right hLo _

end KineticRiesz.Impl.LaneH.SlowUltra
