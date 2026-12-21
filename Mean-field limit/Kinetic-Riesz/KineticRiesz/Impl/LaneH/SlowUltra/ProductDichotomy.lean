module
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeBridge
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointFamily
public import KineticRiesz.LaneG.FailureAssemblyEnergy
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD KineticRiesz.LaneG.Scaling
open KineticRiesz.Impl.LaneH.GibbsUltra
open KineticRiesz.LaneG (IsCcProbDensity)
open scoped ContDiff ENNReal
variable {d : ℕ}

theorem compact_product_failure_at {hd : 2 ≤ d} {s T : ℝ} (hs : 0 < s) (hsd : s < d)
    (hT : 0 < T) {hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)}
    {g : Phase d → ℝ} {F : ℝ → Phase d → ℝ} {φ : Pos d → ℝ}
    (hg : IsProbDensity g) (hgS : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    (hF : IsUniqueSmoothSol s g 0 T F)
    (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hFail : ¬ Tendsto (productMeanAt s hT.le (fun z => φ z.1) g) atTop (𝓝 (∫ z, φ z.1*F T z))) :
    th_slow_part1_stmt d hd s hs hsd hcase := by
  let a := (1 * T^2)^(-1/(s+2))
  have ha : 0 < a := scale_pos (s := s) (lam := 1) one_pos hT
  have hr : T^2 * a^(s+2) = 1 := by
    simpa only [a,one_mul] using (scale_rel (s := s) (lam := 1) hs.le one_pos hT)
  let D := phaseScale d ha.ne' (mul_pos ha hT).ne'
  let g' := pushDens D g
  let F' := fun t => pushDens D (F (T*t))
  let φ' : Pos d → ℝ := fun x => φ (a⁻¹ • x)
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hgcc : IsCcProbDensity g := ⟨hgS,hgK,hg.1,hg.2.2⟩
  have hg' := isCcProbDensity_pushDens D hgcc
  have hgP := isProbDensity_of_isCcProbDensity hg'
  have hFs := unit_time_smoothSol hs hsd hT ha hr hF.1
  have hF' : IsUniqueSmoothSol s g' 0 1 F' :=
    unique_of_compact_sol hs hsd zero_le_one hgP hg'.1 hg'.2.1 hFs
  have hφ's : ContDiff ℝ ∞ φ' := hφ.comp (contDiff_const_smul _)
  have hφ'K : HasCompactSupport φ' := hφK.comp_smul (inv_ne_zero ha.ne')
  have hφ'01 (x : Pos d) : 0 ≤ φ' x ∧ φ' x ≤ 1 := hφ01 _
  have hFT := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg hT le_rfl hT.le hF.1 T ⟨hT.le,le_rfl⟩
  have hFsm := (SpatialDecay.contDiff_slice ⟨hT.le,le_rfl⟩ hF.1.smooth).continuous.measurable
  have hDA (z : Phase d) : φ (D.symm z).1 = φ' z.1 := by
    rw [show D.symm z = (a⁻¹ • z.1,(a*T)⁻¹ • z.2) from phaseScale_symm_two _ _ _]
  have hE : (∫ z, φ' z.1 * F' 1 z) = ∫ z, φ z.1 * F T z := by
    have ht := continuum_test_pushDens D hFsm hFT.1 (φ := fun z => φ z.1)
    simpa only [hDA,F',mul_one] using ht
  have hP (N : ℕ) :
      productTest (s := s) g' (fun z => φ' z.1) N = productMeanAt s hT.le (fun z => φ z.1) g N := by
    have hNC : ∀ᵐ Z ∂prodLaw g N, NoCollision Z := by
      rw [← densLaw_prodDens hg.1 hgS.continuous.measurable]
      exact ae_noCollision_densLaw (by omega : 1 ≤ d) (prodDens g N)
    have hTmap := unit_time_test_map hs hT ha hr hNC (fun z => φ z.1)
    rw [prodLaw_map_scaleMap hgS.continuous.measurable N ha.ne' (mul_pos ha hT).ne'] at hTmap
    have hTmap' : (∫ Z, particleTestAt s zero_le_one (fun z => φ' z.1) N Z ∂prodLaw g' N) =
        ∫ Z, particleTestAt s hT.le (fun z => φ z.1) N Z ∂prodLaw g N := by
      have he : (fun z : Phase d => φ (D.symm z).1) = fun z => φ' z.1 := funext hDA
      rw [← he]
      exact hTmap
    rw [productMeanAt,← hTmap',productTest]
    by_cases hN : 0 < N
    · simp only [particleTestAt,dite_eq_left hN]; rfl
    · simp only [particleTestAt,dite_eq_right hN,integral_zero]
  apply slow_part1_of_product_failure hg'.1 hg'.2.1 hgP hF' hφ's hφ'K hφ'01
  intro h
  apply hFail
  have he : productTest (s := s) g' (fun z => φ' z.1) = productMeanAt s hT.le (fun z => φ z.1) g := funext hP
  change Tendsto (productTest (s := s) g' (fun z => φ' z.1)) atTop (𝓝 (∫ z, φ' z.1 * F' 1 z)) at h
  rwa [he,hE] at h
end KineticRiesz.Impl.LaneH.SlowUltra
