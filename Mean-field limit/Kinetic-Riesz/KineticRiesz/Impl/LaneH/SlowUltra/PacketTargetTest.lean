module

public import KineticRiesz.Impl.LaneH.SlowUltra.MomentPhysical
public import KineticRiesz.Impl.LaneH.SlowUltra.TargetVariance

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD
open scoped ContDiff ENNReal

variable {d : ℕ}

theorem fCirc_velocity2 {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hc : IsProbDens c) (hp : IsProbDens p) (hpc : Continuous p) (hpK : HasCompactSupport p)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → p x = p y)
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M) (i : Fin d) :
    (∫ z, z.2 i ^ 2 * fCirc c p G₀ U z) =
      (∫ v, v i ^ 2 * p v) + ∫ z, (U z i) ^ 2 ∂densMeas G₀ := by
  let μ := (densMeas G₀).map U
  have : IsProbabilityMeasure (densMeas G₀) := isProbabilityMeasure_densMeas hG
  have : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hb := map_compl_closedBall_eq_zero hGm hU (fun z hz => hUb z (subset_tsupport _ hz))
  have ha : ∀ᵐ u ∂μ, u ∈ Metric.closedBall 0 M := hb
  have hμ : ∀ᵐ u ∂μ, ‖u‖ ≤ M := ha.mono (fun _ h => mem_closedBall_zero_iff.1 h)
  have he := (avgShift_variance μ hμ hp hpc hpK hrad i).2
  have hmap : (∫ u, u i ^ 2 ∂μ) = ∫ z, (U z i)^2 ∂densMeas G₀ :=
    integral_map hU (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).aestronglyMeasurable)
  have hF : (fun z : Phase d => z.2 i ^ 2 * fCirc c p G₀ U z) =
      fun z => c z.1 * (z.2 i^2 * avgShift μ p z.2) := by
    funext z
    rw [fCirc_eq hGm hG.1 hU hpc,avgShift]
    ring
  rw [hF]
  change (∫ z : Pos d × Pos d, c z.1 * (z.2 i ^ 2 * avgShift μ p z.2)
    ∂((volume : Measure (Pos d)).prod volume)) = _
  rw [integral_prod_mul c (fun v => v i ^ 2 * avgShift μ p v),hc.2.2,one_mul,he,hmap]

theorem fCirc_force_diff_zero (hd : 2 ≤ d) {s : ℝ}
    {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hc : ∀ x y, ‖x‖ = ‖y‖ → c x = c y) (hp : IsProbDens p) (hpc : Continuous p)
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀)) :
    let f := fCirc c p G₀ U
    ∫ z, (z.1 ⟨0,by omega⟩ * rieszFieldSmooth s f z.1 ⟨0,by omega⟩ -
      z.1 ⟨1,by omega⟩ * rieszFieldSmooth s f z.1 ⟨1,by omega⟩) * f z = 0 := by
  let μ := (densMeas G₀).map U
  let f := fCirc c p G₀ U
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have : IsProbabilityMeasure (densMeas G₀) := isProbabilityMeasure_densMeas hG
  have : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hρ : spatialDensity f = c := funext (spatialDensity_fCirc hGm hG.1 hU hp hpc)
  let W : Pos d → ℝ := fun x => x i * rieszFieldSmooth s f x i - x j * rieszFieldSmooth s f x j
  have hEq : (fun z : Phase d => W z.1 * f z) =
      fun z => (W z.1 * c z.1) * avgShift μ p z.2 := by
    funext z
    change W z.1 * fCirc c p G₀ U z = _
    rw [fCirc_eq hGm hG.1 hU hpc,avgShift]
    ring
  change (∫ z : Phase d, W z.1 * f z) = 0
  rw [hEq]
  change (∫ z : Pos d × Pos d, (W z.1 * c z.1) * avgShift μ p z.2
    ∂((volume : Measure (Pos d)).prod volume)) = 0
  rw [integral_prod_mul (fun x => W x*c x) (avgShift μ p)]
  have h := force_moment_radial (s := s) hd (g := f) (fun x y h => by rw [hρ]; exact hc x y h)
  change (∫ x, W x * spatialDensity f x) = 0 at h
  rw [hρ] at h
  rw [h,zero_mul]

/-- The literal compact packet target has a nonzero forward position
observable at a fixed positive time, of the odd sign used in the endpoint
construction. All its initial force and moment terms are evaluated on
the actual target, not an isotropic reference velocity law. -/
theorem fCirc_has_positive_odd_test (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hc : IsProbDens c) (hp : IsProbDens p) (hpc : Continuous p) (hpK : HasCompactSupport p)
    (hcr : ∀ x y, ‖x‖ = ‖y‖ → c x = c y) (hpr : ∀ x y, ‖x‖ = ‖y‖ → p x = p y)
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M)
    (hAn : (∫ z, (U z ⟨0,by omega⟩)^2 ∂densMeas G₀) ≠ (∫ z, (U z ⟨1,by omega⟩)^2 ∂densMeas G₀))
    (hf : IsProbDensity (fCirc c p G₀ U)) (hfS : ContDiff ℝ ∞ (fCirc c p G₀ U))
    (hfK : HasCompactSupport (fCirc c p G₀ U)) :
    ∃ (T : ℝ) (F : ℝ → Phase d → ℝ) (ψ : Pos d → ℝ), 0 < T ∧
      IsUniqueSmoothSol s (fCirc c p G₀ U) 0 T F ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ (swapFirstTwo hd x) = -ψ x) ∧ 0 < ∫ z, ψ z.1 * F T z := by
  let f := fCirc c p G₀ U
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  obtain ⟨B,hB,F,hF,_⟩ :=
    ((KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) f hf (Or.inl ⟨hfS,hfK⟩)).1 1).1
  have hF' : IsSmoothRieszSol s 1 f 0 B F := LocalCont.sol_mono hF (neg_nonpos.mpr hB.le) le_rfl
  have hField : Continuous (rieszFieldSmooth s f) := by
    have htime := TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc (Or.inl ⟨hs,hsd⟩)
      hB hF'.smooth hF'.decay 0
    have h := (continuous_eval_const (fun _ : Fin 0 => (0 : Pos d))).comp htime
    have hc' := h.comp (continuous_const.prodMk continuous_id : Continuous (fun x : Pos d => ((0:ℝ),x)))
    have he : (projIcc (0:ℝ) B hB.le 0 : ℝ) = 0 :=
      congrArg Subtype.val (projIcc_of_mem hB.le ⟨le_rfl,hB.le⟩)
    refine hc'.congr (fun x => ?_)
    simp only [Function.comp_apply,iteratedFDeriv_zero_apply,he,hF'.initial]
  obtain ⟨h0,h1⟩ := fCirc_initial_zero hd hcr hG hGm hU hpc hfS.continuous hfK
  have hSym := fCirc_force_diff_zero (s := s) hd hcr hp hpc hG hGm hU
  let A (k : Fin d) (z : Phase d) : ℝ := z.1 k * rieszFieldSmooth s f z.1 k
  let Bv (k : Fin d) (z : Phase d) : ℝ := z.2 k ^ 2
  have hA (k : Fin d) : Integrable (fun z => A k z * f z) := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hAc : Continuous (fun z : Phase d => A k z) :=
      (hp.comp continuous_fst).mul (hp.comp (hField.comp continuous_fst))
    exact (hAc.mul hfS.continuous).integrable_of_hasCompactSupport hfK.mul_left
  have hBv (k : Fin d) : Integrable (fun z => Bv k z * f z) := by
    have hBc : Continuous (fun z : Phase d => Bv k z) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous).comp continuous_snd).pow 2
    exact (hBc.mul hfS.continuous).integrable_of_hasCompactSupport hfK.mul_left
  have hFeq : (∫ z, A i z * f z) = ∫ z, A j z * f z := by
    change (∫ z, (A i z - A j z)*f z) = 0 at hSym
    simp_rw [sub_mul] at hSym
    rw [integral_sub (hA i) (hA j)] at hSym
    exact sub_eq_zero.1 hSym
  have hpE : (∫ v, v i ^ 2 * p v) = ∫ v, v j ^ 2 * p v := by
    have hi (k : Fin d) : Integrable (fun v => v k ^ 2 * p v) := by
      have hCont : Continuous (fun v : Pos d => v k ^ 2 * p v) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.pow 2).mul hpc
      exact hCont.integrable_of_hasCompactSupport hpK.mul_left
    have hz := radial_second_diff_zero hd p hpr
    change (∫ v, (v i ^ 2-v j ^ 2)*p v) = 0 at hz
    simp_rw [sub_mul] at hz
    rw [integral_sub (hi i) (hi j)] at hz
    exact sub_eq_zero.1 hz
  have hΔ : (∫ z, Bv i z * f z) ≠ ∫ z, Bv j z * f z := by
    change (∫ z, z.2 i^2 * fCirc c p G₀ U z) ≠ ∫ z, z.2 j^2 * fCirc c p G₀ U z
    rw [fCirc_velocity2 hc hp hpc hpK hpr hG hGm hU hUb i,
      fCirc_velocity2 hc hp hpc hpK hpr hG hGm hU hUb j,hpE]
    exact fun h => hAn (add_left_cancel h)
  have hID (a b : Fin d) :
      (∫ z, (2*(Bv a z + A a z)-2*(Bv b z+A b z))*f z) =
        2*((∫ z, Bv a z*f z) + ∫ z, A a z*f z) -
        2*((∫ z, Bv b z*f z) + ∫ z, A b z*f z) := by
    simp only [sub_mul,mul_assoc,add_mul]
    have hSum (k : Fin d) : Integrable (fun z => Bv k z * f z + A k z * f z) := (hBv k).add (hA k)
    have h2 (k : Fin d) : Integrable (fun z => 2 * (Bv k z * f z + A k z * f z)) := (hSum k).const_mul 2
    rw [integral_sub (h2 a) (h2 b),integral_const_mul,integral_const_mul,
      integral_add (hBv a) (hA a),integral_add (hBv b) (hA b)]
  have hfun (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) B) : IsUniqueSmoothSol s f 0 T F :=
    unique_of_compact_sol hs hsd hT.1.le hf hfS hfK (LocalCont.sol_mono hF' le_rfl hT.2.le)
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · have hc' : 0 < ∫ z, (2*(Bv j z + A j z)-2*(Bv i z+A i z))*f z := by rw [hID,hFeq]; linarith
    have h0' : ∫ z : Phase d, (z.1 j ^ 2 - z.1 i ^ 2) * f z = 0 := by
      simp_rw [show ∀ z : Phase d, z.1 j ^ 2 - z.1 i ^ 2 = -(z.1 i ^ 2 - z.1 j ^ 2) by intro; ring,neg_mul]
      rw [integral_neg,h0,neg_zero]
    have h1' : ∫ z : Phase d, (2*(z.1 j*z.2 j)-2*(z.1 i*z.2 i)) * f z = 0 := by
      simp_rw [show ∀ z : Phase d, 2*(z.1 j*z.2 j)-2*(z.1 i*z.2 i) =
        -(2*(z.1 i*z.2 i)-2*(z.1 j*z.2 j)) by intro; ring,neg_mul]
      rw [integral_neg,h1,neg_zero]
    obtain ⟨T,hT,R,hR,hpos⟩ := kinetic_moment_test hs hsd hB hfS.continuous hfK hF' j i h0' h1' hc'
    refine ⟨T,F,quadTest j i R,hT.1,hfun T hT,quadTest_smooth j i R,quadTest_compact j i hR,?_,hpos⟩
    have he (x : Pos d) : quadTest j i R x = -quadTest i j R x := by unfold quadTest; ring
    intro x
    rw [he,quadTest_swap hd R x,he]
  · have hc' : 0 < ∫ z, (2*(Bv i z + A i z)-2*(Bv j z+A j z))*f z := by rw [hID,hFeq]; linarith
    obtain ⟨T,hT,R,hR,hpos⟩ := kinetic_moment_test hs hsd hB hfS.continuous hfK hF' i j h0 h1 hc'
    exact ⟨T,F,quadTest i j R,hT.1,hfun T hT,quadTest_smooth i j R,quadTest_compact i j hR,
      quadTest_swap hd R,hpos⟩

end KineticRiesz.Impl.LaneH.SlowUltra
