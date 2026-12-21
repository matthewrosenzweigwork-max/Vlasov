module

public import KineticRiesz.Impl.LaneH.SlowUltra.PositivePhysical
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveInitial

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD
open scoped ContDiff ENNReal

variable {d : ℕ}

theorem fCirc_positive_odd_test_schwartz (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {c : Pos d → ℝ} (P : SchwartzMap (Pos d) ℝ) {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hc : IsProbDens c) (hp : IsProbDens P)
    (hcr : ∀ x y, ‖x‖ = ‖y‖ → c x = c y) (hpr : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M)
    (hAn : (∫ z, (U z ⟨0,by omega⟩)^2 ∂densMeas G₀) ≠ (∫ z, (U z ⟨1,by omega⟩)^2 ∂densMeas G₀))
    (hf : IsProbDensity (fCirc c P G₀ U))
    (G : SchwartzMap (Phase d) ℝ) (hG' : ⇑G = fCirc c P G₀ U) :
    ∃ (T : ℝ) (F : ℝ → Phase d → ℝ) (ψ : Pos d → ℝ), 0 < T ∧
      IsUniqueSmoothSol s (fCirc c P G₀ U) 0 T F ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ (swapFirstTwo hd x) = -ψ x) ∧ 0 < ∫ z, ψ z.1 * F T z := by
  let f := fCirc c P G₀ U
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  obtain ⟨B,hB,F,hF,_⟩ :=
    ((KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) f hf (Or.inr ⟨G,hG'⟩)).1 1).1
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
  obtain ⟨h0,h1⟩ := fCirc_initial_zero_schwartz hd hcr hG hGm hU P.continuous G hG'
  have hSym := fCirc_force_diff_zero (s := s) hd hcr hp P.continuous hG hGm hU
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow (Or.inl ⟨hs,hsd⟩) hF' le_rfl hB.le
  obtain ⟨_,D,_,hDb,_,_,_⟩ := KineticRiesz.Impl.LaneH.Packet.flowPackage (Or.inl ⟨hs,hsd⟩) hB hF' hΦ
  have hBf (x : Pos d) : ‖rieszFieldSmooth s f x‖ ≤ (D:ℝ) := by
    have h := hDb 0 ⟨le_rfl,hB.le⟩ x
    simpa only [hF'.initial,one_smul] using h
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  let A (k : Fin d) (z : Phase d) : ℝ := z.1 k * rieszFieldSmooth s f z.1 k
  let Bv (k : Fin d) (z : Phase d) : ℝ := z.2 k ^ 2
  have hA (k : Fin d) : Integrable (fun z => A k z * f z) := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hAc : Continuous (fun z : Phase d => A k z) :=
      (hp.comp continuous_fst).mul (hp.comp (hField.comp continuous_fst))
    rw [show f = ⇑G from hG'.symm]
    refine schwartz_mul_quadratic G hAc (C := (D:ℝ)) (fun z => ?_)
    dsimp only [A]
    rw [norm_mul]
    have hx := (PiLp.norm_apply_le z.1 k).trans (norm_fst_le z)
    have hFz := (PiLp.norm_apply_le (rieszFieldSmooth s f z.1) k).trans (hBf z.1)
    refine (mul_le_mul hx hFz (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [mul_comm ‖z‖ (D:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖z‖-1),sq_nonneg ‖z‖] : ‖z‖ ≤ 1+‖z‖^2)
      D.coe_nonneg
  have hBv (k : Fin d) : Integrable (fun z => Bv k z * f z) := by
    rw [show f = ⇑G from hG'.symm]
    exact (phase_poly_coordinates G k).1
  have hFeq : (∫ z, A i z * f z) = ∫ z, A j z * f z := by
    change (∫ z, (A i z - A j z)*f z) = 0 at hSym
    simp_rw [sub_mul] at hSym
    rw [integral_sub (hA i) (hA j)] at hSym
    exact sub_eq_zero.1 hSym
  have hpE : (∫ v, v i ^ 2 * P v) = ∫ v, v j ^ 2 * P v := by
    have hi (k : Fin d) : Integrable (fun v => v k ^ 2 * P v) := by
      refine schwartz_mul_quadratic P (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous).pow 2) (C := 1) ?_
      intro v
      rw [Real.norm_of_nonneg (sq_nonneg _),one_mul]
      linarith [real_coordinate_sq_le v k]
    have hz := radial_second_diff_zero hd P hpr
    change (∫ v, (v i ^ 2-v j ^ 2)*P v) = 0 at hz
    simp_rw [sub_mul] at hz
    rw [integral_sub (hi i) (hi j)] at hz
    exact sub_eq_zero.1 hz
  have hΔ : (∫ z, Bv i z * f z) ≠ ∫ z, Bv j z * f z := by
    change (∫ z, z.2 i^2 * fCirc c P G₀ U z) ≠ ∫ z, z.2 j^2 * fCirc c P G₀ U z
    rw [fCirc_velocity2_schwartz hc P hp hpr hG hGm hU hUb i,
      fCirc_velocity2_schwartz hc P hp hpr hG hGm hU hUb j,hpE]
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
    ⟨LocalCont.sol_mono hF' le_rfl hT.2.le, fun F' hF'' =>
      ((KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) f hf (Or.inr ⟨G,hG'⟩)).1 1).2
        0 T le_rfl hT.1.le F' F hF'' (LocalCont.sol_mono hF' le_rfl hT.2.le)⟩
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · have hc' : 0 < ∫ z, (2*(Bv j z + A j z)-2*(Bv i z+A i z))*f z := by rw [hID,hFeq]; linarith
    have h0' : ∫ z : Phase d, (z.1 j ^ 2 - z.1 i ^ 2) * f z = 0 := by
      simp_rw [show ∀ z : Phase d, z.1 j ^ 2 - z.1 i ^ 2 = -(z.1 i ^ 2 - z.1 j ^ 2) by intro; ring,neg_mul]
      rw [integral_neg,h0,neg_zero]
    have h1' : ∫ z : Phase d, (2*(z.1 j*z.2 j)-2*(z.1 i*z.2 i)) * f z = 0 := by
      simp_rw [show ∀ z : Phase d, 2*(z.1 j*z.2 j)-2*(z.1 i*z.2 i) =
        -(2*(z.1 i*z.2 i)-2*(z.1 j*z.2 j)) by intro; ring,neg_mul]
      rw [integral_neg,h1,neg_zero]
    obtain ⟨T,hT,R,hR,hpos⟩ := kinetic_moment_schwartz_test hs hsd hB ⟨G,hG'⟩ hF' j i h0' h1' hc'
    refine ⟨T,F,quadTest j i R,hT.1,hfun T hT,quadTest_smooth j i R,quadTest_compact j i hR,?_,hpos⟩
    have he (x : Pos d) : quadTest j i R x = -quadTest i j R x := by unfold quadTest; ring
    intro x
    rw [he,quadTest_swap hd R x,he]
  · have hc' : 0 < ∫ z, (2*(Bv i z + A i z)-2*(Bv j z+A j z))*f z := by rw [hID,hFeq]; linarith
    obtain ⟨T,hT,R,hR,hpos⟩ := kinetic_moment_schwartz_test hs hsd hB ⟨G,hG'⟩ hF' i j h0 h1 hc'
    exact ⟨T,F,quadTest i j R,hT.1,hfun T hT,quadTest_smooth i j R,quadTest_compact i j hR,
      quadTest_swap hd R,hpos⟩

end KineticRiesz.Impl.LaneH.SlowUltra
