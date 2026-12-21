module
public import KineticRiesz.Impl.LaneH.SlowUltra.CutEnergyConv
public import Mathlib.Analysis.Calculus.Gradient.Basic

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology Metric KineticRiesz
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay
open KineticRiesz.Impl.LaneE.SingIBP
open scoped ENNReal ContDiff
variable {d : ℕ}

theorem smooth_sol_slice_hasCompactSupport {s B : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    {g : Phase d → ℝ} (hK : HasCompactSupport g) {F : ℝ → Phase d → ℝ}
    (hF : IsSmoothRieszSol s 1 g 0 B F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B) :
    HasCompactSupport (F t) := by
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow (Or.inl ⟨hs,hsd⟩) hF le_rfl hB.le
  obtain ⟨Y,Yi,hYc,hYic,hinv,hconst,_,_⟩ :=
    charFlow_eq_flow_mp (Or.inl ⟨hs,hsd⟩) hB le_rfl hB.le hF hΦ
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Y t, invFun := Yi t, left_inv := (hinv t).1, right_inv := (hinv t).2,
      continuous_toFun := hYc.comp (continuous_const.prodMk continuous_id),
      continuous_invFun := hYic.comp (continuous_const.prodMk continuous_id) }
  have he : F t = g ∘ e.symm := by
    funext z
    change F t z = g (Yi t z)
    have hh := hconst t ht (Yi t z)
    rwa [(hinv t).2 z] at hh
  rw [he]
  exact hK.comp_homeomorph e.symm

theorem spatialDensity_hasCompactSupport {g : Phase d → ℝ} (hK : HasCompactSupport g) :
    HasCompactSupport (spatialDensity g) := by
  apply HasCompactSupport.intro (hK.image continuous_fst)
  intro x hx
  unfold spatialDensity
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun v => image_eq_zero_of_notMem_tsupport (fun hv => hx ⟨(x,v),hv,rfl⟩)

theorem integral_phase_cut_potential_deriv
    {g : Phase d → ℝ} (hgc : Continuous g) (hK : HasCompactSupport g)
    {k : Pos d → ℝ} (hk : ContDiff ℝ 1 k) (x v : Pos d) :
    (∫ z : Phase d, fderiv ℝ k (x-z.1) v * g z) =
      ∫ y : Pos d, fderiv ℝ k (x-y) v * spatialDensity g y := by
  have hC : Continuous (fun z : Phase d => fderiv ℝ k (x-z.1) v * g z) :=
    (((hk.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_fst)).clm_apply
      continuous_const).mul hgc
  have hI := hC.integrable_of_hasCompactSupport (μ := volume) hK.mul_left
  rw [Measure.volume_eq_prod] at hI ⊢
  rw [integral_prod _ hI]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change (∫ w, fderiv ℝ k (x-y) v * g (y,w)) = fderiv ℝ k (x-y) v * ∫ w, g (y,w)
  rw [integral_const_mul]

/-- One directional pairing of the cut kernel, after integration by parts.
This consumes the smooth physical field and uses exactly (s<d), without
assuming the derivative of the singular kernel is integrable. -/
theorem cut_force_pairing_defect {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {g : Phase d → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hgc : Continuous g) (hK : HasCompactSupport g)
    (hρ : DecayAll ((d : ℝ)+2) (spatialDensity g))
    (hGs : DecayAll ((d : ℝ)+2) (gradient (spatialDensity g)))
    (hb : ∀ y, ‖gradient (spatialDensity g) y‖ ≤ M)
    (n : ℕ) (x v : Pos d) :
    |inner ℝ v (rieszFieldSmooth s g x) +
      ∫ z : Phase d, fderiv ℝ (fun y => cutε (epsSeq n) y • rieszPotential s y) (x-z.1) v * g z| ≤
        M * ‖v‖ * ∫ y : Pos d, |(1-cutε (epsSeq n) y)*rieszPotential s y| := by
  let ρ := spatialDensity g
  let k : Pos d → ℝ := fun y => cutε (epsSeq n) y • rieszPotential s y
  have hk : ContDiff ℝ 1 k := contDiff_cut_smul (contDiffOn_rieszPotential s) (epsSeq_pos n)
  have hρK := spatialDensity_hasCompactSupport hK
  have hρc : ContDiff ℝ 1 ρ := hρ.1.of_le (by simp)
  rw [show (fun y : Pos d => cutε (epsSeq n) y • rieszPotential s y) = k from rfl,
    integral_phase_cut_potential_deriv hgc hK hk,
    cut_potential_density_ibp hk hρc hρK]
  obtain ⟨β,c,hβ,hc,hkc⟩ := abs_rieszPotential_le_kernel (d := d) (Or.inl ⟨hs,hsd⟩)
  obtain ⟨C,hC⟩ := hGs.bound
  have hd : 1 ≤ d := KineticRiesz.Impl.LaneD.FieldPackage.one_le_d (Or.inl ⟨hs,hsd⟩)
  have hWI := integrable_conv_integrand hd (measurable_rieszPotential s) hβ hc hkc
    (by linarith : (d:ℝ)+1 < (d:ℝ)+2) hGs.continuous hC x
  let D := fun y => fderiv ℝ ρ (x-y) v
  have hEq (y : Pos d) : inner ℝ (rieszPotential s y • gradient ρ (x-y)) v = rieszPotential s y * D y := by
    rw [real_inner_smul_left,inner_gradient_left]
  have hIp : Integrable (fun y => rieszPotential s y * D y) := by
    refine (hWI.inner_const (𝕜 := ℝ) v).congr (ae_of_all _ hEq)
  have hIK : Integrable (fun y => k y * D y) := by
    have hDK : HasCompactSupport D :=
      (HasCompactSupport.fderiv_apply ℝ hρK v).comp_homeomorph (Homeomorph.subLeft x)
    exact (hk.continuous.mul ((hρc.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hDK.mul_left
  have hpoint (y : Pos d) : |D y| ≤ M * ‖v‖ := by
    rw [show D y = inner ℝ (gradient ρ (x-y)) v from (inner_gradient_left (𝕜 := ℝ) (f := ρ)).symm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  rw [rieszFieldSmooth_eq_neg_conv,conv,inner_neg_right,← integral_inner hWI v]
  have hEq' : (∫ y : Pos d, inner ℝ v (rieszPotential s y • gradient (spatialDensity g) (x-y))) =
      ∫ y, rieszPotential s y * D y := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => (show inner ℝ v (rieszPotential s y • gradient ρ (x-y)) = _ by
      rw [← real_inner_comm v,hEq])
  rw [hEq']
  change |-(∫ y, rieszPotential s y * D y) + ∫ y, k y*D y| ≤ _
  have hi : Integrable (fun y => -(rieszPotential s y*D y)) := hIp.neg
  have hz := integral_add hi hIK
  rw [integral_neg] at hz
  rw [← hz,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  have hsupp (y : Pos d) (hy : y ∉ closedBall 0 2) : |(1-cutε (epsSeq n) y)*rieszPotential s y| = 0 := by
    have hε : epsSeq n ≤ 1 := by
      unfold epsSeq
      have h₁ : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    rw [mem_closedBall_zero_iff,not_le] at hy
    simp [cutε_eq_one (epsSeq_pos _) (show 2*epsSeq n ≤ ‖y‖ by linarith)]
  have hBdI : Integrable (fun y : Pos d => |(1-cutε (epsSeq n) y)*rieszPotential s y|) := by
    refine (cut_potential_tail_integrable hs hsd 2).mono'
      (((measurable_const.sub (continuous_cutε _).measurable).mul (measurable_rieszPotential s)).abs.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    by_cases hy : y ∈ closedBall (0:Pos d) 2
    · rw [indicator_of_mem hy,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cutε_le_one _ _))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [cutε_nonneg (epsSeq n) y])
    · rw [indicator_of_notMem hy,hsupp y hy]
  refine integral_mono (hIp.neg.add hIK).norm (hBdI.const_mul _) (fun y => ?_)
  change ‖-(rieszPotential s y * D y)+k y*D y‖ ≤ M*‖v‖*|(1-cutε (epsSeq n) y)*rieszPotential s y|
  rw [show -(rieszPotential s y * D y)+k y*D y =
      -(D y * ((1-cutε (epsSeq n) y)*rieszPotential s y)) from by dsimp [k]; ring,
    norm_neg,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hpoint y) (abs_nonneg _)

end KineticRiesz.Impl.LaneH.SlowUltra
