module
public import KineticRiesz.Impl.LaneH.SlowUltra.ContinuumEnergySlice
public import KineticRiesz.Impl.LaneD.X7gKin
public import KineticRiesz.Impl.LaneD.X7gPair
public import KineticRiesz.Impl.LaneD.X7gSym
public import KineticRiesz.Impl.LaneD.X7gPush

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology Metric KineticRiesz
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay
open KineticRiesz.Impl.LaneE.SingIBP KineticRiesz.Impl.LaneD.X7g
open scoped ENNReal ContDiff
variable {d : ℕ}

/-- A genuine error estimate for the sum of the kinetic and regularized
interaction derivatives. The small factor is the norm of the difference of
the potentials, not that of the difference of the forces. -/
theorem cut_energy_derivative_rate {s B : ℝ} (hs : 0 < s) (hsd : s < d)
    (hB : 0 < B) {g : Phase d → ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsSmoothRieszSol s 1 g 0 B F) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 F 0 B Φ) (hK : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ u ∈ Icc (0 : ℝ) B,
      |(∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (F u) (Φ u z).1) * g z) +
        ∫ q : Phase d × Phase d,
          fderiv ℝ (fun y => cutε (epsSeq n) y • rieszPotential s y)
            ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (g q.1 * g q.2)| ≤
        C * ∫ y : Pos d, |(1-cutε (epsSeq n) y)*rieszPotential s y| := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,hsd⟩
  obtain ⟨Y,_,hYc,_,_,_,hΦY,_⟩ := charFlow_eq_flow_mp hs' hB le_rfl hB.le hF hΦ
  have hgc : Continuous g := by
    have := (contDiff_slice (show (0:ℝ) ∈ Icc (0:ℝ) B from ⟨le_rfl,hB.le⟩) hF.smooth).continuous
    rwa [hF.initial] at this
  have hgi := hgc.integrable_of_hasCompactSupport (μ := volume) hK
  obtain ⟨R₀,hR₀⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := B)).prod hK).exists_bound_of_continuousOn hYc.continuousOn
  let R := max 0 R₀
  have hR : 0 ≤ R := le_max_left _ _
  have hFslice (u : Icc (0:ℝ) B) : ContDiff ℝ ∞ (F u) := contDiff_slice u.2 hF.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (u : Icc (0:ℝ) B) z,
      ‖z‖^L * ‖iteratedFDeriv ℝ k (F u) z‖ ≤ C := by
    intro k L
    obtain ⟨C,hC⟩ := hF.decay k L
    exact ⟨C,fun u z => hC u u.2 z k le_rfl⟩
  have hρ : DecayAllU ((d:ℝ)+2) (fun u : Icc (0:ℝ) B => spatialDensity (F u)) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using decayAll_spatialDensity hFslice hdec (d+2)
  have hG := decayAll_gradient hρ
  obtain ⟨M,hM,_,hGsup,_⟩ := hG.sup_L1 (by linarith : (d:ℝ) < (d:ℝ)+2)
  refine ⟨2*M*R*(∫ z, |g z|),by positivity,fun n u hu => ?_⟩
  let X := fun z : Phase d => (Y u z).1
  let V := fun z : Phase d => (Y u z).2
  have hYu : Continuous (Y u) := hYc.comp (continuous_const.prodMk continuous_id)
  have hXc : Continuous X := hYu.fst
  have hVc : Continuous V := hYu.snd
  have hVR (z : Phase d) (hz : z ∈ tsupport g) : ‖V z‖ ≤ R :=
    (norm_snd_le _).trans ((hR₀ (u,z) ⟨hu,hz⟩).trans (le_max_right _ _))
  let k : Pos d → ℝ := fun y => cutε (epsSeq n) y • rieszPotential s y
  have hk : ContDiff ℝ 1 k := contDiff_cut_smul (contDiffOn_rieszPotential s) (epsSeq_pos n)
  have hkc := hk.continuous_fderiv one_ne_zero
  have hke : ∀ y, k (-y) = k y := cutKernel_even (epsSeq n) s
  have hj : Integrable (fun q : Phase d × Phase d =>
      fderiv ℝ k (X q.1-X q.2) (V q.1) * (g q.1*g q.2)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((hkc.comp ((hXc.comp continuous_fst).sub (hXc.comp continuous_snd))).clm_apply
        (hVc.comp continuous_fst)).mul ((hgc.comp continuous_fst).mul (hgc.comp continuous_snd)))
    · apply HasCompactSupport.intro (hK.prod hK)
      intro q hq
      rcases not_and_or.1 hq with hq | hq
      · rw [image_eq_zero_of_notMem_tsupport hq,zero_mul,mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hq,mul_zero,mul_zero]
  let J := fun z : Phase d => ∫ z', fderiv ℝ k (X z-X z') (V z) * g z'
  let E := fun z : Phase d => inner ℝ (V z) (rieszFieldSmooth s (F u) (X z))
  have hcut : (∫ q : Phase d × Phase d, fderiv ℝ k (X q.1-X q.2) (V q.1-V q.2) * (g q.1*g q.2)) =
       ∫ z, 2*J z*g z := by
    rw [pair_sym hke (hk.differentiable one_ne_zero) hj]
    rw [Measure.volume_eq_prod] at hj ⊢
    rw [integral_prod _ hj,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    simp only [J,mul_assoc (2:ℝ),← integral_mul_const]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  have hJI : Integrable (fun z => 2*J z*g z) := by
    rw [Measure.volume_eq_prod] at hj
    refine (hj.integral_prod_left.const_mul 2).congr (ae_of_all _ fun z => ?_)
    simp only [J,mul_assoc (2:ℝ),← integral_mul_const]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  have hEI : Integrable (fun z => 2*E z*g z) := by
    have hFc : Continuous (rieszFieldSmooth s (F u)) :=
      (KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs' hFslice hdec ⟨u,hu⟩).continuous
    exact ((continuous_const.mul (hVc.inner (hFc.comp hXc))).mul hgc).integrable_of_hasCompactSupport hK.mul_left
  simp_rw [hΦY u hu]
  change |(∫ z,2*E z*g z) + ∫ q : Phase d × Phase d, fderiv ℝ k
    (X q.1-X q.2) (V q.1-V q.2)*(g q.1*g q.2)| ≤ _
  rw [hcut,← integral_add hEI hJI,← Real.norm_eq_abs]
  let I : ℝ := ∫ y : Pos d, |(1-cutε (epsSeq n) y)*rieszPotential s y|
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hfK := smooth_sol_slice_hasCompactSupport hs hsd hB hK hF hu
  have hBnd (z : Phase d) : |E z+J z| ≤ M*‖V z‖*I := by
    have hq := integral_sol_comp_flow hs hsd hB hF hΦ hu
      (fun p => fderiv ℝ k (X z-p.1) (V z))
    simp_rw [hΦY u hu] at hq
    change (∫ p : Phase d, fderiv ℝ k (X z-p.1) (V z)*F u p) = J z at hq
    rw [← hq]
    exact cut_force_pairing_defect hs hsd hM (hFslice ⟨u,hu⟩).continuous hfK
      ⟨hρ.1 ⟨u,hu⟩,fun j => let ⟨C,hC⟩ := hρ.2 j; ⟨C,hC ⟨u,hu⟩⟩⟩
      ⟨hG.1 ⟨u,hu⟩,fun j => let ⟨C,hC⟩ := hG.2 j; ⟨C,hC ⟨u,hu⟩⟩⟩
      (hGsup ⟨u,hu⟩) n (X z) (V z)
  have he : ∀ z : Phase d, ‖2*E z*g z+2*J z*g z‖ ≤ (2*M*R*I)*|g z| := by
    intro z
    by_cases hz : z ∈ tsupport g
    · rw [show 2*E z*g z+2*J z*g z = 2*(E z+J z)*g z by ring,norm_mul,norm_mul,
        Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hMz : M*‖V z‖*I ≤ M*R*I :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hVR z hz) hM) hI
      calc
        _ ≤ 2*(M*R*I)*|g z| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hBnd z).trans hMz) (by norm_num)) (abs_nonneg _)
        _ = _ := by ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  calc
    _ ≤ ∫ z, (2*M*R*I)*|g z| := norm_integral_le_of_norm_le (hgi.abs.const_mul _) (ae_of_all _ he)
    _ = (2*M*R*(∫ z, |g z|))*I := by rw [integral_const_mul]; ring

end KineticRiesz.Impl.LaneH.SlowUltra
