module
public import KineticRiesz.LaneG.FailureContScale
public import KineticRiesz.Impl.LaneD.SpatialDecay
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open KineticRiesz MeasureTheory Set Filter Topology Module
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD
open scoped ContDiff ENNReal
variable {d : ℕ}

theorem det_phaseScale_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearMap.det (((phaseScale d ha hb : Phase d ≃L[ℝ] Phase d) : Phase d →L[ℝ] Phase d) :
      Phase d →ₗ[ℝ] Phase d) = a ^ d * b ^ d := by
  have e : (((phaseScale d ha hb : Phase d ≃L[ℝ] Phase d) : Phase d →L[ℝ] Phase d) :
      Phase d →ₗ[ℝ] Phase d) = (a • (LinearMap.id : Pos d →ₗ[ℝ] Pos d)).prodMap
         (b • (LinearMap.id : Pos d →ₗ[ℝ] Pos d)) := by
    apply LinearMap.ext
    intro z
    exact phaseScale_apply ha hb z
  rw [e,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_smul,
    LinearMap.det_id,mul_one,mul_one,finrank_euclideanSpace_fin]

def stretchV (d : ℕ) {T : ℝ} (hT : 0 < T) : Phase d ≃L[ℝ] Phase d :=
  phaseScale d one_ne_zero hT.ne'

theorem stretchV_symm_apply {T : ℝ} (hT : 0 < T) (z : Phase d) :
    (stretchV d hT).symm z = (z.1,T⁻¹ • z.2) := by
  apply (stretchV d hT).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,stretchV,phaseScale_apply,smul_smul,mul_inv_cancel₀ hT.ne',
    one_smul,one_smul]

theorem stretch_density_apply {T : ℝ} (hT : 0 < T) (g : Phase d → ℝ) (z : Phase d) :
    pushDens (stretchV d hT) g z = (T^d)⁻¹ * g (z.1,T⁻¹ • z.2) := by
  rw [pushDens,stretchV_symm_apply,stretchV,det_phaseScale_two,one_pow,one_mul,abs_of_pos (by positivity)]

theorem stretch_spatialDensity {T : ℝ} (hT : 0 < T) (g : Phase d → ℝ) :
    spatialDensity (pushDens (stretchV d hT) g) = spatialDensity g := by
  funext x
  simp only [spatialDensity,stretch_density_apply,integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Pos d))
    (fun v : Pos d => g (x,v)) hT.le,finrank_euclideanSpace_fin,smul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hT.ne'),one_mul]

theorem stretch_spatial_decay {T : ℝ} (hT : 0 < T) {a b s κ : ℝ}
    {g : Phase d → ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsSmoothRieszSol s κ g a b F) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (pushDens (stretchV d hT) (F t)) z‖ ≤ C := by
  let P := stretchV d hT
  let I : Phase d →L[ℝ] Phase d := P.symm
  let B : ℝ := max 1 ‖I‖
  let c : ℝ := (T^d)⁻¹
  have hP : ∀ t, pushDens P (F t) = c • (F t ∘ I) := by
    intro t; funext z
    change pushDens (stretchV d hT) (F t) z = c * F t ((stretchV d hT).symm z)
    rw [stretch_density_apply,stretchV_symm_apply]
  intro k L
  obtain ⟨C,hC⟩ := hF.decay k L
  refine ⟨‖(P : Phase d →L[ℝ] Phase d)‖ ^ L * |c| * B ^ k * C,fun t ht z j hj => ?_⟩
  have hsl := SpatialDecay.contDiff_slice ht hF.smooth
  have hj' : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hb : ‖z‖ ≤ ‖(P : Phase d →L[ℝ] Phase d)‖ * ‖I z‖ := by
    have hz := (P : Phase d →L[ℝ] Phase d).le_opNorm (I z)
    change ‖P (P.symm z)‖ ≤ _ at hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
  have h1 : ‖iteratedFDeriv ℝ j (F t ∘ I) z‖ ≤ ‖iteratedFDeriv ℝ j (F t) (I z)‖ * ‖I‖ ^ j := by
    rw [I.iteratedFDeriv_comp_right hsl z hj']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hI : ‖I‖ ^ j ≤ B ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans (pow_le_pow_right₀ (le_max_left _ _) hj)
  rw [show stretchV d hT = P from rfl,hP t,iteratedFDeriv_const_smul_apply
    ((hsl.comp I.contDiff).contDiffAt.of_le hj'),norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ (‖(P : Phase d →L[ℝ] Phase d)‖ * ‖I z‖)^L *
          (|c| * (‖iteratedFDeriv ℝ j (F t) (I z)‖ * B^k)) := by
      gcongr
      exact h1.trans (mul_le_mul_of_nonneg_left hI (norm_nonneg _))
    _ = ‖(P : Phase d →L[ℝ] Phase d)‖ ^ L * |c| * B ^ k *
          (‖I z‖^L * ‖iteratedFDeriv ℝ j (F t) (I z)‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC t ht (I z) j hj) (by positivity)

/-- Compress a physical observation time T to time one by stretching
velocity and changing the coupling to κ T². Position is unchanged. -/
theorem stretch_velocity_time {s κ T : ℝ} (hT : 0 < T)
    {g : Phase d → ℝ} {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s κ g 0 T F) :
    IsSmoothRieszSol s (κ*T^2) (pushDens (stretchV d hT) g) 0 1
      (fun t => pushDens (stretchV d hT) (F (T*t))) := by
  let P := stretchV d hT
  let I : Phase d →L[ℝ] Phase d := P.symm
  let c : ℝ := (T^d)⁻¹
  have hIt (z : Phase d) : I z = (z.1, T⁻¹ • z.2) := stretchV_symm_apply hT z
  have hpush (t : ℝ) (z : Phase d) : pushDens P (F t) z = c * F t (I z) := by
    rw [hIt]; exact stretch_density_apply hT (F t) z
  have htT {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T*t ∈ Icc 0 T :=
    ⟨mul_nonneg hT.le ht.1,by simpa using mul_le_mul_of_nonneg_left ht.2 hT.le⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => (T*z.1,I z.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk (I.contDiff.comp contDiff_snd)
    have hs := hF.smooth.comp hp.contDiffOn (fun (p : ℝ × Phase d)
      (hp : p ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set (Phase d))) => ⟨htT hp.1,mem_univ _⟩)
    exact (contDiffOn_const.mul hs).congr (fun p _ => hpush _ _)
  · rw [mul_zero,hF.initial]
  · intro k L
    obtain ⟨C,hC⟩ := stretch_spatial_decay hT hF k L
    exact ⟨C,fun t ht z j hj => hC _ (htT ht) z j hj⟩
  · intro t ht x
    simp_rw [stretch_density_apply]
    exact ((hF.density_integrable _ (htT ht) x).comp_smul (inv_ne_zero hT.ne')).const_mul _
  · intro t ht x
    rw [stretch_spatialDensity]
    exact hF.force_integrable _ (htT ht) x
  · intro t ht z
    have hρ : rieszFieldSmooth s (pushDens P (F (T*t))) = rieszFieldSmooth s (F (T*t)) := by
      unfold rieszFieldSmooth; rw [stretch_spatialDensity]
    have hs := SpatialDecay.contDiff_slice (htT ht) hF.smooth
    let D := fderiv ℝ (F (T*t)) (I z)
    have hD : fderiv ℝ (pushDens P (F (T*t))) z = c • (D.comp I) := by
      have ht' := ((hs.differentiable (by simp) (I z)).hasFDerivAt.comp z I.hasFDerivAt).const_mul c
      have hh : (fun y => c * (F (T*t) ∘ I) y) = pushDens P (F (T*t)) :=
        (funext (hpush _)).symm
      rw [hh] at ht'
      exact ht'.fderiv
    have hEq := hF.equation (T*t) (htT ht) (I z)
    let A := (I z).2
    let E := rieszFieldSmooth s (F (T*t)) z.1
    have hA : T • A = z.2 := by rw [show A = T⁻¹ • z.2 from congrArg Prod.snd (hIt z),smul_smul,
      mul_inv_cancel₀ hT.ne',one_smul]
    have hE : I (z.2, (κ*T^2) • E) = T • (A, κ • E) := by
      rw [hIt]
      refine Prod.ext hA.symm ?_
      change T⁻¹ • ((κ*T^2) • E) = T • (κ • E)
      rw [smul_smul,smul_smul]
      congr 1
      field_simp
    have htder : HasDerivWithinAt (fun u : ℝ => T*u) T (Icc 0 1) t := by
      simpa only [id_eq,mul_one] using (hasDerivWithinAt_id t (Icc (0:ℝ) 1)).const_mul T
    have h' := (hEq.scomp t htder (fun _ hu => htT hu)).const_mul c
    refine (h'.congr (fun u _ => hpush _ _) (hpush _ _)).congr_deriv ?_
    rw [hρ,hD]
    simp only [add_zero,smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hI0 := congrArg (fun p : Phase d => p.1) (hIt z)
    change (I z).1 = z.1 at hI0
    rw [hI0]
    change c * (T * -D (A,κ • E)) = -(c * D (I (z.2,(κ*T^2) • E)))
    rw [hE,map_smul,smul_eq_mul]
    ring

end KineticRiesz.Impl.LaneH.SlowUltra
