module
public import KineticRiesz.Impl.LaneH.SlowUltra.ContinuumEnergyAll
public import KineticRiesz.Impl.LaneH.SlowUltra.StageEnvelope
public import KineticRiesz.Impl.LaneH.SlowUltra.MixEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.StageJointLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD.X7g KineticRiesz.Impl.LaneD.LocalCont
open scoped ENNReal ContDiff
variable {d : ℕ}

theorem smooth_solution_energy_fwd_all_s {s B : ℝ} (hs : 0 < s) (hsd : s < d)
    (hB : 0 < B) {g : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g)
    (hK : HasCompactSupport g) {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 B F)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B) :
    vlasovEnergy s (F t) = vlasovEnergy s g := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,hsd⟩
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow hs' hF le_rfl hB.le
  have he := energy_conservation_all_s hs hsd hB hF hΦ hK ht
  have hki := kineticPart_eq_lagrange hs' hB hF hΦ ht
  have hpi := interactionPos_eq_lagrange hs' hB hF hΦ ht
  obtain ⟨Y,_,hYc,_,_,_,hΦY,_⟩ := charFlow_eq_flow_mp hs' hB le_rfl hB.le hF hΦ
  have hm : Measurable (Φ t) := by
    rw [funext (hΦY t ht)]
    exact (hYc.comp (continuous_const.prodMk continuous_id)).measurable
  have hklag : (kineticPart (F t)).toReal = ∫ z, ‖(Φ t z).2‖^2 * g z := by
    rw [hki,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (hg.1 z))
      ((hm.snd.norm.pow_const _).mul hgc.measurable).aestronglyMeasurable]
  have hplag : (interactionPos s (F t)).toReal =
      ∫ q : Phase d × Phase d, rieszPotential s ((Φ t q.1).1-(Φ t q.2).1)*(g q.1*g q.2) := by
    have hA (q : Phase d × Phase d) := rieszPotential_nonneg_of_pos hs ((Φ t q.1).1-(Φ t q.2).1)
    have hmA := (measurable_rieszPotential s).comp ((hm.comp measurable_fst).fst.sub (hm.comp measurable_snd).fst)
    rw [hpi,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q =>
      mul_nonneg (hA q) (mul_nonneg (hg.1 _) (hg.1 _)))
      (hmA.mul ((hgc.measurable.comp measurable_fst).mul (hgc.measurable.comp measurable_snd))).aestronglyMeasurable]
    congr 1
    exact lintegral_congr (fun q => by rw [ENNReal.ofReal_mul (hA q),ENNReal.ofReal_mul (hg.1 _),mul_assoc])
  have hgE := energy_eq_phase_integrals hs hgc.measurable hg.1
  have hEt : 2 * vlasovEnergy s (F t) = (∫ z, ‖(Φ t z).2‖^2 * g z) +
      ∫ q : Phase d × Phase d, rieszPotential s ((Φ t q.1).1-(Φ t q.2).1)*(g q.1*g q.2) := by
    rw [vlasovEnergy,interactionNeg_eq_zero hs,ENNReal.toReal_zero,sub_zero,hklag,hplag]
    ring
  linarith only [hEt,hgE,he]

theorem smooth_solution_energy_left_all_s {s h : ℝ} (hs : 0 < s) (hsd : s < d)
    (hh : 0 < h) {g : Phase d → ℝ} (hg : IsProbDensity g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g (-h) h F)
    (hK : HasCompactSupport (F (-h))) :
    vlasovEnergy s (F (-h)) = vlasovEnergy s g := by
  have ht : -h ∈ Icc (-h) h := ⟨le_rfl,by linarith⟩
  have hg' := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg (by linarith) (neg_nonpos.mpr hh.le) hh.le hF (-h) ht
  have hgc := (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hF.smooth).continuous
  have hShift : IsSmoothRieszSol s 1 (F (-h)) 0 (2*h) (fun t => F (t-h)) := by
    have he := sol_shift h hF
    convert he using 2 <;> linarith
  have he := smooth_solution_energy_fwd_all_s hs hsd (show 0<2*h by positivity) hg' hgc hK hShift
      (show h ∈ Icc (0:ℝ) (2*h) from ⟨hh.le,by linarith⟩)
  change vlasovEnergy s (F (h-h)) = vlasovEnergy s (F (-h)) at he
  rw [sub_self,hF.initial] at he
  exact he.symm

theorem CompactStage.central_energy_error_large {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hε : 0 ≤ ε)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂A.centralLaw N) ≤
      ENNReal.ofReal (2*ε+δ) := by
  let g : PacketParams d A.L → Phase d → ℝ := gZero G₀ A.ℓ
  have := A.hπ
  have hp (w : PacketParams d A.L) : IsProbDensity (g w) ∧ Continuous (g w) ∧ HasCompactSupport (g w) := by
    have h := g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ w
    exact ⟨G4b.isProbDensity_gZero A.hL hGP A.hℓ w,h.1.continuous,h.2⟩
  have he : ∀ᵐ w ∂A.π, vlasovEnergy s (g w) = vlasovEnergy s (A.sol w (-A.h)) := by
    filter_upwards [A.hsol,A.hKs] with w hw hK
    exact (smooth_solution_energy_left_all_s hs hsd A.hpos (hp w).1 hw.1
      (A.hK.of_isClosed_subset (isClosed_tsupport _) hK.1)).symm
  have h := A.hE
  let L := fun p : PacketParams d A.L × Bool => ENNReal.ofReal |vlasovEnergy s (gBr hd A.sol A.h p)-vlasovEnergy s f|
  have hL : Measurable L := A.hEM.sub measurable_const |>.abs.ennreal_ofReal
  change (∫⁻ w, ‖vlasovEnergy s (gBr hd A.sol A.h w) - vlasovEnergy s f‖ₑ ∂(A.π.prod fairBool)) ≤ _ at h
  simp_rw [Real.enorm_eq_ofReal_abs] at h
  change (∫⁻ w, L w ∂(A.π.prod fairBool)) ≤ _ at h
  rw [lintegral_prod_uniformBool A.π hL] at h
  have hLeft : (∫⁻ w, ENNReal.ofReal |vlasovEnergy s (g w)-vlasovEnergy s f| ∂A.π) ≤ ENNReal.ofReal (2*ε) := by
    have he' : (fun w => ENNReal.ofReal |vlasovEnergy s (g w)-vlasovEnergy s f|) =ᵐ[A.π] fun w => L (w,false) :=
      he.mono (fun w hw => by
        change ENNReal.ofReal |vlasovEnergy s (g w)-vlasovEnergy s f| = L (w,false)
        rw [hw]
        rfl)
    rw [lintegral_congr_ae he']
    calc
      _ ≤ (2:ℝ≥0∞)*(2⁻¹*((∫⁻ w, L (w,true) ∂A.π)+(∫⁻ w, L (w,false) ∂A.π))) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
        exact le_add_left (by rfl : (∫⁻ w, L (w,false) ∂A.π) ≤ ∫⁻ w, L (w,false) ∂A.π)
      _ ≤ 2*ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (2*ε) := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  exact mixture_energy_large (g := g) hd hs hsd A.π (A.measurable_central hG) (ae_of_all _ hp)
    (measurable_vlasovEnergy (A.measurable_central hG) s) (vlasovEnergy s f) (by positivity) hLeft δ hδ

#print axioms smooth_solution_energy_fwd_all_s
#print axioms smooth_solution_energy_left_all_s
#print axioms CompactStage.central_energy_error_large

end KineticRiesz.Impl.LaneH.SlowUltra
