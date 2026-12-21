module
public import KineticRiesz.Impl.LaneH.SlowUltra.ParticleMoment
public import KineticRiesz.Impl.LaneH.SlowUltra.ScaledRaw
public import KineticRiesz.Impl.LaneG.FailEntLower
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal ContDiff
variable {d N : ℕ}

theorem exactEndpoint_symmetric {s h t : ℝ} (hs : 0 < s) (hsd : s < d) (hh : 0 ≤ h)
    (ht : t ∈ Icc (-h) h) {P : Measure (Config d N)} (hP : IsSymmetric P) :
    IsSymmetric (P.map (exactFlowAt (odeField s 1) (-h) h t)) := by
  let Y := (exactFlowAt (odeField s 1) (-h) h t : Config d N → Config d N)
  have hY := measurable_exactFlowAt (Or.inl ⟨hs,hsd⟩) one_pos hh ht (N := N)
  intro σ
  let R := fun Z : Config d N => Z ∘ σ
  have hR : Measurable R := by fun_prop
  change (P.map Y).map R = P.map Y
  rw [Measure.map_map hR hY]
  have h := funext (exactFlowAt_comp_perm (Or.inl ⟨hs,hsd⟩) one_pos hh ht σ (N := N))
  have he : Y ∘ R = R ∘ Y := h
  rw [← he,← Measure.map_map hY hR]
  exact congrArg (fun Q : Measure (Config d N) => Q.map Y) (hP σ)

theorem label_moment_average {P : Measure (Config d N)} (hP : IsSymmetric P)
    (i : Fin N) {g : Phase d → ℝ} (hgm : Measurable g)
    (hI : ∀ j : Fin N, Integrable (fun Z : Config d N => g (Z j)) P) :
    (N:ℝ)*(∫ Z, g (Z i) ∂P) = ∫ Z, ∑ j : Fin N, g (Z j) ∂P := by
  have hEq (j : Fin N) : (∫ Z, g (Z j) ∂P) = ∫ Z, g (Z i) ∂P := by
    let σ := Equiv.swap i j
    let R := fun Z : Config d N => Z ∘ σ
    have hR : Measurable R := by fun_prop
    have hPmap : P.map R = P := hP σ
    have hi : σ i = j := Equiv.swap_apply_left i j
    have hm := integral_map (μ := P) hR.aemeasurable
      (hgm.comp (measurable_pi_apply i)).aestronglyMeasurable
    rw [hPmap] at hm
    change (∫ Z : Config d N, g (Z i) ∂P) = ∫ Z : Config d N, g (Z (σ i)) ∂P at hm
    rw [hi] at hm
    exact hm.symm
  rw [integral_finsetSum _ (fun j _ => hI j)]
  simp only [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A uniform single-particle second moment for the actual unconditioned
packet endpoint law, keeping the exact Coulomb/Riesz flow and product input. -/
theorem exact_endpoint_second_moment (hd : 2 ≤ d) {s h t : ℝ} (hs : 0 < s) (hsd : s < d)
    (hh : 0 ≤ h) (ht : t ∈ Icc (-h) h) {g : Phase d → ℝ}
    (hg : IsProbDensity g) (hgm : Measurable g) (hgE : VlasovEnergyFinite s g)
    (hgI : Integrable (fun z : Phase d => ‖z.1‖^2) (densMeas g))
    (i : Fin N) :
    let R := ((prodLaw g N).map (exactFlowAt (odeField s 1) (-h) h t)).map (fun Z => Z i)
    Integrable (fun z : Phase d => ‖z‖^2) R ∧
      (∫ z, ‖z‖^2 ∂R) ≤ 2*(∫ z, ‖z.1‖^2 ∂densMeas g) +(4*t^2+2)*vlasovEnergy s g := by
  intro R
  have hN : 0 < N := Nat.zero_lt_of_lt i.2
  let P := prodLaw g N
  let Y := (exactFlowAt (odeField s 1) (-h) h t : Config d N → Config d N)
  let Q := P.map Y
  have hY : Measurable Y := measurable_exactFlowAt (Or.inl ⟨hs,hsd⟩) one_pos hh ht
  have hNC : ∀ᵐ Z ∂P, NoCollision Z :=
    le_prodLaw_noCollision (by omega : 1 ≤ d) hg hgm (C := 1) (by rw [one_smul])
  let v := fun Z : Config d N => ∑ j, ‖(Z j).1‖^2
  let B := fun Z => 2*v Z + (4*t^2+2)*(N:ℝ)*particleEnergy s Z
  have hI₀ (j : Fin N) : Integrable (fun Z : Config d N => ‖(Z j).1‖^2) P := by
    rw [← prodLaw_eval N j hg] at hgI
    exact hgI.comp_measurable (measurable_pi_apply j)
  have hV : Integrable v P := integrable_finsetSum _ fun j _ => hI₀ j
  obtain ⟨hE,hEb⟩ := mean_particleEnergy_prod_le hs hg hgm hgE N
  have hBI : Integrable B P := (hV.const_mul _).add (hE.const_mul _)
  have hsum : ∀ᵐ Z ∂P, (∑ j, ‖Y Z j‖^2) ≤ B Z := by
    filter_upwards [hNC] with Z hz
    obtain ⟨w,hw0,hw⟩ := exists_global_flow hs.le one_pos hz
    have hYZ : Y Z = w t := exactFlowAt_eq hs.le hh hw0 hw ht
    rw [hYZ,← hw0]
    exact particle_phase_moment_sum hs hN hw t
  have hIj (j : Fin N) : Integrable (fun Z : Config d N => ‖Z j‖^2) Q := by
    apply (integrable_map_measure (((measurable_pi_apply j).norm.pow_const _).aestronglyMeasurable) hY.aemeasurable).2
    refine hBI.mono' (((measurable_pi_apply j).comp hY).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hsum] with Z hZ
    change ‖‖Y Z j‖^2‖ ≤ B Z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j => ‖Y Z j‖^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)).trans hZ
  have hsym : IsSymmetric Q := exactEndpoint_symmetric hs hsd hh ht (KineticRiesz.LaneE.prodLaw_isSymmetric hg N)
  have hRshape : R = Q.map (fun Z => Z i) := rfl
  have hRi : Integrable (fun z : Phase d => ‖z‖^2) R := by
    rw [hRshape]
    exact (integrable_map_measure (measurable_norm.pow_const _).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).2 (hIj i)
  refine ⟨hRi,?_⟩
  have hRmap : (∫ z, ‖z‖^2 ∂R) = ∫ Z : Config d N, ‖Z i‖^2 ∂Q := by
    rw [hRshape,integral_map (measurable_pi_apply i).aemeasurable (measurable_norm.pow_const _).aestronglyMeasurable]
  have hRavg := label_moment_average hsym i (measurable_norm.pow_const (2:ℕ)) hIj
  rw [← hRmap] at hRavg
  have hA (j : Fin N) : (∫ Z, ‖(Z j).1‖^2 ∂P) = ∫ z, ‖z.1‖^2 ∂densMeas g := by
    rw [← prodLaw_eval N j hg,integral_map (measurable_pi_apply j).aemeasurable
      (measurable_fst.norm.pow_const _).aestronglyMeasurable]
  have hMi := (integrable_finsetSum (Finset.univ : Finset (Fin N)) (fun j _ => hIj j)).comp_measurable hY
  have hAvg : (∫ Z, ∑ j, ‖Y Z j‖^2 ∂P) ≤ ∫ Z, B Z ∂P := integral_mono_ae hMi hBI hsum
  have hYmap : (∫ Z, ∑ j, ‖Z j‖^2 ∂Q) = ∫ Z, ∑ j, ‖Y Z j‖^2 ∂P :=
    integral_map hY.aemeasurable
      (Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).norm.pow_const _)).aestronglyMeasurable
  rw [hYmap] at hRavg
  rw [← hRavg] at hAvg
  change _ ≤ ∫ Z, 2*v Z + ((4*t^2+2)*(N:ℝ))*particleEnergy s Z ∂P at hAvg
  rw [integral_add (hV.const_mul _) (hE.const_mul _),integral_const_mul,integral_const_mul] at hAvg
  have hv : (∫ Z, v Z ∂P) = (N:ℝ)*(∫ z, ‖z.1‖^2 ∂densMeas g) := by
    unfold v
    rw [integral_finsetSum _ (fun j _ => hI₀ j)]
    simp only [hA,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hv] at hAvg
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hb := mul_le_mul_of_nonneg_left hEb (show 0 ≤ (4*t^2+2)*(N:ℝ) by positivity)
  apply (mul_le_mul_iff_right₀ hNr).1
  nlinarith

end KineticRiesz.Impl.LaneH.SlowUltra
