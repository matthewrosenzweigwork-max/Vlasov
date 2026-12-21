module
public import KineticRiesz.Pro.PrManyEnergyGate
public import KineticRiesz.Pro.PrManyTransfer
public import KineticRiesz.Pro.ThMainRestore
public import KineticRiesz.Impl.LaneG.FailEntLabelMix
public import KineticRiesz.LaneG.FailureLaw
public import KineticRiesz.Pro.ThMainKL

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany

open KineticRiesz.LaneF KineticRiesz.LaneG
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Pro.ThMain (blend)
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
attribute [local instance] phaseHaar configHaar

variable {d q n N : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t s r E L η : ℝ} {side : Fin n → Fin q → ℕ}

theorem symmLaw_mono {A B : Measure (Config d N)} (hab : A ≤ B) :
    symmLaw A ≤ symmLaw B := by
  rw [symmLaw, symmLaw]
  exact smul_le_smul_left _ <| Measure.le_iff.mpr fun U hU => by
    simp only [Measure.coe_finsetSum,Finset.sum_apply]
    exact Finset.sum_le_sum fun σ _ => Measure.map_mono hab (measurable_comp_perm σ) U

theorem symmLaw_mass (A : Measure (Config d N)) :
    symmLaw A univ = A univ := by
  rw [symmLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,smul_eq_mul]
  simp_rw [Measure.map_apply (measurable_comp_perm _) MeasurableSet.univ, preimage_univ]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

theorem arrayLaw_mass' (e : Fin N ≃ Vertex side) (A : Measure (DataSp d q n side)) :
    arrayLaw hq N A univ = A univ := by
  have hl : Measurable (labelled hq e) := labelled_measurable hq e
  rw [array_symm e, symmLaw_mass, Measure.map_apply hl MeasurableSet.univ, preimage_univ]

theorem arrayLaw_mono' (e : Fin N ≃ Vertex side) {A B : Measure (DataSp d q n side)}
    (hle : A ≤ B) :
    arrayLaw hq N A ≤ arrayLaw hq N B := by
  rw [array_symm e,array_symm e]
  exact symmLaw_mono (Measure.map_mono hle (labelled_measurable hq e))

theorem symmLaw_vertex_le (A : Measure (Config d N)) (i : Fin N) {V : Measure (Phase d)}
    (h : ∀ j : Fin N, A.map (fun Z => Z j) ≤ V) :
    (symmLaw A).map (fun Z => Z i) ≤ V := by
  apply Measure.le_iff.mpr
  intro U hU
  let H := (fun Z : Config d N => Z i) ⁻¹' U
  have hH : MeasurableSet H := measurable_pi_apply i hU
  rw [Measure.map_apply (measurable_pi_apply i) hU, symmLaw, Measure.smul_apply,
    Measure.coe_finsetSum, Finset.sum_apply,smul_eq_mul]
  have hj (σ : Equiv.Perm (Fin N)) : A.map (fun Z => Z ∘ σ) H ≤ V U := by
    rw [Measure.map_apply (measurable_comp_perm σ) hH]
    exact (Measure.map_apply (measurable_pi_apply (σ i)) hU).symm.le.trans (h (σ i) U)
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ *
          ∑ _σ : Equiv.Perm (Fin N), V U := by
          exact mul_le_mul_right (Finset.sum_le_sum fun σ _ => hj σ) _
    _ = V U := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
             (ENNReal.natCast_ne_top _),one_mul]

/-- The retention experiment uses the original input joint distribution, then smooth
density thinning, the physical energy gate, and a strictly subunit scalar. -/
def retainedData (e : Fin N ≃ Vertex side) (R : Measure (Config d n))
    (f : Config d N → ℝ) (μ : Phase d → ℝ) (u s r E L η : ℝ) : Measure (DataSp d q n side) :=
  (ENNReal.ofReal (1+η))⁻¹ • (rawExperiment e (thinReps μ u R) f).withDensity
    (fun ξ => ENNReal.ofReal (energyWeight s r E L (labelled hq e ξ)))

theorem retainedData_le (e : Fin N ≃ Vertex side) (R : Measure (Config d n))
    {f : Config d N → ℝ} (hf : GoodNoise e t f)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (hη : 0 ≤ η) :
    retainedData (hq := hq) e R f μ u s r E L η ≤ rawExperiment e R f := by
  have ha : (ENNReal.ofReal (1+η))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have := hf.2.2.2.1
  unfold retainedData
  let ν := (rawExperiment e (thinReps μ u R) f).withDensity
    (fun ξ => ENNReal.ofReal (energyWeight s r E L (labelled hq e ξ)))
  have hν : (ENNReal.ofReal (1+η))⁻¹ • ν ≤ ν := by
    calc
      _ ≤ (1 : ℝ≥0∞) • ν := by
        apply Measure.le_iff.mpr
        intro U _
        rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_left ha _
      _ = _ := one_smul _ _
  change (ENNReal.ofReal (1+η))⁻¹ • ν ≤ _
  refine hν.trans ?_
  unfold ν
  calc
    _ ≤ rawExperiment e (thinReps μ u R) f := by
      calc
        _ ≤ (rawExperiment e (thinReps μ u R) f).withDensity (fun _ => 1) :=
          withDensity_mono (ae_of_all _ fun x => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (energyWeight_bounds s r E L _).2)
        _ = _ := withDensity_one
    _ ≤ _ := Measure.map_mono (Measure.prod_mono (thinReps_le hb hu R) le_rfl) (latent_meas e)

theorem retainedData_noise (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsProbabilityMeasure R] {f : Config d N → ℝ} {θ : ℝ}
    (hf : GoodNoise e t f) (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (hη : 0 ≤ η) (ht : 0 < t) (hsmall : 2*t ≤ Real.exp (-(n:ℝ)^θ)) :
    ∀ᵐ ξ ∂retainedData (hq := hq) e R f μ u s r E L η, NoiseOK θ ξ.2.1 ξ.2.2 :=
  (ae_mono (retainedData_le (s := s) (r := r) (E := E) (L := L) e R hf hb hu hη))
    (arbitrary_experiment_noise e hf ht hsmall)

theorem retainedData_vertex_le (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsFiniteMeasure (thinReps μ u R)] {f : Config d N → ℝ} (hf : GoodNoise e t f)
    (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (hη : 0 ≤ η) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (j : Fin N) (hR : R.map (fun Z => Z (e j).1) ≤ ENNReal.ofReal (1+η) • densMeas μ) :
    ((retainedData (hq := hq) e R f μ u s r E L η).map (labelled hq e)).map (fun Z => Z j) ≤ densMeas μ := by
  have hm : Measurable (fun ξ : DataSp d q n side => arrayMap hq ξ (e j)) :=
    (measurable_pi_apply j).comp (labelled_measurable hq e)
  have hW : (rawExperiment e (thinReps μ u R) f).withDensity
        (fun ξ => ENNReal.ofReal (energyWeight s r E L (labelled hq e ξ))) ≤
      rawExperiment e (thinReps μ u R) f := by
    calc
      _ ≤ (rawExperiment e (thinReps μ u R) f).withDensity (fun _ => 1) :=
        withDensity_mono (ae_of_all _ fun x => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (energyWeight_bounds s r E L _).2)
      _ = _ := withDensity_one
  have hl : Measurable (labelled hq e) := labelled_measurable hq e
  have hj : Measurable (fun Z : Config d N => Z j) := measurable_pi_apply j
  have hm' : ((retainedData (hq := hq) e R f μ u s r E L η).map (labelled hq e)).map
      (fun Z : Config d N => Z j) =
        (retainedData (hq := hq) e R f μ u s r E L η).map
          (fun ξ : DataSp d q n side => arrayMap hq ξ (e j)) :=
    Measure.map_map hj hl
  rw [hm']
  unfold retainedData
  rw [Measure.map_smul _ hm.aemeasurable]
  calc
    _ ≤ (ENNReal.ofReal (1+η))⁻¹ • (ENNReal.ofReal (1+η) • densMeas μ) :=
      smul_le_smul_left _ ((Measure.map_mono hW hm).trans (thin_vertex_dom e hf hS hb hu ht hmargin j hR))
    _ = _ := by
      rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        ENNReal.ofReal_ne_top, one_smul]

theorem retainedData_smooth (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsFiniteMeasure (thinReps μ u R)] {f : Config d N → ℝ} (hf : GoodNoise e t f)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (hr : 0 < r) (hη : 0 ≤ η) :
    ∃ A : Config d N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A ∧ HasCompactSupport A ∧
      (∀ Z, 0 ≤ A Z) ∧ arrayLaw hq N (retainedData (hq := hq) e R f μ u s r E L η) = configMeas A := by
  obtain ⟨B,hB⟩ := bump_exists_radius hb
  have hS : ∀ᵐ z ∂thinReps μ u R, ∀ i, ‖z i‖ ≤ |B| := by
    filter_upwards [thinReps_ae_lower hb hu R] with z hz
    intro i
    exact (le_of_not_gt fun hgt => (hu.trans (hz i)).ne' (hB _ hgt)).trans (le_abs_self B)
  obtain ⟨A,hAs,hAc,hA0,hA⟩ := rawExperiment_smooth (hq := hq) e hf hS
  let W : Config d N → ℝ := energyWeight s r E L
  let V : Config d N → ℝ := (1+η)⁻¹ • (W * A)
  have hWs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W := energyWeight_smooth s E L hr
  have hVs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V :=
    contDiff_const.smul (hWs.mul hAs)
  have hVc : HasCompactSupport V := by
    change HasCompactSupport ((fun _ : Config d N => (1+η)⁻¹) • (W * A))
    exact HasCompactSupport.smul_left (HasCompactSupport.mul_left hAc)
  have hV0 (Z : Config d N) : 0 ≤ V Z := by
    change 0 ≤ (1+η)⁻¹ * (W Z * A Z)
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (mul_nonneg (energyWeight_bounds s r E L Z).1 (hA0 Z))
  have hmap : (retainedData (hq := hq) e R f μ u s r E L η).map (labelled hq e) = configMeas V := by
    unfold retainedData
    have hl : Measurable (labelled hq e) := labelled_measurable hq e
    rw [Measure.map_smul _ hl.aemeasurable]
    change (ENNReal.ofReal (1+η))⁻¹ • ((rawExperiment e (thinReps μ u R) f).withDensity
      ((fun z => ENNReal.ofReal (W z)) ∘ labelled hq e)).map (labelled hq e) = _
    have hAm := hAs.continuous.measurable.ennreal_ofReal
    have hWm : Measurable (fun z => ENNReal.ofReal (W z)) :=
      hWs.continuous.measurable.ennreal_ofReal
    rw [map_density_pullback _ hl hWm, hA]
    unfold configMeas
    rw [← withDensity_mul _ hAm hWm, ← withDensity_smul _ (hAm.mul hWm)]
    congr 1
    funext Z
    simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,V,W]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith : 0 ≤ 1+η)),
      ENNReal.ofReal_mul (energyWeight_bounds s r E L Z).1,
      ENNReal.ofReal_inv_of_pos (by linarith : 0 < 1+η),mul_comm _ (ENNReal.ofReal (A Z))]
  obtain ⟨h1,h2⟩ := smooth_relabel hVs hVc
  refine ⟨symmDens V,h1,h2,symmDens_nonneg hV0,?_⟩
  rw [array_symm e,hmap]
  exact symmLaw_withDensity_ofReal symmetric_volume hVs.continuous.measurable hV0

/-- Positive-mass retained data yield the exact first marginal after the checked restoration.
The sublaw remains contained in the full law; its distribution on the original representatives
is not replaced by the residual product. -/
theorem restore_of_retained (e : Fin N ≃ Vertex side)
    {P : Measure (DataSp d q n side)} {A : Config d N → ℝ}
    (hs : KineticRiesz.IsRotationAdmissible s q hq μ)
    (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) (hμc : HasCompactSupport μ)
    (hN : 1 ≤ N) (ha : 0 < P univ) (hb : P univ < 1)
    (hA : arrayLaw hq N P = configMeas A)
    (hAs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (hAc : HasCompactSupport A)
    (hA0 : ∀ Z, 0 ≤ A Z)
    (h1 : (arrayLaw hq N P).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas μ) :
    ∃ (Q : Config d N → ℝ) (w : Phase d → ℝ),
      KineticRiesz.Pro.ThMain.niceQ Q ∧ IsProbDensity w ∧
      (∀ n1 : 1 ≤ N, margLE 1 n1 (configMeas Q) = prodLaw μ 1) ∧
      configMeas Q = arrayLaw hq N P + (1-P univ) • prodLaw w N ∧
      (1-P univ) • densMeas w ≤ densMeas μ := by
  set a := (P univ).toReal
  have hm : P univ ≠ ⊤ := ne_top_of_lt hb
  have h0 : 0 < a := ENNReal.toReal_pos ha.ne' hm
  have h1a : a < 1 := (ENNReal.toReal_lt_toReal hm ENNReal.one_ne_top).mpr hb
  have he : ENNReal.ofReal a = P univ := ENNReal.ofReal_toReal hm
  let B : Config d N → ℝ := a⁻¹ • A
  have hB0 : ∀ z, 0 ≤ B z := fun z => mul_nonneg (inv_nonneg.mpr h0.le) (hA0 z)
  have hBs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B := contDiff_const.smul hAs
  have hBc : HasCompactSupport B := by
    change HasCompactSupport ((fun _ : Config d N => a⁻¹) • A)
    exact HasCompactSupport.smul_left hAc
  have hB : configMeas B = (P univ)⁻¹ • arrayLaw hq N P := by
    rw [hA, ← he, configMeas, configMeas, ← withDensity_smul _ hAs.continuous.measurable.ennreal_ofReal]
    congr 1
    funext Z
    simp only [B,Pi.smul_apply,smul_eq_mul]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr h0.le),ENNReal.ofReal_inv_of_pos h0]
  have hbp : IsProbabilityMeasure (configMeas B) := by
    rw [hB, ← arrayLaw_mass' (hq := hq) e P]
    exact normalize_mass (by rw [arrayLaw_mass' e]; exact ha) (by rw [arrayLaw_mass' e]; exact hb.le)
  have hby : IsSymmetric (configMeas B) := by
    intro σ
    rw [hB,Measure.map_smul _ (measurable_comp_perm σ).aemeasurable,array_symm e,
      isSymmetric_symmLaw _ σ]
  have hb1 : ENNReal.ofReal a • (configMeas B).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas μ := by
    rw [hB,Measure.map_smul _ (measurable_pi_apply _).aemeasurable,he,smul_smul,
      ENNReal.mul_inv_cancel ha.ne' hm,one_smul]
    exact h1
  obtain ⟨Q,w,hQ,hw,hwd,hmarg,hQeq⟩ :=
    KineticRiesz.Pro.ThMain.correct hs hμs hμc h0 h1a (configMeas B)
  refine ⟨Q,w,hQ,hw,hmarg,?_,?_⟩
  · rw [hQeq ⟨hN,B,hbp,hby,hBs,hBc,hB0,rfl,hb1⟩,blend,hB,he,smul_smul,
      ENNReal.mul_inv_cancel ha.ne' hm,one_smul,
      ENNReal.ofReal_sub 1 h0.le,ENNReal.ofReal_one,he]
  · simpa only [ENNReal.ofReal_sub 1 h0.le,ENNReal.ofReal_one,he] using hwd

end KineticRiesz.Pro.PrMany
