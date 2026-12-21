module

public import KineticRiesz.Ext.ICProof.Statement
public import KineticRiesz.Impl.LaneI.X7gIC5a
public import KineticRiesz.Impl.LaneI.X7gPsdDet
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.IC.Applications

open MeasureTheory Metric Set KineticRiesz KineticRiesz.Impl.LaneI
open X7gIC2 X7gIC3 X7gIC5 X7gIC5a X7gPsdDet
open scoped ENNReal

variable {d : ℕ}

def timeCoeff (a : ℝ) : Fin (d+1) → ℝ :=
  Fin.cases a fun _ => 1

def timeChange (a : ℝ) (ha : 0 < a) : (ℝ × Pos d) ≃L[ℝ] (ℝ × Pos d) :=
  { toFun := fun p => (a * p.1, p.2)
    invFun := fun p => (a⁻¹ * p.1, p.2)
    left_inv := fun p => by simp [ha.ne']
    right_inv := fun p => by simp [ha.ne']
    map_add' := fun p q => by simp [mul_add]
    map_smul' := fun c p => by simp [mul_left_comm]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem timeChange_apply {a : ℝ} (ha : 0 < a) (p : ℝ × Pos d) :
    timeChange a ha p = (a * p.1, p.2) := rfl

theorem timeChange_dir {a : ℝ} (ha : 0 < a) (i : Fin (d+1)) :
    timeChange a ha (dirST i) = timeCoeff a i • dirST i := by
  induction i using Fin.cases <;> simp [timeChange_apply, dirST, timeCoeff]

/-- Time dilation of a slab stress. With time first the three blocks have
coefficients `a`, `1` and `a⁻¹`. -/
def dilateStress (a : ℝ) (ha : 0 < a)
    (A : ℝ × Pos d → Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (p : ℝ × Pos d) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  a⁻¹ • (Matrix.diagonal (timeCoeff a) * A ((timeChange a ha).symm p) *
    Matrix.diagonal (timeCoeff a))

def dilateTest (a : ℝ) (ha : 0 < a) (Ψ : ℝ × Pos d → Fin (d+1) → ℝ)
    (p : ℝ × Pos d) (i : Fin (d+1)) : ℝ :=
  timeCoeff a i * Ψ (timeChange a ha p) i

theorem dilateStress_apply {a : ℝ} (ha : 0 < a)
    (A : ℝ × Pos d → Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (p : ℝ × Pos d) (i j : Fin (d+1)) :
    dilateStress a ha A p i j =
      a⁻¹ * (timeCoeff a i * A ((timeChange a ha).symm p) i j * timeCoeff a j) := by
  simp [dilateStress, Matrix.mul_diagonal, Matrix.diagonal_mul]


theorem map_timeChange {a : ℝ} (ha : 0 < a) :
    Measure.map (timeChange (d := d) a ha) volume = ENNReal.ofReal (a⁻¹) • volume := by
  change Measure.map (Prod.map (fun x => a * x) (id : Pos d → Pos d)) (volume.prod volume) =
    ENNReal.ofReal (a⁻¹) • (volume.prod volume)
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.map_id,
    Measure.prod_smul_left]

theorem dilateStress_regular {a : ℝ} (ha : 0 < a)
    {A : ℝ × Pos d → Matrix (Fin (d+1)) (Fin (d+1)) ℝ}
    (hI : ∀ i j, Integrable (fun p => A p i j)) (hc : HasCompactSupport A)
    (hpsd : ∀ p, (A p).PosSemidef) :
    (∀ i j, Integrable (fun p => dilateStress a ha A p i j)) ∧
      HasCompactSupport (dilateStress a ha A) ∧ ∀ p, (dilateStress a ha A p).PosSemidef := by
  refine ⟨fun i j => ?_, ?_, fun p => ?_⟩
  · have hm : MeasurableEmbedding (timeChange (d := d) a ha) :=
      (timeChange (d := d) a ha).toHomeomorph.measurableEmbedding
    rw [← integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ha))
          ENNReal.ofReal_ne_top, ← map_timeChange ha, hm.integrable_map_iff]
    simp only [Function.comp_def, dilateStress_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact (((hI i j).const_mul _).mul_const _).const_mul _
  · exact (hc.comp_homeomorph (timeChange a ha).symm.toHomeomorph).comp_left
      (g := fun B => a⁻¹ • (Matrix.diagonal (timeCoeff a) * B * Matrix.diagonal (timeCoeff a)))
      (by simp)
  · unfold dilateStress
    apply Matrix.PosSemidef.smul _ (inv_nonneg.mpr ha.le)
    simpa using (hpsd ((timeChange a ha).symm p)).conjTranspose_mul_mul_same
      (Matrix.diagonal (timeCoeff a))

theorem dilateTest_regular {a : ℝ} (ha : 0 < a) {Ψ : ℝ × Pos d → Fin (d+1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) :
    (∀ i, ContDiff ℝ 1 (fun p => dilateTest a ha Ψ p i)) ∧
      (∀ i, HasCompactSupport (fun p => dilateTest a ha Ψ p i)) := by
  exact ⟨fun i => contDiff_const.mul ((hΨ i).comp (timeChange a ha).contDiff),
    fun i => ((hΨc i).comp_homeomorph (timeChange a ha).toHomeomorph).mul_left⟩

theorem dilateTest_deriv {a : ℝ} (ha : 0 < a) {Ψ : ℝ × Pos d → Fin (d+1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) (p : ℝ × Pos d) (i j : Fin (d+1)) :
    fderiv ℝ (fun q => dilateTest a ha Ψ q i) p (dirST j) =
      timeCoeff a i * (timeCoeff a j *
      fderiv ℝ (fun q => Ψ q i) (timeChange a ha p) (dirST j)) := by
  let T := timeChange (d := d) a ha
  let F := fun q => Ψ q i
  have hd : Differentiable ℝ F := (hΨ i).differentiable one_ne_zero
  have hT : Differentiable ℝ T := T.differentiable
  change fderiv ℝ (fun q => timeCoeff a i * (F ∘ T) q) p (dirST j) = _
  rw [fderiv_const_mul (hd.comp hT p), fderiv_comp p (hd _) (hT _)]
  rw [show fderiv ℝ T p = T.toContinuousLinearMap from T.hasFDerivAt.fderiv]
  simp [T, F, timeChange_dir]

theorem dilate_rowDivPair {a : ℝ} (ha : 0 < a)
    (A : ℝ × Pos d → Matrix (Fin (d+1)) (Fin (d+1)) ℝ) {Ψ : ℝ × Pos d → Fin (d+1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) :
    rowDivPair (dilateStress a ha A) Ψ = rowDivPair A (dilateTest a ha Ψ) := by
  let T := timeChange (d := d) a ha
  let G := fun p => ∑ i, ∑ j, dilateStress a ha A p i j *
    fderiv ℝ (fun q => Ψ q i) p (dirST j)
  have hm : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  have hx := hm.integral_map (μ := volume) G
  rw [show Measure.map T volume = _ from map_timeChange ha,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), smul_eq_mul] at hx
  change (∫ p, G p) = _
  apply mul_left_cancel₀ (inv_ne_zero ha.ne')
  rw [hx, rowDivPair, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [G, T, dilateStress_apply, ContinuousLinearEquiv.symm_apply_apply, Finset.mul_sum,
    dilateTest_deriv ha hΨ]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

#print axioms dilate_rowDivPair


/-- Rescaled determinant density, including the time Jacobian. -/
theorem dilate_det {a : ℝ} (ha : 0 < a) (hd : 1 ≤ d)
    {A : ℝ × Pos d → Matrix (Fin (d+1)) (Fin (d+1)) ℝ}
    (hpsd : ∀ p, (A p).PosSemidef) (p : ℝ × Pos d) :
    a * (dilateStress a ha A (timeChange a ha p)).det ^ (1 / (d : ℝ)) =
      a ^ (1 / (d : ℝ)) * (A p).det ^ (1 / (d : ℝ)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hD : (Matrix.diagonal (timeCoeff (d := d) a)).det = a := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [timeCoeff]
  rw [dilateStress, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, hD,
    Fintype.card_fin, ContinuousLinearEquiv.symm_apply_apply,
    show a⁻¹ ^ (d + 1) * (a * (A p).det * a) = (a⁻¹ ^ d * a) * (A p).det by
      rw [pow_succ]
      field_simp, Real.mul_rpow (by positivity) (hpsd p).det_nonneg, ← mul_assoc]
  congr 1
  rw [Real.mul_rpow (by positivity) ha.le, ← Real.rpow_natCast_mul (by positivity), mul_one_div,
    div_self hd', Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

theorem dilate_integral {a : ℝ} (ha : 0 < a) (hd : 1 ≤ d)
    {A : ℝ × Pos d → Matrix (Fin (d+1)) (Fin (d+1)) ℝ}
    (hpsd : ∀ p, (A p).PosSemidef) :
    ∫⁻ p, ENNReal.ofReal ((dilateStress a ha A p).det ^ (1 / (d : ℝ))) =
      ENNReal.ofReal (a ^ (1 / (d : ℝ))) *
        ∫⁻ p, ENNReal.ofReal ((A p).det ^ (1 / (d : ℝ))) := by
  let F := fun p => ENNReal.ofReal ((dilateStress a ha A p).det ^ (1 / (d : ℝ)))
  have hm : MeasurableEmbedding (timeChange (d := d) a ha) :=
    (timeChange (d := d) a ha).toHomeomorph.measurableEmbedding
  have hx := hm.lintegral_map (μ := volume) F
  rw [map_timeChange ha, lintegral_smul_measure, smul_eq_mul] at hx
  change (∫⁻ p, F p) = _
  have he : ENNReal.ofReal a * ENNReal.ofReal (a⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  rw [← one_mul (∫⁻ p, F p), ← he, mul_assoc, hx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun p => ?_)
  unfold F
  rw [← ENNReal.ofReal_mul ha.le, dilate_det ha hd hpsd p, ENNReal.ofReal_mul
    (Real.rpow_nonneg ha.le _)]

#print axioms dilate_integral
end KineticRiesz.Pro.IC.Applications
