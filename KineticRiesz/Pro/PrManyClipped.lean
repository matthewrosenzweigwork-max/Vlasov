module
public import KineticRiesz.Pro.PrManyEnergyVariance
public import KineticRiesz.Frozen.LaneF.GridWeight
public import KineticRiesz.Frozen.LaneF.ArrayMap
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Impl.LaneF.RestorePotential
public import KineticRiesz.Impl.LaneA.ThClassAliasOp
public import KineticRiesz.Impl.LaneA.LemEstPair
public import KineticRiesz.Impl.LaneA.LemEstRot

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology ProbabilityTheory
open KineticRiesz.LaneF KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

def clip (M x : ℝ) : ℝ := max (-M) (min M x)

theorem clip_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

def nodeMass (i : Fin n) : ℝ := (Fintype.card (GridIdx (side i)) : ℝ)

def vertexOf (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (i : Fin n) (a : GridIdx (side i)) (z : Phase d) : Phase d :=
  phaseRotation q hq (gridAngle a) (z+U (e.symm ⟨i,a⟩))

def kineticMean (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N) (M : ℝ)
    (i : Fin n) (z : Phase d) : ℝ :=
  (nodeMass (side := side) i)⁻¹ *
    ∑ a : GridIdx (side i), clip M ((1/2:ℝ)*‖(vertexOf (hq := hq) e U i a z).2‖^2)

def distinctPairMean (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (s M : ℝ) (i j : Fin n) (z w : Phase d) : ℝ :=
  if i = j then 0 else
  (nodeMass (side := side) i * nodeMass (side := side) j)⁻¹ *
    ∑ a : GridIdx (side i), ∑ b : GridIdx (side j),
      clip M (rieszPotential s ((vertexOf (hq := hq) e U i a z).1 -
        (vertexOf (hq := hq) e U j b w).1))

def clippedKernel (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N) (s M : ℝ)
    (p : Fin n × Fin n) (x : Phase d × Phase d) : ℝ :=
  kineticMean (hq := hq) e U M p.1 x.1 +
    (1/2:ℝ)*distinctPairMean (hq := hq) e U s M p.1 p.2 x.1 x.2

def baselineClipped (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N) (s M : ℝ)
    (Z : Config d n) : ℝ :=
  ∑ p : Fin n × Fin n,
    gridWeight N side p.1*gridWeight N side p.2 * clippedKernel (hq := hq) e U s M p (Z p.1,Z p.2)

theorem vertexOf_continuous (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (i : Fin n) (a : GridIdx (side i)) : Continuous (vertexOf (hq := hq) e U i a) := by
  let ph := KineticRiesz.Impl.LaneA.LemEst.phRot q hq (gridAngle a)
  have hfun : vertexOf (hq := hq) e U i a =
      fun z => ph (z + U (e.symm ⟨i, a⟩)) := by
    funext z
    exact (KineticRiesz.Impl.LaneA.LemEst.phRot_apply q hq (gridAngle a)
      (z + U (e.symm ⟨i, a⟩))).symm
  rw [hfun]
  have htr : Continuous (fun z : Phase d => z + U (e.symm ⟨i, a⟩)) :=
    continuous_id.add continuous_const
  exact ph.continuous.comp htr

theorem clippedKernel_measurable (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (s M : ℝ) (p : Fin n × Fin n) :
    Measurable (clippedKernel (hq := hq) e U s M p) := by
  have hm : Measurable (clip M) := measurable_const.max (measurable_const.min measurable_id)
  unfold clippedKernel kineticMean distinctPairMean
  refine ((Finset.measurable_fun_sum _ fun a _ => hm.comp ?_).const_mul _).add ?_
  · exact (measurable_const.mul ((((vertexOf_continuous (hq := hq) e U _ _).measurable.comp
      measurable_fst).snd.norm).pow_const 2))
  apply Measurable.const_mul
  split
  · exact measurable_const
  · refine (Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => hm.comp ?_).const_mul _
    apply (KineticRiesz.Impl.LaneF.restore_measurable_rieszPotential (d := d) s).comp
    exact (((vertexOf_continuous (hq := hq) e U _ a).measurable.comp measurable_fst).fst).sub
      (((vertexOf_continuous (hq := hq) e U _ b).measurable.comp measurable_snd).fst)

theorem nodeMass_pos (hS : ∀ i l, 0 < side i l) (i : Fin n) :
    0 < nodeMass (side := side) i := by
  unfold nodeMass
  rw [KineticRiesz.Impl.LaneA.ThClassAliasOp.card_gridIdx]
  exact_mod_cast (Finset.prod_pos fun l _ => hS i l)

theorem kineticMean_bound (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    {M : ℝ} (hM : 0 ≤ M) (hS : ∀ i l, 0 < side i l) (i : Fin n) (z : Phase d) :
    |kineticMean (hq := hq) e U M i z| ≤ M := by
  have hp := nodeMass_pos hS i
  rw [kineticMean,abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ => M) (fun a _ => clip_bound hM _))) (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← nodeMass,←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem distinctPairMean_bound (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (s : ℝ) {M : ℝ} (hM : 0 ≤ M) (hS : ∀ i l, 0 < side i l)
    (i j : Fin n) (z w : Phase d) :
    |distinctPairMean (hq := hq) e U s M i j z w| ≤ M := by
  have hprod := mul_pos (nodeMass_pos hS i) (nodeMass_pos hS j)
  unfold distinctPairMean
  split
  · simpa using hM
  · rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hprod.le)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ => nodeMass (side := side) j*M) fun a _ => ?_))
      (inv_nonneg.mpr hprod.le)).trans_eq ?_
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => M)
        (fun b _ => clip_bound hM _)).trans_eq ?_)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nodeMass]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (nodeMass (side := side) i * nodeMass (side := side) j)⁻¹ *
        (nodeMass (side := side) i * (nodeMass (side := side) j * M)) = M
      rw [← mul_assoc (nodeMass (side := side) i), ← mul_assoc,
        inv_mul_cancel₀ hprod.ne', one_mul]

theorem clippedKernel_bound (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (s : ℝ) {M : ℝ} (hM : 0 ≤ M) (hS : ∀ i l, 0 < side i l)
    (p : Fin n × Fin n) (z : Phase d × Phase d) :
    |clippedKernel (hq := hq) e U s M p z| ≤ 2*M := by
  unfold clippedKernel
  have hi := kineticMean_bound (hq := hq) e U hM hS p.1 z.1
  have hj := distinctPairMean_bound (hq := hq) e U s hM hS p.1 p.2 z.1 z.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith

theorem baselineClipped_variance (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (s : ℝ) {M : ℝ} (hM : 0 ≤ M) (hS : ∀ i l, 0 < side i l)
    (hω : ∑ i, gridWeight N side i = 1) (ν : Measure (Phase d)) [IsProbabilityMeasure ν] :
    variance (baselineClipped (hq := hq) e U s M) (Measure.pi fun _ : Fin n => ν) ≤
      64*M^2*∑ i, gridWeight N side i^2 := by
  have he := sum_pair_variance ν (gridWeight N side) (gridWeight_nonneg N side) hω
    (clippedKernel (hq := hq) e U s M) (clippedKernel_measurable e U s M)
    (by positivity : 0 ≤ 2*M) (clippedKernel_bound e U s hM hS)
  exact he.trans_eq (by ring)

/-- Tail for the physical clipped statistic, conditional on an arbitrary fixed
noise array. The cutoff can grow with n; no independence of the noise coordinates. -/
theorem baselineClipped_tail (e : Fin N ≃ (Σ i, GridIdx (side i))) (U : Config d N)
    (s : ℝ) {M : ℝ} (hM : 0 ≤ M) (hS : ∀ i l, 0 < side i l)
    (hω : ∑ i, gridWeight N side i = 1) (ν : Measure (Phase d)) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    let P := Measure.pi fun _ : Fin n => ν
    let X := baselineClipped (hq := hq) e U s M
    P {Z | ε ≤ |X Z - ∫ z, X z ∂P|} ≤
      ENNReal.ofReal ((64*M^2*∑ i, gridWeight N side i^2) / ε^2) := by
  dsimp only
  let P := Measure.pi fun _ : Fin n => ν
  let X := baselineClipped (hq := hq) e U s M
  have hXm : Measurable X :=
    Finset.measurable_fun_sum _ (fun p _ => ((clippedKernel_measurable (hq := hq) e U s M p).comp
      ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))).const_mul _)
  have hXb (Z : Config d n) : |X Z| ≤ 2*M := by
    let w := gridWeight N side
    calc
      _ ≤ ∑ p : Fin n × Fin n, w p.1 * w p.2 * (2*M) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
        rw [abs_mul,abs_of_nonneg (mul_nonneg (gridWeight_nonneg _ _ _) (gridWeight_nonneg _ _ _))]
        exact mul_le_mul_of_nonneg_left (clippedKernel_bound (hq := hq) e U s hM hS p (Z p.1,Z p.2))
          (mul_nonneg (gridWeight_nonneg _ _ _) (gridWeight_nonneg _ _ _))
      _ = _ := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
        change (∑ a : Fin n, ∑ b : Fin n,
          gridWeight N side a * gridWeight N side b) * (2 * M) = 2 * M
        have hinner (a : Fin n) : (∑ b : Fin n,
            gridWeight N side a * gridWeight N side b) = gridWeight N side a := by
          rw [← Finset.mul_sum, hω, mul_one]
        simp_rw [hinner]
        rw [hω, one_mul]
  have hX2 : MemLp X 2 P :=
    MemLp.of_bound hXm.aestronglyMeasurable (2*M) (ae_of_all _ fun Z => by
      simpa only [Real.norm_eq_abs] using hXb Z)
  have h := meas_ge_le_variance_div_sq hX2 hε
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (baselineClipped_variance (hq := hq) e U s hM hS hω ν) (sq_nonneg ε)))

end KineticRiesz.Pro.PrMany
