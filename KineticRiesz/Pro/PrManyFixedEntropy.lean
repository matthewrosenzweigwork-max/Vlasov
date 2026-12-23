module
public import KineticRiesz.Pro.PrManyEnergyScales

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.LaneG KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneG.Failure (symmLaw)
open scoped ENNReal NNReal

variable {d q n N k m : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c u t θ : ℝ}

theorem symmLaw_smul (a : ℝ≥0∞) (P : Measure (Config d N)) :
    symmLaw (a • P) = a • symmLaw P := by
  unfold symmLaw
  simp_rw [Measure.map_smul _ (KineticRiesz.Impl.LaneG.Failure.measurable_comp_perm _).aemeasurable]
  rw [← Finset.smul_sum,smul_comm]

theorem margLE_smul (a : ℝ≥0∞) (P : Measure (Config d N)) (hk : k ≤ N) :
    margLE k hk (a • P) = a • margLE k hk P := by
  unfold margLE
  exact Measure.map_smul _ ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _).aemeasurable)

theorem margLE_add (P Q : Measure (Config d N)) (hk : k ≤ N) :
    margLE k hk (P+Q) = margLE k hk P + margLE k hk Q := by
  unfold margLE
  exact Measure.map_add _ _ (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

def fixedGoodCost (a κ B : ℝ≥0∞) (n k : ℕ) : ℝ≥0∞ :=
  a⁻¹ * (B / ((n/k:ℕ):ℝ≥0∞) +
    ENNReal.ofReal (Real.log (1+(1-κ^k).toReal)) +
    ENNReal.ofReal (Real.binEntropy (1-a.toReal)))

def fixedRepeatCost (a W : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (a⁻¹ * W).toReal)

/-- Actual fixed marginal of the original retained law. The argument first
bounds selected labels inside each permutation and only then averages the labels.
The repeat cost is paid with the fraction of permutations that actually repeat. -/
theorem kept_array_entropy (v : ProcedureRow hq μ θ N side)
    (hb : BumpWith q hq c h μ) (hκ : 0 < massKept μ (trimScale n))
    {R : Measure (Config d n)} [IsProbabilityMeasure R] (hR : IsSymmetric R)
    {D : Measure (DataSp d q n side)} (hD : D ≤ rawExperiment v.e (thinReps μ (trimScale n) R) v.f)
    (ha : 0 < D univ) (ha1 : D univ < 1) (hk0 : 0 < k) (hk : k ≤ N)
    {B : ℝ≥0∞} (hkl : klDiv R (prodLaw μ n) ≤ B) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ i l, side i l ≤ m) {Mc : ℕ}
    (hfib : ∀ i, Fintype.card (GridIdx (side i)) ≤ Mc) :
    let W := projectCost d n N k m (jitScale n θ)*((ENNReal.ofReal (trimScale n / 2))^k)⁻¹
    ∃ p : ℝ≥0∞, p * ↑(N-1) ≤ (k:ℝ≥0∞)*k*Mc ∧
      klDiv (margLE k hk ((D univ)⁻¹ • arrayLaw hq N D)) (prodLaw μ k) ≤
      fixedGoodCost (D univ) (ENNReal.ofReal (massKept μ (trimScale n))) B n k +
        p * fixedRepeatCost (D univ) W := by
  let u := trimScale n
  let t := jitScale n θ
  let A := D.map (labelled hq v.e)
  let a := D univ
  let J := projectCost d n N k m t * ((ENNReal.ofReal (u/2))^k)⁻¹
  let P := a⁻¹ • A
  have hn0 : 0 < n := (v.e ⟨0,v.positiveN⟩).1.pos
  have hu : 0 < u := by
    unfold u trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn0)) 2
  have ht : 0 < t := by unfold t jitScale; positivity
  have hμ := restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hμk : IsProbabilityMeasure (prodLaw μ k) := by unfold prodLaw; infer_instance
  have hA : A univ = a := by
    show (D.map (labelled hq v.e)) univ = D univ
    rw [Measure.map_apply (f := labelled hq v.e) (labelled_measurable hq v.e) MeasurableSet.univ,
      preimage_univ]
  have hP : IsProbabilityMeasure P := by
    unfold P
    rw [←hA]
    exact normalize_mass (hA.symm ▸ ha) (hA.symm ▸ ha1.le)
  have hmap (b : Fin k ↪ Fin N) :
      P.map (fun Z i => Z (b i)) = a⁻¹ • D.map (fun ξ i => arrayMap hq ξ (v.e (b i))) := by
    have hM : Measurable (fun Z : Config d N => fun i => Z (b i)) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    dsimp only [P,A]
    rw [Measure.map_smul _ hM.aemeasurable,
      Measure.map_map (f := labelled hq v.e) hM (labelled_measurable hq v.e)]
    rfl
  have hc (b : Fin k ↪ Fin N) (hinj : Function.Injective fun i => (v.e (b i)).1) :
      klDiv (P.map (fun Z i => Z (b i))) (prodLaw μ k) ≤
        fixedGoodCost a (ENNReal.ofReal (massKept μ u)) B n k := by
    rw [hmap, fixedGoodCost]
    have hh := retained_good_marginal v.e b hinj v.noise v.positiveSide hb hu hκ ht v.margin D hD ha ha1
    dsimp only at hh
    have hKL := selected_kl_from_blocks v.e b hinj hR hμ hk0 hkl
    exact (ENNReal.mul_le_iff_le_inv ha.ne' (ne_top_of_lt ha1)).1
      (hh.trans (add_le_add (add_le_add hKL le_rfl) le_rfl))
  have hd (b : Fin k ↪ Fin N) :
      klDiv (P.map (fun Z i => Z (b i))) (prodLaw μ k) ≤ fixedRepeatCost a J := by
    rw [hmap, fixedRepeatCost]
    exact repeated_kl v.e hD v.positiveSide hb hu v.noise ht v.margin hm0 hm b ha ha1.le
  have he : symmLaw P = a⁻¹ • arrayLaw hq N D := by
    dsimp only [P]
    rw [symmLaw_smul,array_symm v.e]
  rw [←he]
  exact symm_label_kl (fun i => (v.e i).1) hk Mc (gridFiber_bound v.e hfib) P
    (prodLaw μ k) hc hd

/-- Restoring the missing sub-probability changes fixed-label entropy only by
the already checked binomial term. In particular one does not need a small
total N-particle entropy. -/
theorem output_kl_of_array (v : ProcedureRow hq μ θ N side)
    {R : Measure (Config d n)} (O : ProcedureOutput hq μ θ N side R)
    (hb : BumpWith q hq c h μ) (ha : 0 < O.P univ) (ha1 : O.P univ < 1) (hk : k ≤ N) :
    klDiv (margLE k hk (configMeas O.Q)) (prodLaw μ k) ≤
      klDiv (margLE k hk ((O.P univ)⁻¹ • arrayLaw hq N O.P)) (prodLaw μ k) +
        ENNReal.ofReal ((k:ℝ)*Real.binEntropy (O.P univ).toReal) := by
  let a := (O.P univ).toReal
  let A := margLE k hk ((O.P univ)⁻¹ • arrayLaw hq N O.P)
  have hμ : IsProbDensity μ := ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hw := restore_densMeas_isProb O.wprob
  have hb' : O.P univ ≠ ⊤ := ne_top_of_lt ha1
  have hab : ENNReal.ofReal a = O.P univ := ENNReal.ofReal_toReal hb'
  have ha0 : 0 < a := ENNReal.toReal_pos ha.ne' hb'
  have ha' : a < 1 := (ENNReal.toReal_lt_toReal hb' ENNReal.one_ne_top).2 ha1
  have hD : ENNReal.ofReal (1-a) • densMeas O.W ≤ densMeas μ := by
    rw [ENNReal.ofReal_sub 1 ha0.le,ENNReal.ofReal_one,hab]
    exact O.restoreDom
  have hA : IsProbabilityMeasure A := by
    have hS : IsProbabilityMeasure ((O.P univ)⁻¹ • arrayLaw hq N O.P) := by
      rw [←arrayLaw_mass' v.e O.P]
      exact normalize_mass (by rw [arrayLaw_mass' v.e]; exact ha)
        (by rw [arrayLaw_mass' v.e]; exact ha1.le)
    unfold A margLE
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _).aemeasurable)).2 hS
  have he : margLE k hk (configMeas O.Q) = KineticRiesz.Pro.ThMain.blend a A (prodLaw O.W k) := by
    rw [O.restore,margLE_add,margLE_smul, show margLE k hk (prodLaw O.W N) = prodLaw O.W k from
        restore_margLE_pi (densMeas O.W) hk,
      KineticRiesz.Pro.ThMain.blend]
    dsimp only [A]
    rw [margLE_smul,smul_smul,hab,ENNReal.mul_inv_cancel ha.ne' hb',one_smul,
      ENNReal.ofReal_sub 1 ha0.le,ENNReal.ofReal_one,hab]
  rw [he]
  exact KineticRiesz.Pro.ThMain.restored_entropy hμ O.wprob ha0 ha' hD

end KineticRiesz.Pro.PrMany
