import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedBounds

/-!
# Fubini over the omitted labels (`cmp_marked_eq`, the corresponding source passage)

For `N = k + m` and `g : PS N → F`, `omInt k m g Z_k = ∫ g(Z_k, Z') dZ'` integrates out the
omitted labels (the last `m`).  `integral_clm_retProj` is the pairing identity
`∫ L(Z_k(y)) (g y) dy = ∫ L(Z_k) (omInt g Z_k) dZ_k` for continuous bounded `L`, used to pass
from the forward equation of `G_N` to the marked equation for `H_k`.

`markedMarginal1`, `markedMarginal2`: `H_{k+1}(Z_k, z)` and `H_{k+2}(Z_k, z, z')` of eq:marked
(the corresponding source passage) for the same `G_N`, the newly retained labels being the first omitted ones
(`z_{k+1} = z`, `z_{k+2} = z'`).  `integral_markedMarginal1`, `integral_markedMarginal2`: the
corresponding weighted-marginal identities.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integration over the omitted labels: `Z_k ↦ ∫ g(Z_k, Z') dZ'`. -/
noncomputable def omInt (k m : ℕ) (g : PS (k + m) → F) (Zk : Fin k → Phase1) : F :=
  ∫ Z', g ((markSplit k m).symm (Zk, Z'))

theorem retProj_markSplit_symm (q : (Fin k → Phase1) × (Fin m → Phase1)) :
    retProj k m ((markSplit k m).symm q) = q.1 := by
  rw [retProj_eq, MeasurableEquiv.apply_symm_apply]

theorem omProj_markSplit_symm (q : (Fin k → Phase1) × (Fin m → Phase1)) (j : Fin m) :
    omProj k m j ((markSplit k m).symm q) = q.2 j := by
  rw [omProj_eq, MeasurableEquiv.apply_symm_apply]

/-- **Pairing over the omitted labels.** -/
theorem integral_clm_retProj {g : PS (k + m) → F} (hg : Integrable g)
    {L : (Fin k → Phase1) → F →L[ℝ] ℝ} (hL : Continuous L) {c : ℝ} (hLc : ∀ Z, ‖L Z‖ ≤ c) :
    ∫ y, L (retProj k m y) (g y) = ∫ Z, L Z (omInt k m g Z) := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hg' : Integrable (fun q => g (e.symm q)) ((volume : Measure (Fin k → Phase1)).prod volume) :=
    (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hg
  have hLm : AEStronglyMeasurable (fun q : (Fin k → Phase1) × (Fin m → Phase1) =>
      L q.1 (g (e.symm q))) ((volume : Measure (Fin k → Phase1)).prod volume) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (hL.comp continuous_fst).aestronglyMeasurable hg'.aestronglyMeasurable
  have hFi : Integrable (fun q : (Fin k → Phase1) × (Fin m → Phase1) => L q.1 (g (e.symm q)))
      ((volume : Measure (Fin k → Phase1)).prod volume) := by
    refine (hg'.norm.const_mul c).mono' hLm (Eventually.of_forall fun q => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hLc _) (norm_nonneg _))
  rw [← (he.symm _).integral_comp e.symm.measurableEmbedding]
  simp only [retProj_markSplit_symm]
  rw [integral_prod _ hFi]
  refine integral_congr_ae ?_
  filter_upwards [hg'.prod_right_ae] with Z hZ
  exact ContinuousLinearMap.integral_comp_comm _ hZ

/-- Scalar form of `integral_clm_retProj`. -/
theorem integral_mul_retProj {g : PS (k + m) → ℝ} (hg : Integrable g)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ∫ y, φ (retProj k m y) * g y = ∫ Z, φ Z * omInt k m g Z := by
  have h := integral_clm_retProj hg (L := fun Z => φ Z • ContinuousLinearMap.id ℝ ℝ)
    (hφ.smul continuous_const) (c := c) fun Z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hφc Z)
  simpa using h

/-- `H_k` is the omitted-label integral of `G ∏ w`. -/
theorem markedMarginal_eq_omInt (G : PS (k + m) → ℝ) (w : Phase1 → ℝ) (Zk : Fin k → Phase1) :
    markedMarginal k m G w Zk = omInt k m (fun y => G y * ∏ j, w (omProj k m j y)) Zk := by
  unfold markedMarginal omInt
  simp only [omProj_markSplit_symm]

theorem piFinSuccAbove_zero_symm_apply (q : Phase1 × (Fin m → Phase1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase1) 0).symm q =
      Fin.cons q.1 q.2 := by
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

omit [CompleteSpace F] in
/-- Fubini for the first of `m + 1` labels. -/
theorem integral_fin_cons {f : (Fin (m + 1) → Phase1) → F} (hf : Integrable f) :
    (∫ Z', f Z' = ∫ z, ∫ Z'', f (Fin.cons z Z'')) ∧
      (Integrable fun q : Phase1 × (Fin m → Phase1) => f (Fin.cons q.1 q.2)) := by
  have := sigmaFinite_volume_pi m
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase1) 0
  have he : MeasurePreserving e volume ((volume : Measure Phase1).prod (volume : Measure (Fin m → Phase1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure Phase1)) 0
  have hfi : Integrable (fun q => f (e.symm q)) ((volume : Measure Phase1).prod volume) :=
    (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hf
  simp only [e, piFinSuccAbove_zero_symm_apply] at hfi
  refine ⟨?_, hfi⟩
  rw [← (he.symm _).integral_comp e.symm.measurableEmbedding]
  simp only [e, piFinSuccAbove_zero_symm_apply]
  exact integral_prod (fun q : Phase1 × (Fin m → Phase1) => f (Fin.cons q.1 q.2)) hfi

/-- `H_{k+1}(Z_k, z)` of eq:marked for `N = k + (m + 1)`: the label `k + 1` retained at `z`. -/
noncomputable def markedMarginal1 (k m : ℕ) (G : PS (k + (m + 1)) → ℝ) (w : Phase1 → ℝ)
    (Zk : Fin k → Phase1) (z : Phase1) : ℝ :=
  ∫ Z'' : Fin m → Phase1, G ((markSplit k (m + 1)).symm (Zk, Fin.cons z Z'')) * ∏ j, w (Z'' j)

/-- `H_{k+2}(Z_k, z, z')` of eq:marked for `N = k + (m + 2)`: labels `k + 1, k + 2` retained at
`z, z'`. -/
noncomputable def markedMarginal2 (k m : ℕ) (G : PS (k + (m + 2)) → ℝ) (w : Phase1 → ℝ)
    (Zk : Fin k → Phase1) (z z' : Phase1) : ℝ :=
  ∫ Z'' : Fin m → Phase1,
    G ((markSplit k (m + 2)).symm (Zk, Fin.cons z (Fin.cons z' Z''))) * ∏ j, w (Z'' j)

/-- **Pairing with `H_{k+1}`.** -/
theorem integral_clm_markedMarginal1 {G : PS (k + (m + 1)) → ℝ} {w : Phase1 → ℝ}
    {Φ : (Fin k → Phase1) → Phase1 → F}
    (hg : Integrable fun y => (G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) •
      Φ (retProj k (m + 1) y) (omProj k (m + 1) 0 y))
    {L : (Fin k → Phase1) → F →L[ℝ] ℝ} (hL : Continuous L) {c : ℝ} (hLc : ∀ Z, ‖L Z‖ ≤ c) :
    ∫ y, L (retProj k (m + 1) y) ((G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) •
      Φ (retProj k (m + 1) y) (omProj k (m + 1) 0 y)) =
      ∫ Zk, L Zk (∫ z, markedMarginal1 k m G w Zk z • Φ Zk z) := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi (m + 1)
  have := sigmaFinite_volume_pi m
  rw [integral_clm_retProj hg hL hLc]
  refine integral_congr_ae ?_
  set e := markSplit k (m + 1)
  have he := measurePreserving_markSplit k (m + 1)
  have hg' := ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hg).prod_right_ae
  filter_upwards [hg'] with Zk hZ
  congr 1
  simp only [Function.comp_def, retProj_markSplit_symm, omProj_markSplit_symm] at hZ
  unfold omInt
  simp only [retProj_markSplit_symm, omProj_markSplit_symm]
  obtain ⟨h1, h2⟩ := integral_fin_cons hZ
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [h2.prod_right_ae] with z hz
  simp only [Fin.cons_zero, Fin.cons_succ] at hz ⊢
  rw [integral_smul_const]
  rfl

/-- **Pairing with `H_{k+2}`.** -/
theorem integral_clm_markedMarginal2 {G : PS (k + (m + 2)) → ℝ} {w : Phase1 → ℝ}
    {Φ : (Fin k → Phase1) → Phase1 → Phase1 → F}
    (hg : Integrable fun y => (G y * ∏ j : Fin m, w (omProj k (m + 2) j.succ.succ y)) •
      Φ (retProj k (m + 2) y) (omProj k (m + 2) 0 y) (omProj k (m + 2) (0 : Fin (m + 1)).succ y))
    {L : (Fin k → Phase1) → F →L[ℝ] ℝ} (hL : Continuous L) {c : ℝ} (hLc : ∀ Z, ‖L Z‖ ≤ c) :
    ∫ y, L (retProj k (m + 2) y) ((G y * ∏ j : Fin m, w (omProj k (m + 2) j.succ.succ y)) •
      Φ (retProj k (m + 2) y) (omProj k (m + 2) 0 y) (omProj k (m + 2) (0 : Fin (m + 1)).succ y)) =
      ∫ Zk, L Zk (∫ z, ∫ z', markedMarginal2 k m G w Zk z z' • Φ Zk z z') := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi (m + 2)
  have := sigmaFinite_volume_pi (m + 1)
  have := sigmaFinite_volume_pi m
  rw [integral_clm_retProj hg hL hLc]
  refine integral_congr_ae ?_
  set e := markSplit k (m + 2)
  have he := measurePreserving_markSplit k (m + 2)
  have hg' := ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hg).prod_right_ae
  filter_upwards [hg'] with Zk hZ
  congr 1
  simp only [Function.comp_def, retProj_markSplit_symm, omProj_markSplit_symm] at hZ
  unfold omInt
  simp only [retProj_markSplit_symm, omProj_markSplit_symm]
  obtain ⟨h1, h2⟩ := integral_fin_cons hZ
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [h2.prod_right_ae] with z hz
  obtain ⟨h3, h4⟩ := integral_fin_cons hz
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [h4.prod_right_ae] with z' hz'
  simp only [Fin.cons_zero, Fin.cons_succ] at hz' ⊢
  rw [integral_smul_const]
  rfl

end TerminalFieldCoulomb.Hierarchy
