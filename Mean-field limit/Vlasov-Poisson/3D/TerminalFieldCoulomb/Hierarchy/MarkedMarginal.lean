import Mathlib
import TerminalFieldCoulomb.Existence.Basic

/-!
# Marked marginals `H_k` (eq:marked, the corresponding source passage; `hier_smooth_regularity`)

Source (the corresponding source passage): `H_k(s, Z_k) = ∫ G_N(s, Z_N) ∏_{j=k+1}^N w(s, z_j) dZ_{k+1:N}`.

General layer, at a fixed time: for `N = k + m`, the measure-preserving relabelling
`markSplit k m : PS (k + m) ≃ᵐ (Fin k → Space × Space) × (Fin m → Space × Space)`
(`z ↦ ((x_j, v_j))_{j ≤ k}, ((x_j, v_j))_{j > k}`) and

  `markedMarginal k m G w Z_k = ∫ G(markSplit⁻¹(Z_k, Z')) ∏_j w(z'_j) dZ'`.

Results: nonnegativity; polynomial-weight integrability inherited from that of `G` when `w` is
bounded (`integrable_polyWeight_markedMarginal`); and the weighted-marginal identity
`∫ φ H_k = ∫ G(z) φ(z_{≤k}) ∏_{j>k} w(z_j) dz` for bounded measurable `φ`
(`integral_mul_markedMarginal`).  The omitted labels are the last `m`; symmetry among labels is
not used here.
-/

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Existence

namespace TerminalFieldCoulomb.Hierarchy

/-- One-particle phase space `z = (x, v)`. -/
abbrev Phase1 := Space × Space

/-- Labelled phase points: `PS N ≃ᵐ (Fin N → Space × Space)`, `z ↦ (j ↦ (x_j, v_j))`. -/
noncomputable def labelEquiv (N : ℕ) : PS N ≃ᵐ (Fin N → Phase1) :=
  (MeasurableEquiv.arrowProdEquivProdArrow Space Space (Fin N)).symm

theorem measurePreserving_labelEquiv (N : ℕ) :
    MeasurePreserving (labelEquiv N) volume volume :=
  (measurePreserving_arrowProdEquivProdArrow Space Space (Fin N) (fun _ => volume)
    (fun _ => volume)).symm _

/-- Split of `k + m` labels into the first `k` and the last `m`. -/
noncomputable def splitEquiv (k m : ℕ) : (Fin (k + m) → Phase1) ≃ᵐ (Fin k → Phase1) × (Fin m → Phase1) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Phase1) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => Phase1)

theorem sigmaFinite_volume_pi (n : ℕ) : SigmaFinite (volume : Measure (Fin n → Phase1)) :=
  Measure.pi.sigmaFinite fun _ => (volume : Measure Phase1)

theorem measurePreserving_splitEquiv (k m : ℕ) :
    MeasurePreserving (splitEquiv k m) volume
      ((volume : Measure (Fin k → Phase1)).prod (volume : Measure (Fin m → Phase1))) :=
  ((measurePreserving_piCongrLeft (fun _ => (volume : Measure Phase1)) finSumFinEquiv).symm _).trans
    (measurePreserving_sumPiEquivProdPi fun _ => (volume : Measure Phase1))

theorem splitEquiv_apply_fst (k m : ℕ) (Z : Fin (k + m) → Phase1) (j : Fin k) :
    (splitEquiv k m Z).1 j = Z (Fin.castAdd m j) := by
  simp [splitEquiv, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft, Equiv.sumPiEquivProdPi]

theorem splitEquiv_apply_snd (k m : ℕ) (Z : Fin (k + m) → Phase1) (j : Fin m) :
    (splitEquiv k m Z).2 j = Z (Fin.natAdd k j) := by
  simp [splitEquiv, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft, Equiv.sumPiEquivProdPi]

theorem labelEquiv_apply (N : ℕ) (z : PS N) (j : Fin N) : labelEquiv N z j = (z.1 j, z.2 j) := rfl

theorem norm_labelEquiv_apply_le (N : ℕ) (z : PS N) (j : Fin N) : ‖labelEquiv N z j‖ ≤ ‖z‖ := by
  rw [labelEquiv_apply, Prod.norm_def, Prod.norm_def]
  exact max_le_max (norm_le_pi_norm z.1 j) (norm_le_pi_norm z.2 j)

/-- `z ↦ ((z_1, …, z_k), (z_{k+1}, …, z_{k+m}))`. -/
noncomputable def markSplit (k m : ℕ) : PS (k + m) ≃ᵐ (Fin k → Phase1) × (Fin m → Phase1) :=
  (labelEquiv (k + m)).trans (splitEquiv k m)

theorem measurePreserving_markSplit (k m : ℕ) :
    MeasurePreserving (markSplit k m) volume
      ((volume : Measure (Fin k → Phase1)).prod (volume : Measure (Fin m → Phase1))) :=
  (measurePreserving_labelEquiv (k + m)).trans (measurePreserving_splitEquiv k m)

theorem norm_markSplit_fst_le (k m : ℕ) (z : PS (k + m)) : ‖(markSplit k m z).1‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simp only [markSplit, MeasurableEquiv.trans_apply, splitEquiv_apply_fst]
  exact norm_labelEquiv_apply_le _ z _

/-- **Marked marginal** `H_k` (eq:marked, the corresponding source passage): for `N = k + m`,
`H_k(Z_k) = ∫ G(Z_k, Z') ∏_{j ≤ m} w(z'_j) dZ'`, the omitted labels being the last `m`. -/
noncomputable def markedMarginal (k m : ℕ) (G : PS (k + m) → ℝ) (w : Phase1 → ℝ)
    (Zk : Fin k → Phase1) : ℝ :=
  ∫ Z', G ((markSplit k m).symm (Zk, Z')) * ∏ j, w (Z' j)

theorem markedMarginal_nonneg (k m : ℕ) {G : PS (k + m) → ℝ} (hG : ∀ z, 0 ≤ G z)
    {w : Phase1 → ℝ} (hw : ∀ z, 0 ≤ w z) (Zk : Fin k → Phase1) :
    0 ≤ markedMarginal k m G w Zk :=
  integral_nonneg fun _ => mul_nonneg (hG _) (Finset.prod_nonneg fun _ _ => hw _)

theorem measurable_prod_mark {m : ℕ} {w : Phase1 → ℝ} (hw : Measurable w) :
    Measurable fun Z' : Fin m → Phase1 => ∏ j, w (Z' j) :=
  Finset.measurable_prod _ fun j _ => hw.comp (measurable_pi_apply j)

theorem abs_prod_mark_le {m : ℕ} {w : Phase1 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    (Z' : Fin m → Phase1) : |∏ j, w (Z' j)| ≤ B ^ m := by
  rw [Finset.abs_prod]
  calc ∏ j, |w (Z' j)| ≤ ∏ _j : Fin m, B :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hwB _
    _ = B ^ m := by simp

/-- **Polynomial-weight integrability of the marked marginals** (the corresponding source passage): if `G ≥ 0` is integrable
against `(1 + ‖z‖)^p` and `|w| ≤ B`, then `(1 + ‖Z_k‖)^p H_k(Z_k)` is integrable. -/
theorem integrable_polyWeight_markedMarginal (k m : ℕ) {G : PS (k + m) → ℝ} (hGm : Measurable G)
    {w : Phase1 → ℝ} (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (p : ℕ)
    (hGp : Integrable fun z => (1 + ‖z‖) ^ p * G z) (hG0 : ∀ z, 0 ≤ G z) :
    Integrable fun Zk => (1 + ‖Zk‖) ^ p * markedMarginal k m G w Zk := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  set F : (Fin k → Phase1) × (Fin m → Phase1) → ℝ := fun q =>
    (1 + ‖q.1‖) ^ p * (G (e.symm q) * ∏ j, w (q.2 j)) with hF
  have hFm : Measurable F :=
    ((measurable_const.add measurable_fst.norm).pow_const p).mul
      ((hGm.comp e.symm.measurable).mul ((measurable_prod_mark hw).comp measurable_snd))
  have hFi : Integrable F ((volume : Measure (Fin k → Phase1)).prod volume) := by
    have hB : Integrable (fun z => B ^ m * ((1 + ‖z‖) ^ p * G z)) := hGp.const_mul _
    have hB' : Integrable (fun q => B ^ m * ((1 + ‖e.symm q‖) ^ p * G (e.symm q)))
        ((volume : Measure (Fin k → Phase1)).prod volume) :=
      (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hB
    refine hB'.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have h1 : ‖q.1‖ ≤ ‖e.symm q‖ := by
      have := norm_markSplit_fst_le k m (e.symm q)
      rwa [show markSplit k m (e.symm q) = q from e.apply_symm_apply q] at this
    rw [hF, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + ‖q.1‖) ^ p),
      abs_of_nonneg (hG0 _)]
    have hP := abs_prod_mark_le hwB q.2
    have hpow : (1 + ‖q.1‖) ^ p ≤ (1 + ‖e.symm q‖) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
    calc (1 + ‖q.1‖) ^ p * (G (e.symm q) * |∏ j, w (q.2 j)|)
        ≤ (1 + ‖e.symm q‖) ^ p * (G (e.symm q) * B ^ m) := by
          have := hG0 (e.symm q)
          gcongr
      _ = B ^ m * ((1 + ‖e.symm q‖) ^ p * G (e.symm q)) := by ring
  refine hFi.integral_prod_left.congr (Eventually.of_forall fun Zk => ?_)
  simp only [hF, markedMarginal]
  rw [integral_const_mul]

/-- **Marked marginals are weighted marginals** (eq:marked): for bounded measurable `φ`,
`∫ φ(Z_k) H_k(Z_k) dZ_k = ∫ G(z) φ(z_1, …, z_k) ∏_{j > k} w(z_j) dz`. -/
theorem integral_mul_markedMarginal (k m : ℕ) {G : PS (k + m) → ℝ} (hGm : Measurable G)
    (hGi : Integrable G) {w : Phase1 → ℝ} (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Measurable φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ∫ Zk, φ Zk * markedMarginal k m G w Zk =
      ∫ z, G z * (φ (markSplit k m z).1 * ∏ j, w ((markSplit k m z).2 j)) := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  set F : (Fin k → Phase1) × (Fin m → Phase1) → ℝ := fun q =>
    φ q.1 * (G (e.symm q) * ∏ j, w (q.2 j)) with hF
  have hFm : Measurable F :=
    (hφ.comp measurable_fst).mul
      ((hGm.comp e.symm.measurable).mul ((measurable_prod_mark hw).comp measurable_snd))
  have hFi : Integrable F ((volume : Measure (Fin k → Phase1)).prod volume) := by
    have hB' : Integrable (fun q => c * B ^ m * ‖G (e.symm q)‖)
        ((volume : Measure (Fin k → Phase1)).prod volume) :=
      ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hGi.norm).const_mul _
    refine hB'.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [hF, Real.norm_eq_abs, abs_mul, abs_mul]
    have hP := abs_prod_mark_le hwB q.2
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hφc q.1)
    have hG := (abs_nonneg (G (e.symm q)))
    calc |φ q.1| * (|G (e.symm q)| * |∏ j, w (q.2 j)|) ≤ c * (|G (e.symm q)| * B ^ m) := by
          gcongr
          · exact hφc _
      _ = c * B ^ m * ‖G (e.symm q)‖ := by rw [Real.norm_eq_abs]; ring
  have h1 : ∫ Zk, φ Zk * markedMarginal k m G w Zk =
      ∫ q, F q ∂((volume : Measure (Fin k → Phase1)).prod volume) := by
    rw [integral_prod F hFi]
    refine integral_congr_ae (Eventually.of_forall fun Zk => ?_)
    simp only [hF, markedMarginal]
    rw [integral_const_mul]
  rw [h1, ← (he.symm _).integral_comp e.symm.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hF, e, MeasurableEquiv.apply_symm_apply]
  ring

end TerminalFieldCoulomb.Hierarchy
