import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedEq

/-!
# The clip source `S₃` of eq:markedeq (`cmp_marked_eq`, the corresponding source passage)

Source (the corresponding source passage): "`|S₃| ≤ 2(N−k) b ∫ |∇_u w(z)| H_{k+1} dz` … In `S₃` there is one omitted
label whose test is differentiated by its clipped force.  The bounds on these two clipped terms
follow from positivity even though `cᵢ` depends on every position."

Here `S₃ = omSource G w (clip of the omitted labels)` as in `cmp_marked_eq`, `|∇_u w(z)|` is the
operator norm of the velocity derivative (`velDerivNorm`), and `srcS3Bound` is the majorant
`2(N−k) b ∫ |∇_u w(z)| H_{k+1}(Z_k, z) dz` (zero if `N = k`).  The relabelling symmetry of `G`
is only available in integrated form, so the bound is proved for almost every `Z_k`
(`abs_omSource_clip_le_ae`): the omitted-label marginals of the `m` relabelled terms agree a.e.
because their integrals over every measurable set agree (`omInt_relabel_ae`).  Positivity of
`G` and `w` is used, with `|cᵢ| ≤ 2b`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ}

/-- `|∇_u w(z)|`: the operator norm of the velocity derivative of `w` at `z = (y, u)`. -/
noncomputable def velDerivNorm (w : Phase1 → ℝ) (z : Phase1) : ℝ :=
  ‖(fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ Space Space)‖

theorem measurable_velDerivNorm (w : Phase1 → ℝ) : Measurable (velDerivNorm w) :=
  (((ContinuousLinearMap.compL ℝ Space Phase1 ℝ).flip
    (ContinuousLinearMap.inr ℝ Space Space)).continuous.measurable.comp
      (measurable_fderiv ℝ w)).norm

theorem velDerivNorm_le (w : Phase1 → ℝ) (z : Phase1) : velDerivNorm w z ≤ ‖fderiv ℝ w z‖ := by
  unfold velDerivNorm
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Space Space)

theorem abs_fderiv_vel_le (w : Phase1 → ℝ) (z : Phase1) (X : Space) :
    |fderiv ℝ w z ((0 : Space), X)| ≤ velDerivNorm w z * ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ Space Space)).le_opNorm X

/-- Retained pairing for a bounded measurable retained test. -/
theorem integral_mul_retProj_of_measurable {g : PS (k + m) → ℝ} (hg : Integrable g)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Measurable φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ∫ y, φ (retProj k m y) * g y = ∫ Z, φ Z * omInt k m g Z := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hg' : Integrable (fun q => g (e.symm q)) ((volume : Measure (Fin k → Phase1)).prod volume) :=
    (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hg
  have hFi : Integrable (fun q : (Fin k → Phase1) × (Fin m → Phase1) => φ q.1 * g (e.symm q))
      ((volume : Measure (Fin k → Phase1)).prod volume) :=
    hg'.bdd_mul (c := c) (hφ.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hφc _)
  rw [← (he.symm _).integral_comp e.symm.measurableEmbedding]
  simp only [retProj_markSplit_symm]
  rw [integral_prod _ hFi]
  refine integral_congr_ae (ae_of_all _ fun Z => ?_)
  simp only [omInt]
  exact integral_const_mul _ _

theorem integrable_omInt {g : PS (k + m) → ℝ} (hg : Integrable g) : Integrable (omInt k m g) := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hg' : Integrable (fun q => g (e.symm q)) ((volume : Measure (Fin k → Phase1)).prod volume) :=
    (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hg
  exact hg'.integral_prod_left

theorem ae_integrable_omInt_fiber {g : PS (k + m) → ℝ} (hg : Integrable g) :
    ∀ᵐ Z, Integrable fun Z' => g ((markSplit k m).symm (Z, Z')) := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hg' : Integrable (fun q => g (e.symm q)) ((volume : Measure (Fin k → Phase1)).prod volume) :=
    (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hg
  exact hg'.prod_right_ae

/-- **Symmetry among the omitted labels, pointwise a.e.** -/
theorem omInt_relabel_ae {G : PS (k + m) → ℝ} (hG : Integrable G)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {g : PS (k + m) → ℝ} (hgm : Measurable g) {c : ℝ} (hgc : ∀ y, |g y| ≤ c) (p q : Fin m) :
    omInt k m (fun y => G y * g (relabel (omSwap p q) y)) =ᵐ[volume]
      omInt k m (fun y => G y * g y) := by
  have := sigmaFinite_volume_pi k
  have hgσ : Measurable fun y => g (relabel (omSwap (k := k) p q) y) :=
    hgm.comp (relabel (omSwap (k := k) p q)).continuous.measurable
  have hi1 : Integrable fun y => G y * g (relabel (omSwap (k := k) p q) y) :=
    hG.mul_bdd (c := c) hgσ.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hgc _)
  have hi2 : Integrable fun y => G y * g y :=
    hG.mul_bdd (c := c) hgm.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hgc _)
  refine (integrable_omInt hi1).ae_eq_of_forall_setIntegral_eq _ _ (integrable_omInt hi2)
    fun A hA _ => ?_
  have hset : ∀ f : (Fin k → Phase1) → ℝ, ∫ Z in A, f Z = ∫ Z, A.indicator 1 Z * f Z := fun f => by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    by_cases hZ : Z ∈ A <;> simp [hZ]
  have hIm : Measurable (A.indicator (1 : (Fin k → Phase1) → ℝ)) := measurable_one.indicator hA
  have hIb : ∀ Z, |A.indicator (1 : (Fin k → Phase1) → ℝ) Z| ≤ 1 := fun Z => by
    by_cases hZ : Z ∈ A <;> simp [hZ]
  rw [hset, hset, ← integral_mul_retProj_of_measurable hi1 hIm hIb,
    ← integral_mul_retProj_of_measurable hi2 hIm hIb]
  have key := hsym (omSwap p q) (h := fun y => A.indicator 1 (retProj k m y) * g y)
    ((hIm.comp (retProj k m).continuous.measurable).mul hgm)
    ⟨c, fun y => by rw [abs_mul]; exact (mul_le_mul (hIb _) (hgc y) (abs_nonneg _) zero_le_one).trans (one_mul c).le⟩
  simp only [retProj_relabel_omSwap] at key
  calc ∫ y, A.indicator 1 (retProj k m y) * (G y * g (relabel (omSwap p q) y)) =
        ∫ y, G y * (A.indicator 1 (retProj k m y) * g (relabel (omSwap p q) y)) :=
          integral_congr_ae (ae_of_all _ fun y => by simp only; ring)
    _ = ∫ y, G y * (A.indicator 1 (retProj k m y) * g y) := key
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by simp only; ring)

/-- Integrating out the first omitted label against `H_{k+1}`, pointwise a.e. -/
theorem omInt_first_ae {G : PS (k + (m + 1)) → ℝ} {w u : Phase1 → ℝ}
    (hg : Integrable fun y => G y * (u (omProj k (m + 1) 0 y) *
      ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y))) :
    ∀ᵐ Z, omInt k (m + 1) (fun y => G y * (u (omProj k (m + 1) 0 y) *
      ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y))) Z =
      ∫ z, u z * markedMarginal1 k m G w Z z := by
  filter_upwards [ae_integrable_omInt_fiber hg] with Z hZ
  unfold omInt
  simp only [omProj_markSplit_symm] at hZ ⊢
  obtain ⟨h1, -⟩ := integral_fin_cons hZ
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [prod_erase_zero, Fin.cons_zero, Fin.cons_succ, markedMarginal1]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Z'' => ?_)
  simp only
  ring

/-- The majorant `2(N−k) b ∫ |∇_u w(z)| H_{k+1}(Z_k, z) dz` of `S₃` (zero if `N = k`). -/
noncomputable def srcS3Bound (k : ℕ) (bs : ℝ) :
    (m : ℕ) → (PS (k + m) → ℝ) → (Phase1 → ℝ) → (Fin k → Phase1) → ℝ
  | 0, _, _, _ => 0
  | m + 1, G, w, Z => 2 * ((m + 1 : ℕ) : ℝ) * bs *
      ∫ z, velDerivNorm w z * markedMarginal1 k m G w Z z

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

theorem abs_omSource_clip_le_ae_succ (hξ : IsClipProfile ξ) {G : PS (k + (m + 1)) → ℝ}
    (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + (m + 1)))) {h : PS (k + (m + 1)) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {s : ℝ} (hbs : 0 < b s) :
    ∀ᵐ Z, |omSource G w
        (fun j y => clipTerm ψ ξ a b E (k + (m + 1)) s y.1 (Fin.natAdd k j)) Z| ≤
      srcS3Bound k (b s) (m + 1) G w Z := by
  set B' := max B 1
  have hB1 : 1 ≤ B' := le_max_right _ _
  have hb2 : 0 < 2 * b s := by positivity
  set u : Phase1 → ℝ := fun z => 2 * b s * velDerivNorm w z with hu
  set g : Fin (m + 1) → PS (k + (m + 1)) → ℝ := fun j y => u (omProj k (m + 1) j y) *
      ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y) with hg
  have hgm : ∀ j, Measurable (g j) := fun j =>
    (measurable_const.mul ((measurable_velDerivNorm w).comp
      (omProj _ _ j).continuous.measurable)).mul
      (Finset.measurable_prod _ fun l _ => hwm.comp (omProj _ _ l).continuous.measurable)
  have hgb : ∀ j y, |g j y| ≤ 2 * b s * B' * B' ^ (m + 1) := fun j y => by
    simp only [hg, hu]
    rw [abs_mul, abs_mul, abs_of_pos hb2]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hb2.le) ?_ (abs_nonneg _) (by positivity)
    · rw [velDerivNorm, abs_of_nonneg (norm_nonneg _), ← velDerivNorm]
      exact (velDerivNorm_le _ _).trans ((hDwB _).trans (le_max_left _ _))
    · exact abs_prod_le_of_card_le _ hB1 (by simp) fun _ =>
        (hwB _).trans (le_max_left _ _)
  have hgi : ∀ j, Integrable fun y => G y * g j y := fun j =>
    hG.mul_bdd (hgm j).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hgb j y)
  have hrel : ∀ j y, g j y = g 0 (relabel (omSwap 0 j) y) := fun j y => by
    simp only [hg, omProj_relabel_omSwap, Equiv.swap_apply_left]
    rw [prod_erase_perm (Equiv.swap 0 j) 0 (fun l => w (omProj k (m + 1) l y)),
      Equiv.swap_apply_left]
  have hsymj : ∀ j, omInt k (m + 1) (fun y => G y * g j y) =ᵐ[volume]
      omInt k (m + 1) (fun y => G y * g 0 y) := fun j => by
    have := omInt_relabel_ae hG hsym (hgm 0) (hgb 0) 0 j
    simpa only [← hrel] using this
  have hsum : Integrable fun y => G y * ∑ j, g j y := by
    simp only [Finset.mul_sum]; exact integrable_finsetSum _ fun j _ => hgi j
  filter_upwards [ae_integrable_omInt_fiber hsum,
    ae_all_iff.2 fun j => ae_integrable_omInt_fiber (hgi j), ae_all_iff.2 hsymj,
    omInt_first_ae (w := w) (u := u) (hgi 0)] with Z hZs hZj hZsym hZ0
  calc _ ≤ omInt k (m + 1) (fun y => G y * ∑ j, g j y) Z := by
        unfold omSource omInt
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hZs (ae_of_all _ fun Z' => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 _)]
        refine mul_le_mul_of_nonneg_left ?_ (hG0 _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => hw0 _)]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => hw0 _)
        refine (abs_fderiv_vel_le _ _ _).trans ?_
        simp only [hu]
        rw [mul_comm (2 * b s)]
        exact mul_le_mul_of_nonneg_left (norm_clipTerm_le hξ hbs E a _ _ _)
          (norm_nonneg _)
    _ = ∑ j, omInt k (m + 1) (fun y => G y * g j y) Z := by
        unfold omInt
        simp only [Finset.mul_sum]
        exact integral_finsetSum _ fun j _ => hZj j
    _ = ∑ _j : Fin (m + 1), omInt k (m + 1) (fun y => G y * g 0 y) Z :=
        Finset.sum_congr rfl fun j _ => hZsym j
    _ = srcS3Bound k (b s) (m + 1) G w Z := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [hg] at hZ0 ⊢
        rw [hZ0]
        have e : ∫ z, u z * markedMarginal1 k m G w Z z =
            2 * b s * ∫ z, velDerivNorm w z * markedMarginal1 k m G w Z z := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [hu]
          ring
        rw [e, srcS3Bound]
        push_cast
        ring

/-- **`|S₃| ≤ 2(N−k) b ∫ |∇_u w(z)| H_{k+1} dz`** (the corresponding source passage), for almost every `Z_k`. -/
theorem abs_omSource_clip_le_ae (hξ : IsClipProfile ξ) {G : PS (k + m) → ℝ}
    (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {s : ℝ} (hbs : 0 < b s) :
    ∀ᵐ Z, |omSource G w (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z| ≤
      srcS3Bound k (b s) m G w Z := by
  cases m with
  | zero => exact ae_of_all _ fun Z => by simp [omSource, srcS3Bound, omInt]
  | succ m => exact abs_omSource_clip_le_ae_succ hξ hG hG0 hsym hwm hw0 hwB hDwB hbs

end TerminalFieldCoulomb.Hierarchy
