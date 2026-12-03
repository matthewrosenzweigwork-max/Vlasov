import Mathlib
import TerminalFieldCoulomb.Cube.CubeMarkedEqPre
import TerminalFieldCoulomb.Hierarchy.MarkedFlux
import TerminalFieldCoulomb.Hierarchy.MarkedEq

/-!
# Symmetrization of the cube diffusion source (A72 route step 4)

`cubeDiffSrcSym k (m + 1) G w S Zk = (m + 1) ∫ H_{k+1}(Zk, z) S(z) dz` (`N − k = m + 1`; the source's
`(N−k) ν d² ∫ |∇_v u|² w H_{k+1}` for `S = cubeExpSrc = ν d² |∇_v u|² w`), and
`integral_cubeDiffSrc_eq`: for a label-symmetric density `G`, testing against a bounded continuous
`φ`, `cubeDiffSrc` and `cubeDiffSrcSym` agree.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

/-- The symmetrized diffusion source `(N − k) ∫ H_{k+1}(Z_k, z) S(z) dz` (`N − k = m`; zero when
`m = 0`). -/
noncomputable def cubeDiffSrcSym (k : ℕ) :
    (m : ℕ) → (PS (k + m) → ℝ) → (Phase1 → ℝ) → (Phase1 → ℝ) → (Fin k → Phase1) → ℝ
  | 0, _, _, _, _ => 0
  | m + 1, G, w, S, Z => ((m + 1 : ℕ) : ℝ) * ∫ z, markedMarginal1 k m G w Z z * S z

variable {k : ℕ}

set_option maxHeartbeats 1600000 in
/-- **Symmetrization of the cube diffusion source.** -/
theorem integral_cubeDiffSrc_eq :
    ∀ {m : ℕ} {G : PS (k + m) → ℝ}, Integrable G →
    (∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y) →
    ∀ {w : Phase1 → ℝ}, Continuous w → ∀ {B : ℝ}, 1 ≤ B → (∀ z, |w z| ≤ B) →
    ∀ {S : Phase1 → ℝ}, Continuous S → ∀ {BS : ℝ}, (∀ z, |S z| ≤ BS) →
    ∀ {φ : (Fin k → Phase1) → ℝ}, Continuous φ → ∀ {c : ℝ}, (∀ Z, |φ Z| ≤ c) →
    ∫ Z, φ Z * cubeDiffSrc G w S Z = ∫ Z, φ Z * cubeDiffSrcSym k m G w S Z
  | 0, G, _, _, w, _, _, _, _, S, _, _, _, φ, _, _, _ => by
    simp [cubeDiffSrc, cubeDiffSrcSym, omInt]
  | m + 1, G, hG, hsym, w, hwc, B, hB, hwB, S, hSc, BS, hSB, φ, hφ, c, hφc => by
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hφc 0)
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have hBS0 : 0 ≤ BS := (abs_nonneg _).trans (hSB 0)
    set h : Fin (m + 1) → PS (k + (m + 1)) → ℝ := fun j y => φ (retProj k (m + 1) y) *
      (S (omProj k (m + 1) j y) * ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)) with hh
    have hr : ∀ j, Continuous (fun y : PS (k + (m + 1)) => S (omProj k (m + 1) j y) *
        ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)) := fun j =>
      (hSc.comp (omProj _ _ j).continuous).mul
        (continuous_finsetProd _ fun l _ => hwc.comp (omProj _ _ l).continuous)
    have hrb : ∀ j y, |S (omProj k (m + 1) j y) *
        ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)| ≤ BS * B ^ (m + 1) := fun j y => by
      rw [abs_mul]
      exact mul_le_mul (hSB _) (abs_prod_le_of_card_le _ hB (by simpa using Finset.card_le_univ _)
        fun _ => hwB _) (abs_nonneg _) hBS0
    have hhc : ∀ j, Continuous (h j) := fun j => (hφ.comp (retProj _ _).continuous).mul (hr j)
    have hhb : ∀ j y, |h j y| ≤ c * (BS * B ^ (m + 1)) := fun j y => by
      simp only [hh]; rw [abs_mul]; exact mul_le_mul (hφc _) (hrb j y) (abs_nonneg _) hc0
    have hRc : Continuous fun y : PS (k + (m + 1)) => ∑ j, S (omProj k (m + 1) j y) *
        ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y) :=
      continuous_finsetSum _ fun j _ => hr j
    have hRb : ∀ y, |∑ j, S (omProj k (m + 1) j y) *
        ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)| ≤
        ∑ _j : Fin (m + 1), BS * B ^ (m + 1) := fun y =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hrb j y)
    unfold cubeDiffSrc
    rw [← integral_mul_mul_retProj hG hRc hRb hφ hφc]
    have e1 : ∀ y, G y * (φ (retProj k (m + 1) y) * ∑ j, S (omProj k (m + 1) j y) *
        ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)) = ∑ j, G y * h j y := fun y => by
      simp only [hh, Finset.mul_sum]
    rw [integral_congr_ae (ae_of_all _ e1),
      integral_finsetSum _ fun j _ => integrable_G_mul hG (hhc j) (hhb j)]
    rw [sum_integral_perm hsym 0 (hhc 0).measurable ⟨_, hhb 0⟩ (fun j => omSwap 0 j) fun j y => by
      simp only [hh, retProj_relabel_omSwap, omProj_relabel_omSwap, Equiv.swap_apply_left]
      rw [prod_erase_perm (Equiv.swap 0 j) 0 (fun l => w (omProj k (m + 1) l y)),
        Equiv.swap_apply_left]]
    have hg2 : Integrable fun y => (G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) •
        (fun (_ : Fin k → Phase1) z => S z) (retProj k (m + 1) y) (omProj k (m + 1) 0 y) := by
      refine (hG.mul_bdd (c := B ^ m) (continuous_finsetProd _ fun (j : Fin m) _ =>
        hwc.comp (omProj k (m + 1) j.succ).continuous).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)).smul_bdd BS ?_ (ae_of_all _ fun y => ?_)
      · rw [Real.norm_eq_abs]
        have := abs_prod_le_pow_of_le hB fun (j : Fin m) => hwB (omProj k (m + 1) j.succ y)
        simp only [Fintype.card_fin] at this
        exact this
      · exact (hSc.comp (omProj _ _ 0).continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact hSB _
    have e2 : ∫ y, G y * h 0 y = ∫ y, φ (retProj k (m + 1) y) *
        ((G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) *
          (fun (_ : Fin k → Phase1) z => S z) (retProj k (m + 1) y) (omProj k (m + 1) 0 y)) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hh, prod_erase_zero]
      ring
    have hL := integral_clm_markedMarginal1 (F := ℝ) (Φ := fun (_ : Fin k → Phase1) z => S z) hg2
      (L := fun Z => φ Z • ContinuousLinearMap.id ℝ ℝ) (hφ.smul continuous_const) (c := c)
      fun Z => by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hφc Z)
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hL
    rw [e2, hL]
    simp only [cubeDiffSrcSym, Fintype.card_fin]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun Z => by simp only; ring)

section CompBound

variable {m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **The retained-label compensator bound** (the corresponding source passage): for a nonnegative density `G` and nonnegative
bounded mark `w'`, and `|∂_v g(s, z) · c| ≤ Gv ‖c‖` (the velocity-gradient sup norm `‖∇_v u‖_∞`),
`|cubeCompSrc| ≤ 2 k |d| b(s) ‖∇_v u‖_∞ H_k` for almost every `Z_k`. -/
theorem abs_cubeCompSrc_le_ae (hξ : IsClipProfile ξ) {G : PS (k + m) → ℝ} (hG : Integrable G)
    (hG0 : ∀ y, 0 ≤ G y) {w' : Phase1 → ℝ} (hwm : Measurable w') (hw0 : ∀ z, 0 ≤ w' z) {B : ℝ}
    (hwB : ∀ z, |w' z| ≤ B) {s : ℝ} (hbs : 0 < b s) {g : ℝ → Phase1 → ℝ} {Gv : ℝ}
    (hGv0 : 0 ≤ Gv)
    (hGv : ∀ z (c : Space), |fderiv ℝ (g s) z ((0 : Space), c)| ≤ Gv * ‖c‖) (d : ℝ) :
    ∀ᵐ Z, |cubeCompSrc ψ ξ a b E d g s G w' Z| ≤
      2 * k * |d| * b s * Gv * markedMarginal k m G w' Z := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set g' : PS (k + m) → ℝ := fun y => G y * ∏ j, w' (omProj k m j y) with hg
  have hgm : Measurable fun y : PS (k + m) => ∏ j, w' (omProj k m j y) :=
    Finset.measurable_prod _ fun j _ => hwm.comp (omProj k m j).continuous.measurable
  have hgi : Integrable g' := hG.mul_bdd (c := max B 1 ^ m) hgm.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_prod_le_of_card_le _ (le_max_right B 1) (by simp) fun j =>
        (hwB _).trans (le_max_left _ _))
  have hg0 : ∀ y, 0 ≤ g' y := fun y => mul_nonneg (hG0 y) (Finset.prod_nonneg fun _ _ => hw0 _)
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hfib := ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hgi).prod_right_ae
  filter_upwards [hfib] with Z hZ
  rw [markedMarginal_eq_omInt]
  unfold cubeCompSrc omInt
  rw [← integral_const_mul]
  simp only [Function.comp_def] at hZ
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hZ.const_mul _) (ae_of_all _ fun Z' => ?_)
  set y := (markSplit k m).symm (Z, Z') with hy
  have hP0 : 0 ≤ ∏ j, w' (omProj k m j y) := Finset.prod_nonneg fun _ _ => hw0 _
  have hS : |∑ i : Fin k, fderiv ℝ (g s) (retProj k m y i)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))| ≤ k * (Gv * (2 * b s)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc _ ≤ ∑ _i : Fin k, Gv * (2 * b s) := Finset.sum_le_sum fun i _ =>
            (hGv _ _).trans (mul_le_mul_of_nonneg_left (norm_clipTerm_le hξ hbs E a (k + m) _ _) hGv0)
        _ = _ := by simp)
  beta_reduce
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hG0 y), abs_of_nonneg hP0]
  have hb0 : 0 ≤ b s := hbs.le
  have : |d| * (∏ j, w' (omProj k m j y)) *
      |∑ i : Fin k, fderiv ℝ (g s) (retProj k m y i)
        ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))| ≤
      |d| * (∏ j, w' (omProj k m j y)) * (k * (Gv * (2 * b s))) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg (abs_nonneg _) hP0)
  nlinarith [hG0 y, mul_nonneg (hG0 y) (mul_nonneg (abs_nonneg d) hP0)]

end CompBound

end TerminalFieldCoulomb.Cube
