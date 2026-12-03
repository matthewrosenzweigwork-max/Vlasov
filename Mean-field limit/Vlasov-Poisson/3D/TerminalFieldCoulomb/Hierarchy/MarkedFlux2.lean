import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedFlux

/-!
# The source `S_2` of eq:markedeq via symmetry (`cmp_marked_eq`, the corresponding source passage, the corresponding source passage)

"In `S_2` we count ordered pairs, with the derivative on the first label."  Two relabellings:
first the differentiated omitted label is moved to `k + 1`, then the interacting one to `k + 2`
(`integral_srcS2_eq`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ} {ψ : Space → ℝ} {ζ a : ℝ}

/-- **Symmetrization of `S_2`.** -/
theorem integral_srcS2_eq (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    {G : PS (k + (m + 2)) → ℝ} (hG : Integrable G)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + (m + 2)))) {h : PS (k + (m + 2)) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) {B : ℝ} (hB : 1 ≤ B)
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ∫ Z, φ Z * omSource G w (fun j y => markOm ψ ζ a j y) Z =
      ∫ Z, φ Z * srcS2 ψ ζ a k (m + 2) G w Z := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_kLoc hψ hζ ha
  have hK := continuous_kLoc hψ hζ ha
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hφc 0)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  set N : ℝ := ((k + (m + 2) : ℕ) : ℝ) with hNdef
  have hMOb : ∀ (j : Fin (m + 2)) (y : PS (k + (m + 2))), ‖markOm (k := k) ψ ζ a j y‖ ≤
      |N⁻¹| * ((m + 2 : ℕ) * Kb) := fun j y => by
    have := norm_smul_sum_kLoc_le hKb N⁻¹ (Finset.univ.erase j)
      (fun j' => y.1 (Fin.natAdd k j) - y.1 (Fin.natAdd k j'))
    refine le_trans (by unfold markOm; exact this) ?_
    gcongr
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hr := omSum_cont_bound' (k := k) hwc hDwc hB hwB hDwB
    (fun j => continuous_markOm hψ hζ ha j) hMOb
  set h : Fin (m + 2) → PS (k + (m + 2)) → ℝ := fun j y => φ (retProj k (m + 2) y) *
    (fderiv ℝ w (omProj k (m + 2) j y) ((0 : Space), markOm ψ ζ a j y) *
      ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 2) l y)) with hh
  have hhc : ∀ j, Continuous (h j) := fun j => (hφ.comp (retProj _ _).continuous).mul (hr j).1
  have hhb : ∀ j y, |h j y| ≤ c * (B * (|N⁻¹| * ((m + 2 : ℕ) * Kb)) * B ^ (m + 2)) :=
    fun j y => by
      simp only [hh]; rw [abs_mul]; exact mul_le_mul (hφc _) ((hr j).2 y) (abs_nonneg _) hc0
  have hRc : Continuous fun y : PS (k + (m + 2)) => ∑ j, fderiv ℝ w (omProj k (m + 2) j y)
      ((0 : Space), markOm ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 2) l y) :=
    continuous_finsetSum _ fun j _ => (hr j).1
  have hRb : ∀ y, |∑ j, fderiv ℝ w (omProj k (m + 2) j y)
      ((0 : Space), markOm ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 2) l y)| ≤
      ∑ _j : Fin (m + 2), B * (|N⁻¹| * ((m + 2 : ℕ) * Kb)) * B ^ (m + 2) := fun y =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hr j).2 y)
  unfold omSource
  rw [← integral_mul_mul_retProj hG hRc hRb hφ hφc]
  have e1 : ∀ y, G y * (φ (retProj k (m + 2) y) * ∑ j, fderiv ℝ w (omProj k (m + 2) j y)
      ((0 : Space), markOm ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 2) l y)) =
      ∑ j, G y * h j y := fun y => by
    simp only [hh, Finset.mul_sum]
  rw [integral_congr_ae (ae_of_all _ e1),
    integral_finsetSum _ fun j _ => integrable_G_mul hG (hhc j) (hhb j)]
  rw [sum_integral_perm hsym 0 (hhc 0).measurable ⟨_, hhb 0⟩ (fun j => omSwap 0 j) fun j y => by
    simp only [hh, retProj_relabel_omSwap, omProj_relabel_omSwap, markOm_relabel,
      Equiv.swap_apply_left]
    rw [prod_erase_perm (Equiv.swap 0 j) 0 (fun l => w (omProj k (m + 2) l y)),
      Equiv.swap_apply_left]]
  -- second relabelling: the interacting label
  set q : Fin (m + 1) → PS (k + (m + 2)) → ℝ := fun j y => φ (retProj k (m + 2) y) *
    (fderiv ℝ w (omProj k (m + 2) 0 y)
      ((0 : Space), kLoc ψ ζ a ((omProj k (m + 2) 0 y).1 - (omProj k (m + 2) j.succ y).1)) *
      ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 2) l y)) with hq
  have hqc : ∀ j, Continuous (q j) := fun j => by
    refine (hφ.comp (retProj _ _).continuous).mul (Continuous.mul ?_
      (continuous_finsetProd _ fun l _ => hwc.comp (omProj k (m + 2) l).continuous))
    exact isBoundedBilinearMap_apply.continuous.comp
      ((hDwc.comp (omProj _ _ 0).continuous).prodMk (continuous_const.prodMk
        (hK.comp (by fun_prop))))
  have hqb : ∀ j y, |q j y| ≤ c * (B * Kb * B ^ (m + 2)) := fun j y => by
    simp only [hq]
    rw [abs_mul, abs_mul]
    refine mul_le_mul (hφc _) (mul_le_mul ?_ (abs_prod_le_of_card_le _ hB
      (by simpa using Finset.card_le_univ _) fun _ => hwB _) (abs_nonneg _) (by positivity))
      (by positivity) hc0
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _) hB0)
    rw [Prod.norm_def, norm_zero]; exact max_le (by positivity) (hKb _)
  have e2 : ∀ y, G y * h 0 y = N⁻¹ * ∑ j, G y * q j y := fun y => by
    simp only [hh, hq, markOm, prod_mk_zero_smul_sum, map_smul, map_sum, smul_eq_mul,
      sum_erase_zero (m := m + 1) (M := ℝ), Finset.mul_sum]
    rw [← hNdef, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [omProj_apply]
    ring
  have hs1 : ∀ j : Fin (m + 1), (0 : Fin (m + 2)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
  rw [integral_congr_ae (ae_of_all _ e2), integral_const_mul,
    integral_finsetSum _ fun j _ => integrable_G_mul hG (hqc j) (hqb j),
    sum_integral_perm hsym 0 (hqc 0).measurable ⟨_, hqb 0⟩
      (fun j => omSwap (0 : Fin (m + 1)).succ j.succ) fun j y => by
      simp only [hq, retProj_relabel_omSwap, omProj_relabel_omSwap, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (hs1 0) (hs1 j),
        prod_erase_perm (Equiv.swap (0 : Fin (m + 1)).succ j.succ) 0
          (fun l => w (omProj k (m + 2) l y)),
        Equiv.swap_apply_of_ne_of_ne (hs1 0) (hs1 j)]]
  -- the level `k + 2`
  set Φ : (Fin k → Phase1) → Phase1 → Phase1 → ℝ := fun _ z z' =>
    fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - z'.1)) * w z' with hΦ
  have hg2 : Integrable fun y => (G y * ∏ j : Fin m, w (omProj k (m + 2) j.succ.succ y)) •
      Φ (retProj k (m + 2) y) (omProj k (m + 2) 0 y)
        (omProj k (m + 2) (0 : Fin (m + 1)).succ y) := by
    refine (hG.mul_bdd (c := B ^ m) (continuous_finsetProd _ fun (j : Fin m) _ =>
      hwc.comp (omProj k (m + 2) j.succ.succ).continuous).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)).smul_bdd (B * Kb * B) ?_ (ae_of_all _ fun y => ?_)
    · rw [Real.norm_eq_abs]
      have := abs_prod_le_pow_of_le hB fun (j : Fin m) => hwB (omProj k (m + 2) j.succ.succ y)
      simp only [Fintype.card_fin] at this
      exact this
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hΦ]
      refine Continuous.mul ?_ (hwc.comp (omProj _ _ _).continuous)
      exact isBoundedBilinearMap_apply.continuous.comp
        ((hDwc.comp (omProj _ _ 0).continuous).prodMk (continuous_const.prodMk
          (hK.comp (by fun_prop))))
    · simp only [hΦ]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ (hwB _) (abs_nonneg _) (by positivity)
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _) hB0)
      rw [Prod.norm_def, norm_zero]; exact max_le (by positivity) (hKb _)
  have e3 : ∫ y, G y * q 0 y = ∫ y, φ (retProj k (m + 2) y) *
      ((G y * ∏ j : Fin m, w (omProj k (m + 2) j.succ.succ y)) *
        Φ (retProj k (m + 2) y) (omProj k (m + 2) 0 y)
          (omProj k (m + 2) (0 : Fin (m + 1)).succ y)) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hq, hΦ, prod_erase_zero, Fin.prod_univ_succ]
    ring
  have hL := integral_clm_markedMarginal2 (F := ℝ) (Φ := Φ) hg2
    (L := fun Z => φ Z • ContinuousLinearMap.id ℝ ℝ) (hφ.smul continuous_const) (c := c)
    fun Z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hφc Z)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hL
  rw [e3, hL]
  simp only [Fintype.card_fin]
  rw [show ∀ x : ℝ, ((m + 2 : ℕ) : ℝ) * (N⁻¹ * (((m + 1 : ℕ) : ℝ) * x)) =
    (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / N) * x from fun x => by ring, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Z => ?_)
  simp only [srcS2, hΦ]
  ring

end TerminalFieldCoulomb.Hierarchy
