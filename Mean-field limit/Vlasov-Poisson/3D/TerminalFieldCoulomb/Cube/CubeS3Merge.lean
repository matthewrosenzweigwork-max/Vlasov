import Mathlib
import TerminalFieldCoulomb.Cube.CubeDiffSym
import TerminalFieldCoulomb.Hierarchy.MarkedS3

/-!
# Merging the compensator and diffusion sources into one scalar source (A72 route step 5)

`cubeS3 = cubeCompSrc + cubeDiffSrcSym`, and the two integrability lemmas
`integrable_mul_cubeCompSrc`, `integrable_mul_cubeDiffSrcSym` (against a bounded continuous test)
giving `integral_mul_cubeS3`: `∫ φ · cubeS3 = ∫ φ · cubeCompSrc + ∫ φ · cubeDiffSrcSym`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

/-- The merged scalar source `S₃ = cubeCompSrc + cubeDiffSrcSym` (A72 step 5). -/
noncomputable def cubeS3 (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space)
    (d : ℝ) (g : ℝ → Phase1 → ℝ) (s : ℝ) (k m : ℕ) (G : PS (k + m) → ℝ) (w : Phase1 → ℝ)
    (S : Phase1 → ℝ) (Zk : Fin k → Phase1) : ℝ :=
  cubeCompSrc ψ ξ a b E d g s G w Zk + cubeDiffSrcSym k m G w S Zk

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

set_option maxHeartbeats 1600000 in
/-- Integrability of `φ · cubeCompSrc` for bounded continuous `φ`. -/
theorem integrable_mul_cubeCompSrc (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    {G : PS (k + m) → ℝ} (hG : Integrable G) {w : Phase1 → ℝ} (hwc : Continuous w) {B : ℝ}
    (hB : 1 ≤ B) (hwB : ∀ z, |w z| ≤ B) {g : ℝ → Phase1 → ℝ} {s : ℝ}
    (hDg : Continuous (fderiv ℝ (g s))) {Bg : ℝ} (hDgB : ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg) (d : ℝ)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    Integrable fun Z => φ Z * cubeCompSrc ψ ξ a b E d g s G w Z := by
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hDgB 0)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hφc 0)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  set Q : PS (k + m) → ℝ := fun y => ∏ j, w (omProj k m j y) with hQ
  have hQc : Continuous Q := continuous_finsetProd _ fun j _ => hwc.comp (omProj k m j).continuous
  have hQb : ∀ y, |Q y| ≤ B ^ m := fun y =>
    abs_prod_le_of_card_le _ hB (by simp) fun _ => hwB _
  have hCc : ∀ i : Fin k, Continuous fun y : PS (k + m) =>
      clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i) := fun i =>
    continuous_clipTerm_slice hξ hψ ha hb hbpos hE s _
  have hFc : ∀ i : Fin k, Continuous fun y : PS (k + m) => fderiv ℝ (g s) (retProj k m y i)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i)) := fun i =>
    isBoundedBilinearMap_apply.continuous.comp
      ((hDg.comp ((continuous_apply i).comp (retProj k m).continuous)).prodMk
        (continuous_const.prodMk (hCc i)))
  have hFb : ∀ (i : Fin k) y, |fderiv ℝ (g s) (retProj k m y i)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))| ≤ Bg * (2 * b s) :=
    fun i y => by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hDgB _) ?_ (norm_nonneg _) hBg0)
      rw [Prod.norm_def, norm_zero]
      exact max_le (by linarith [hbpos s]) (norm_clipTerm_le hξ (hbpos s) E a (k + m) y.1 _)
  set R6 : PS (k + m) → ℝ := fun y => -d * Q y * ∑ i : Fin k, fderiv ℝ (g s) (retProj k m y i)
    ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i)) with hR6
  have hR6c : Continuous R6 :=
    (continuous_const.mul hQc).mul (continuous_finsetSum _ fun i _ => hFc i)
  have hR6b : ∀ y, |R6 y| ≤ |d| * B ^ m * (k * (Bg * (2 * b s))) := fun y => by
    simp only [R6]
    rw [abs_mul, abs_mul, abs_neg]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hQb y) (abs_nonneg _)) ?_ (abs_nonneg _)
      (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin k, Bg * (2 * b s) := Finset.sum_le_sum fun i _ => hFb i y
      _ = k * (Bg * (2 * b s)) := by simp
  have hF : Integrable fun y => G y * (φ (retProj k m y) * R6 y) :=
    integrable_G_mul hG ((hφ.comp (retProj k m).continuous).mul hR6c)
      (c := c * (|d| * B ^ m * (k * (Bg * (2 * b s))))) fun y => by
      rw [abs_mul]
      exact mul_le_mul (hφc _) (hR6b y) (abs_nonneg _) hc0
  refine (integrable_omInt hF).congr (ae_of_all _ fun Z => ?_)
  beta_reduce
  simp only [cubeCompSrc, omInt]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Z' => ?_)
  simp only [retProj_markSplit_symm, hR6, hQ]
  ring

set_option maxHeartbeats 1600000 in
/-- Integrability of `φ · cubeDiffSrcSym` for bounded continuous `φ`. -/
theorem integrable_mul_cubeDiffSrcSym {G : PS (k + m) → ℝ} (hG : Integrable G) {w : Phase1 → ℝ}
    (hwc : Continuous w) {B : ℝ} (hB : 1 ≤ B) (hwB : ∀ z, |w z| ≤ B) {S : Phase1 → ℝ}
    (hSc : Continuous S) {BS : ℝ} (hSB : ∀ z, |S z| ≤ BS)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    Integrable fun Z => φ Z * cubeDiffSrcSym k m G w S Z := by
  cases m with
  | zero => simp [cubeDiffSrcSym]
  | succ m =>
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have hg : Integrable fun y : PS (k + (m + 1)) => G y * (S (omProj k (m + 1) 0 y) *
        ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y)) :=
      integrable_G_mul hG ((hSc.comp (omProj _ _ 0).continuous).mul
        (continuous_finsetProd _ fun l _ => hwc.comp (omProj _ _ l).continuous))
        (c := BS * B ^ (m + 1)) fun y => by
        rw [abs_mul]
        exact mul_le_mul (hSB _) (abs_prod_le_of_card_le _ hB
          (by simp) fun _ => hwB _) (abs_nonneg _)
          ((abs_nonneg _).trans (hSB 0))
    have hae := omInt_first_ae hg
    have hI : Integrable fun Z => φ Z * (((m + 1 : ℕ) : ℝ) *
        omInt k (m + 1) (fun y => G y * (S (omProj k (m + 1) 0 y) *
          ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y))) Z) :=
      ((integrable_omInt hg).const_mul _).bdd_mul hφ.aestronglyMeasurable
        (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hφc Z)
    refine hI.congr ?_
    filter_upwards [hae] with Z hZ
    simp only [cubeDiffSrcSym]
    rw [hZ]
    congr 2
    exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)

set_option maxHeartbeats 1600000 in
/-- **The merged source in weak form**: `∫ φ · S₃ = ∫ φ · cubeCompSrc + ∫ φ · cubeDiffSrcSym`. -/
theorem integral_mul_cubeS3 (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    {G : PS (k + m) → ℝ} (hG : Integrable G) {w : Phase1 → ℝ} (hwc : Continuous w) {B : ℝ}
    (hB : 1 ≤ B) (hwB : ∀ z, |w z| ≤ B) {g : ℝ → Phase1 → ℝ} {s : ℝ}
    (hDg : Continuous (fderiv ℝ (g s))) {Bg : ℝ} (hDgB : ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg) (d : ℝ)
    {S : Phase1 → ℝ} (hSc : Continuous S) {BS : ℝ} (hSB : ∀ z, |S z| ≤ BS)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ∫ Z, φ Z * cubeS3 ψ ξ a b E d g s k m G w S Z =
      (∫ Z, φ Z * cubeCompSrc ψ ξ a b E d g s G w Z) +
        ∫ Z, φ Z * cubeDiffSrcSym k m G w S Z := by
  simp only [cubeS3, mul_add]
  exact integral_add (integrable_mul_cubeCompSrc hξ hψ ha hb hbpos hE hG hwc hB hwB hDg hDgB d hφ hφc)
    (integrable_mul_cubeDiffSrcSym hG hwc hB hwB hSc hSB hφ hφc)

end TerminalFieldCoulomb.Cube
