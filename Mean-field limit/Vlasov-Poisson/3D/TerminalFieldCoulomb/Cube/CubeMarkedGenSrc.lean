import Mathlib
import TerminalFieldCoulomb.Cube.CubeExpMark
import TerminalFieldCoulomb.Hierarchy.MarkedGenSplit

/-!
# Generator of the marked tests for a mark with a source (the corresponding source passage)

Copies of `genDrift_omitted`, `genDrift_markedTest`, `genDrift_markedTest_split` for a mark `w`
with `(∂_s + L) w = S` (`IsBackwardSolSrc`): the generator of `φ(Z_k) ∏_j w(z_{k+j})` acquires
exactly the extra term `φ ∑_j S(s, z_{k+j}) ∏_{l ≠ j} w(z_{k+l})`; for `S = 0` they reduce to the
registered statements.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {k m : ℕ}
variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ}

/-- **An omitted label: the backward operator annihilates the mark** (the corresponding source passage). -/
theorem genDrift_omitted_src (hT : 0 < T) (hν : 0 ≤ ν) (hw : HRS.IsC12On T univ w)
    {S : ℝ → Phase1 → ℝ} (hbw : IsBackwardSolSrc T ν E w S) (j : Fin m) {s : ℝ} (hs : s ∈ Ioo 0 T) (y : PS (k + m)) :
    genDrift T (fun s y => w s (omProj k m j y)) (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) s y =
      fderiv ℝ (w s) (omProj k m j y)
        (0, zetaPairForce ψ ζ a (k + m) y.1 (Fin.natAdd k j) +
          clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) +
      S s (omProj k m j y) := by
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  rw [genDrift_comp_clm (omProj k m j) hw hsI y]
  set z := omProj k m j y with hz
  have hder := (hbw s hs z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT s hsI)
  rw [hder]
  -- the noise sum
  have hnoise : (1 / 2 : ℝ) * ∑ ik : Fin (k + m) × Fin 3,
      fderiv ℝ (fderiv ℝ (w s)) z (omProj k m j (noiseVec (k + m) ν ik))
        (omProj k m j (noiseVec (k + m) ν ik)) =
      ν * ∑ c, fderiv ℝ (fderiv ℝ (w s)) z (velUnit1 c) (velUnit1 c) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.natAdd k j)]
    · simp only [omProj_noiseVec, ite_true, map_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * ν by linarith)
      linear_combination (1 / 2 * fderiv ℝ (fderiv ℝ (w s)) z (velUnit1 c) (velUnit1 c)) * h
    · intro i _ hi
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [omProj_noiseVec]
      simp [hi]
    · simp
  rw [hnoise]
  have hdrift : omProj k m j (zetaAuxDrift ψ ξ ζ a b E (k + m) s y) =
      (z.2, E s z.1) + (0, zetaPairForce ψ ζ a (k + m) y.1 (Fin.natAdd k j) +
          clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) := by
    simp only [omProj_apply, zetaAuxDrift, zetaAuxForce, hz, Prod.mk_add_mk, add_zero]
    congr 1
    abel
  rw [hdrift, map_add]
  ring


/-- **Generator of the marked test** (the corresponding source passage): retained part plus, for each omitted label, the
mark derivative against the non-prescribed part of its acceleration. -/
theorem genDrift_markedTest_src (hT : 0 < T) (hν : 0 ≤ ν) (hφ : HRS.IsC12On T univ φ)
    (hw : HRS.IsC12On T univ w) {S : ℝ → Phase1 → ℝ} (hbw : IsBackwardSolSrc T ν E w S) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (y : PS (k + m)) :
    genDrift T (markedTest k m φ w) (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) s y =
      (∏ j, w s (omProj k m j y)) *
          genDrift T (fun s y => φ s (retProj k m y)) (zetaAuxDrift ψ ξ ζ a b E (k + m))
            (noiseVec (k + m) ν) s y +
        φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
            (0, zetaPairForce ψ ζ a (k + m) y.1 (Fin.natAdd k j) +
              clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) +
      φ s (retProj k m y) * ∑ j, S s (omProj k m j y) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) := by
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hF : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HRS.IsC12On T univ (fun s y => w s (omProj k m j y)) := fun j _ =>
    isC12On_comp_clm (omProj k m j) hw
  have hR := isC12On_comp_clm (retProj k m) hφ
  unfold markedTest
  rw [genDrift_mul hT hR (isC12On_markProd hT hw) hsI y]
  have hprod := genDrift_finset_prod hT Finset.univ hF (zetaAuxDrift ψ ξ ζ a b E (k + m))
    (noiseVec (k + m) ν) hsI y (fun ik j _ j' _ hjj' => by
      rw [fderiv_omitted_apply hw j hsI, fderiv_omitted_apply hw j' hsI]
      by_cases h : ik.1 = Fin.natAdd k j
      · right
        rw [omProj_noiseVec]
        have h' : ik.1 ≠ Fin.natAdd k j' := fun e =>
          hjj' ((Fin.natAdd_inj k).1 (h.symm.trans e))
        simp [h']
      · left
        rw [omProj_noiseVec]
        simp [h])
  have hcross : ∑ ik : Fin (k + m) × Fin 3,
      fderiv ℝ (fun y => φ s (retProj k m y)) y (noiseVec (k + m) ν ik) *
        fderiv ℝ (fun y => ∏ j, w s (omProj k m j y)) y (noiseVec (k + m) ν ik) = 0 := by
    refine Finset.sum_eq_zero fun ik _ => ?_
    obtain ⟨i, c⟩ := ik
    induction i using Fin.addCases with
    | left i =>
      rw [fderiv_finset_prod_apply_eq_zero hT Finset.univ hF hsI y _ fun j _ => by
        rw [fderiv_omitted_apply hw j hsI, omProj_noiseVec_castAdd, map_zero], mul_zero]
    | right j =>
      rw [isC12On_fderiv_comp_clm_eq (retProj k m) hφ hsI y, ContinuousLinearMap.comp_apply,
        retProj_noiseVec_natAdd, map_zero, zero_mul]
  rw [hprod, hcross, add_zero]
  simp only [genDrift_omitted_src hT hν hw hbw _ hs y, add_mul, Finset.sum_add_distrib]
  ring


/-- **Split generator of the marked test** (the corresponding source passage), at `s ∈ (0, T)`. -/
theorem genDrift_markedTest_split_src (hψ : IsRadialMollifier ψ) (hT : 0 < T) (hν : 0 ≤ ν)
    (hφ : HRS.IsC12On T univ φ) (hw : HRS.IsC12On T univ w) {S : ℝ → Phase1 → ℝ} (hbw : IsBackwardSolSrc T ν E w S)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (y : PS (k + m)) :
    genDrift T (markedTest k m φ w) (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) s y =
      (∏ j, w s (omProj k m j y)) * retGen T ν φ ψ ζ a (k + m) E s (retProj k m y) +
      (∏ j, w s (omProj k m j y)) * ∑ i, fderiv ℝ (φ s) (retProj k m y)
          (Pi.single i ((0 : Space), omPair ψ ζ a i y)) +
      (∏ j, w s (omProj k m j y)) * ∑ i, fderiv ℝ (φ s) (retProj k m y)
          (Pi.single i ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))) +
      φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y) ((0 : Space), markRet ψ ζ a j y) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) +
      φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y) ((0 : Space), markOm ψ ζ a j y) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) +
      φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
          ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) +
      φ s (retProj k m y) * ∑ j, S s (omProj k m j y) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) := by
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  rw [genDrift_markedTest_src hT hν hφ hw hbw hs y, genDrift_comp_clm (retProj k m) hφ hsI y,
    retProj_zetaAuxDrift hψ s y]
  have hnoise : (1 / 2 : ℝ) * ∑ ik : Fin (k + m) × Fin 3,
      fderiv ℝ (fderiv ℝ (φ s)) (retProj k m y) (retProj k m (noiseVec (k + m) ν ik))
        (retProj k m (noiseVec (k + m) ν ik)) =
      ν * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (φ s)) (retProj k m y) (Pi.single i (velUnit1 c))
        (Pi.single i (velUnit1 c)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_add]
    simp only [retProj_noiseVec_castAdd, retProj_noiseVec_natAdd, map_zero,
      Finset.sum_const_zero, add_zero, map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * ν by linarith)
    linear_combination (1 / 2 * fderiv ℝ (fderiv ℝ (φ s)) (retProj k m y) (Pi.single i (velUnit1 c))
      (Pi.single i (velUnit1 c))) * h
  rw [hnoise]
  simp only [map_add, map_sum, zetaPairForce_natAdd hψ]
  have hsplit : ∀ j, fderiv ℝ (w s) (omProj k m j y)
      ((0 : Space), markRet ψ ζ a j y + markOm ψ ζ a j y +
        clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) =
      fderiv ℝ (w s) (omProj k m j y) ((0 : Space), markRet ψ ζ a j y) +
      fderiv ℝ (w s) (omProj k m j y) ((0 : Space), markOm ψ ζ a j y) +
      fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) := by
    intro j
    rw [← map_add, ← map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero]
  simp only [hsplit, add_mul, Finset.sum_add_distrib, retGen]
  ring


end TerminalFieldCoulomb.Cube
