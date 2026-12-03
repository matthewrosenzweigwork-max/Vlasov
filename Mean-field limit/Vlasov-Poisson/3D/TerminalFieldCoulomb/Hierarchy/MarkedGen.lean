import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedTest
import TerminalFieldCoulomb.Hierarchy.ZetaAux

/-!
# Generator of the marked tests for the ζ-regularized auxiliary system (`cmp_marked_eq`)

Source (the corresponding source passage): "For each omitted label, its prescribed backward operator annihilates `w`. The
independent velocity noises have zero cross variation."

For `N = k + m`, a `C^{1,2}` retained test `φ(s, Z_k)` and a `C^{1,2}` mark `w(s, z)` which solves
the prescribed backward equation `∂_s w + u · ∇_y w + E(s, y) · ∇_u w + ν Δ_u w = 0` on `(0, T)`
(the form of `Prescribed.pres_backward_equation`), at every `s ∈ (0, T)`
(`genDrift_markedTest`):

  `(∂_s + L_aux)[φ ∏_j w(z_{k+j})] = (∏_j w(z_{k+j})) (∂_s + L_aux)[φ ∘ Z_k]
      + φ ∑_j ∇_u w(z_{k+j}) · (F_{k+j} − E(s, x_{k+j})) ∏_{l ≠ j} w(z_{k+l})`,

where `F_i − E(s, xᵢ) = N⁻¹ ∑_{l≠i} (K_ζ − K_a)(xᵢ − x_l) + cᵢ` (pair force plus clip term).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ}

/-- The unit velocity vector `(0, e_c)` of one-particle phase space. -/
noncomputable def velUnit1 (c : Fin 3) : Phase1 := (0, EuclideanSpace.single c (1 : ℝ))

/-- The prescribed backward equation for a mark `w` on `(0, T)`:
`∂_s w(s, z) = −(∇w(s, z) · (u, E(s, y)) + ν Δ_u w(s, z))`, `z = (y, u)`. -/
def IsBackwardSol (T ν : ℝ) (E : ℝ → Space → Space) (w : ℝ → Phase1 → ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ z : Phase1, HasDerivAt (fun r => w r z)
    (-(fderiv ℝ (w s) z (z.2, E s z.1) +
      ν * ∑ c, fderiv ℝ (fderiv ℝ (w s)) z (velUnit1 c) (velUnit1 c))) s

theorem omProj_noiseVec (ν : ℝ) (j : Fin m) (ik : Fin (k + m) × Fin 3) :
    omProj k m j (noiseVec (k + m) ν ik) =
      if ik.1 = Fin.natAdd k j then Real.sqrt (2 * ν) • velUnit1 ik.2 else 0 := by
  obtain ⟨i, c⟩ := ik
  by_cases h : i = Fin.natAdd k j
  · subst h
    simp [noiseVec, velUnit1, Prod.smul_mk]
  · have h' : Fin.natAdd k j ≠ i := fun e => h e.symm
    simp [noiseVec, h, h']

theorem retProj_noiseVec_natAdd (ν : ℝ) (j : Fin m) (c : Fin 3) :
    retProj k m (noiseVec (k + m) ν (Fin.natAdd k j, c)) = 0 := by
  funext i
  have h : Fin.castAdd m i ≠ Fin.natAdd k j := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  simp [noiseVec, h]

theorem omProj_noiseVec_castAdd (ν : ℝ) (j : Fin m) (i : Fin k) (c : Fin 3) :
    omProj k m j (noiseVec (k + m) ν (Fin.castAdd m i, c)) = 0 := by
  rw [omProj_noiseVec]
  have h : Fin.castAdd m i ≠ Fin.natAdd k j := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  simp [h]

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ}

/-- **An omitted label: the backward operator annihilates the mark** (the corresponding source passage). -/
theorem genDrift_omitted (hT : 0 < T) (hν : 0 ≤ ν) (hw : HRS.IsC12On T univ w)
    (hbw : IsBackwardSol T ν E w) (j : Fin m) {s : ℝ} (hs : s ∈ Ioo 0 T) (y : PS (k + m)) :
    genDrift T (fun s y => w s (omProj k m j y)) (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) s y =
      fderiv ℝ (w s) (omProj k m j y)
        (0, zetaPairForce ψ ζ a (k + m) y.1 (Fin.natAdd k j) +
          clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) := by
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

theorem fderiv_omitted_apply (hw : HRS.IsC12On T univ w) (j : Fin m) {s : ℝ}
    (hs : s ∈ Icc 0 T) (y e : PS (k + m)) :
    fderiv ℝ (fun y => w s (omProj k m j y)) y e =
      fderiv ℝ (w s) (omProj k m j y) (omProj k m j e) := by
  rw [isC12On_fderiv_comp_clm_eq (omProj k m j) hw hs y]
  rfl

/-- **Generator of the marked test** (the corresponding source passage): retained part plus, for each omitted label, the
mark derivative against the non-prescribed part of its acceleration. -/
theorem genDrift_markedTest (hT : 0 < T) (hν : 0 ≤ ν) (hφ : HRS.IsC12On T univ φ)
    (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (y : PS (k + m)) :
    genDrift T (markedTest k m φ w) (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) s y =
      (∏ j, w s (omProj k m j y)) *
          genDrift T (fun s y => φ s (retProj k m y)) (zetaAuxDrift ψ ξ ζ a b E (k + m))
            (noiseVec (k + m) ν) s y +
        φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
            (0, zetaPairForce ψ ζ a (k + m) y.1 (Fin.natAdd k j) +
              clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) *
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
  simp only [genDrift_omitted hT hν hw hbw _ hs y]
  ring

end TerminalFieldCoulomb.Hierarchy
