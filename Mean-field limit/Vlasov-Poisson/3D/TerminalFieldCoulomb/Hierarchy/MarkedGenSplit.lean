import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedGen

/-!
# Splitting the generator of the marked tests (`cmp_marked_eq`, the corresponding source passage)

For `N = k + m`, `y ∈ PS N`, `Z_k = retProj y` and an omitted label `j`, the ζ-regularized
local force `K_L = K_ζ − K_a` (`kLoc`, "we write `K_L` also for its force in this calculation",
the corresponding source passage) splits as

* retained label `i`: `N⁻¹ ∑_{j ≠ i} K_L(xᵢ − xⱼ) = N⁻¹ ∑_{j ≤ k, j ≠ i} K_L(xᵢ − xⱼ) + omPair i y`
  (`omPair i y = N⁻¹ ∑_{j > k} K_L(xᵢ − y_j)`, which becomes the flux `J_i`);
* omitted label `j`: `N⁻¹ ∑_{l ≠ j} K_L(y_j − x_l) = markRet j y + markOm j y`, the forces from
  the retained labels (`S_1`) and from the other omitted labels (`S_2`).

`retField` is the retained transport field of `𝓛_k` (velocities `vᵢ`, accelerations
`E_i + N⁻¹ ∑_{j ≠ i, j ≤ k} K_L(xᵢ − xⱼ)`), and `retGen φ = ∂_s φ + 𝓛_k φ + ν Δ_V φ`.

`genDrift_markedTest_split` (s ∈ (0, T)): the generator of `φ(Z_k) ∏_j w(z_{k+j})` is

  `∏w · retGen φ + ∏w · ∑ᵢ ∇_{vᵢ}φ · (omPair i + cᵢ)
     + φ ∑_j ∇_u w(z_j) · (markRet j + markOm j + c_{k+j}) ∏_{l ≠ j} w(z_l)`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- The ζ-regularized local force `K_L = K_ζ − K_a`. -/
noncomputable def kLoc (ψ : Space → ℝ) (ζ a : ℝ) (x : Space) : Space :=
  kernelSmooth ψ ζ x - kernelSmooth ψ a x

theorem kLoc_zero {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (ζ a : ℝ) : kLoc ψ ζ a 0 = 0 := by
  simp [kLoc, kernelSmooth_zero hψ]

variable {k m : ℕ}

/-- The retained transport field of `𝓛_k`: velocities `vᵢ` and accelerations
`E(s, xᵢ) + N⁻¹ ∑_{j ≤ k, j ≠ i} K_L(xᵢ − xⱼ)`. -/
noncomputable def retField (ψ : Space → ℝ) (ζ a : ℝ) (N : ℕ) (E : ℝ → Space → Space) (s : ℝ)
    (Z : Fin k → Phase1) : Fin k → Phase1 :=
  fun i => ((Z i).2, E s (Z i).1 + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kLoc ψ ζ a ((Z i).1 - (Z j).1))

/-- `(∂_s + 𝓛_k + ν Δ_V) φ`, the time derivative taken within `[0, T]`. -/
noncomputable def retGen (T ν : ℝ) (φ : ℝ → (Fin k → Phase1) → ℝ) (ψ : Space → ℝ) (ζ a : ℝ)
    (N : ℕ) (E : ℝ → Space → Space) (s : ℝ) (Z : Fin k → Phase1) : ℝ :=
  derivWithin (fun r => φ r Z) (Icc 0 T) s + fderiv ℝ (φ s) Z (retField ψ ζ a N E s Z) +
    ν * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (φ s)) Z (Pi.single i (velUnit1 c)) (Pi.single i (velUnit1 c))

/-- Force on the retained label `i` from the omitted labels: `N⁻¹ ∑_{j} K_L(xᵢ − y_j)`. -/
noncomputable def omPair (ψ : Space → ℝ) (ζ a : ℝ) (i : Fin k) (y : PS (k + m)) : Space :=
  ((k + m : ℕ) : ℝ)⁻¹ • ∑ j : Fin m, kLoc ψ ζ a (y.1 (Fin.castAdd m i) - y.1 (Fin.natAdd k j))

/-- Force on the omitted label `j` from the retained labels: `N⁻¹ ∑_{i ≤ k} K_L(y_j − xᵢ)`. -/
noncomputable def markRet (ψ : Space → ℝ) (ζ a : ℝ) (j : Fin m) (y : PS (k + m)) : Space :=
  ((k + m : ℕ) : ℝ)⁻¹ • ∑ i : Fin k, kLoc ψ ζ a (y.1 (Fin.natAdd k j) - y.1 (Fin.castAdd m i))

/-- Force on the omitted label `j` from the other omitted labels:
`N⁻¹ ∑_{j' ≠ j} K_L(y_j − y_{j'})`. -/
noncomputable def markOm (ψ : Space → ℝ) (ζ a : ℝ) (j : Fin m) (y : PS (k + m)) : Space :=
  ((k + m : ℕ) : ℝ)⁻¹ • ∑ j' ∈ Finset.univ.erase j,
    kLoc ψ ζ a (y.1 (Fin.natAdd k j) - y.1 (Fin.natAdd k j'))

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ}

theorem sum_erase_kLoc (hψ : IsRadialMollifier ψ) {n : ℕ} (x : Fin n → Space) (i : Fin n)
    (u : Space) (hu : u = x i) :
    ∑ j ∈ Finset.univ.erase i, kLoc ψ ζ a (u - x j) = ∑ j, kLoc ψ ζ a (u - x j) :=
  Finset.sum_erase _ (by rw [hu, sub_self, kLoc_zero hψ])

theorem zetaPairForce_castAdd (hψ : IsRadialMollifier ψ) (y : PS (k + m)) (i : Fin k) :
    zetaPairForce ψ ζ a (k + m) y.1 (Fin.castAdd m i) =
      ((k + m : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
          kLoc ψ ζ a ((retProj k m y i).1 - (retProj k m y j).1) + omPair ψ ζ a i y := by
  unfold zetaPairForce omPair
  rw [← smul_add]
  congr 1
  have h1 := sum_erase_kLoc (ζ := ζ) (a := a) hψ y.1 (Fin.castAdd m i) _ rfl
  have h2 := sum_erase_kLoc (ζ := ζ) (a := a) hψ (fun j => y.1 (Fin.castAdd m j)) i
    (y.1 (Fin.castAdd m i)) rfl
  simp only [kLoc] at h1 h2 ⊢
  simp only [retProj_apply]
  rw [h1, h2, Fin.sum_univ_add]

theorem zetaPairForce_natAdd (hψ : IsRadialMollifier ψ) (y : PS (k + m)) (j : Fin m) :
    zetaPairForce ψ ζ a (k + m) y.1 (Fin.natAdd k j) = markRet ψ ζ a j y + markOm ψ ζ a j y := by
  unfold zetaPairForce markRet markOm
  rw [← smul_add]
  congr 1
  have h1 := sum_erase_kLoc (ζ := ζ) (a := a) hψ y.1 (Fin.natAdd k j) _ rfl
  have h2 := sum_erase_kLoc (ζ := ζ) (a := a) hψ (fun j => y.1 (Fin.natAdd k j)) j
    (y.1 (Fin.natAdd k j)) rfl
  simp only [kLoc] at h1 h2 ⊢
  rw [h1, h2, Fin.sum_univ_add]

theorem retProj_noiseVec_castAdd (ν : ℝ) (i : Fin k) (c : Fin 3) :
    retProj k m (noiseVec (k + m) ν (Fin.castAdd m i, c)) =
      Real.sqrt (2 * ν) • Pi.single i (velUnit1 c) := by
  funext l
  by_cases h : l = i
  · subst h; simp [noiseVec, velUnit1, Prod.smul_mk]
  · have h' : Fin.castAdd m l ≠ Fin.castAdd m i := fun e => h (Fin.castAdd_injective _ _ e)
    simp [noiseVec, h, h']

/-- The retained drift splits into transport, omitted-label pair force and clip. -/
theorem retProj_zetaAuxDrift (hψ : IsRadialMollifier ψ) (s : ℝ) (y : PS (k + m)) :
    retProj k m (zetaAuxDrift ψ ξ ζ a b E (k + m) s y) =
      retField ψ ζ a (k + m) E s (retProj k m y) +
        ∑ i, Pi.single i ((0 : Space), omPair ψ ζ a i y) +
        ∑ i, Pi.single i ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i)) := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [retProj_apply, zetaAuxDrift, zetaAuxForce, retField, zetaPairForce_castAdd hψ,
    Prod.mk_add_mk, add_zero]
  congr 1
  abel

/-- **Split generator of the marked test** (the corresponding source passage), at `s ∈ (0, T)`. -/
theorem genDrift_markedTest_split (hψ : IsRadialMollifier ψ) (hT : 0 < T) (hν : 0 ≤ ν)
    (hφ : HRS.IsC12On T univ φ) (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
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
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) := by
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  rw [genDrift_markedTest hT hν hφ hw hbw hs y, genDrift_comp_clm (retProj k m) hφ hsI y,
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

end TerminalFieldCoulomb.Hierarchy
