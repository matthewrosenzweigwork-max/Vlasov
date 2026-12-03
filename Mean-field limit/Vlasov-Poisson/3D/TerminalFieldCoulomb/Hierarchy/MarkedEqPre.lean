import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedPieces
import TerminalFieldCoulomb.Hierarchy.AuxForwardEq

/-!
# The marked equation, before symmetrization (`cmp_marked_eq`, the corresponding source passage)

Testing the forward equation of a density `G` of the ζ-regularized auxiliary system
(`zetaAux_forward_eq`) with the marked test `φ(s, Z_k) ∏_j w(s, z_{k+j})` (Dynkin bounds:
`markedTest_dynkin_bounds`; generator: `genDrift_markedTest_split`) gives, for every compactly
supported `C^{1,2}` retained test `φ` and `t ∈ [0, T]` (`marked_eq_weak_pre`),

  `∫ φ(t) H_k(t) = ∫ φ(0) H_k(0) + ∫_0^t [∫ H_k (∂_s + 𝓛_k + ν Δ_V) φ
      + ∑ᵢ ∫ ∇_{vᵢ}φ · (J̃ᵢ + Cᵢ) + ∫ φ (S̃₁ + S̃₂ + S₃)] ds`,

the weak form of eq:markedeq, where the fluxes and sources are still written as sums over the
omitted labels integrated over them (`omInt`):

* `preJ i = ∫ G ∏ w · N⁻¹ ∑_j K_L(xᵢ − y_j)`, `fluxC i = ∫ G ∏ w · cᵢ` (the corresponding source passage: "`C_i` is
  eq:marked with `cᵢ` inserted in the integrand");
* `omSource X = ∫ G ∑_j ∇_u w(z_j) · X_j ∏_{l ≠ j} w(z_l)` with `X = markRet` (`S̃₁`),
  `markOm` (`S̃₂`), and the clip of the omitted labels (`S₃`).

`MarkedEq` rewrites `J̃ᵢ, S̃₁, S̃₂` by symmetry among the omitted labels.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ}

/-- Pre-symmetrization flux `∫ G ∏ w · omPair i` over the omitted labels. -/
noncomputable def preJ (ψ : Space → ℝ) (ζ a : ℝ) (G : PS (k + m) → ℝ) (w : Phase1 → ℝ)
    (Zk : Fin k → Phase1) (i : Fin k) : Space :=
  omInt k m (fun y => (G y * ∏ j, w (omProj k m j y)) • omPair ψ ζ a i y) Zk

/-- The clip flux `Cᵢ`: eq:marked with `cᵢ` inserted in the integrand (the corresponding source passage). -/
noncomputable def fluxC (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space)
    (s : ℝ) (G : PS (k + m) → ℝ) (w : Phase1 → ℝ) (Zk : Fin k → Phase1) (i : Fin k) : Space :=
  omInt k m (fun y => (G y * ∏ j, w (omProj k m j y)) •
    clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i)) Zk

/-- Omitted-label source `∫ G ∑_j ∇_u w(z_j) · X_j ∏_{l ≠ j} w(z_l)` over the omitted labels. -/
noncomputable def omSource (G : PS (k + m) → ℝ) (w : Phase1 → ℝ)
    (X : Fin m → PS (k + m) → Space) (Zk : Fin k → Phase1) : ℝ :=
  omInt k m (fun y => G y * ∑ j, fderiv ℝ w (omProj k m j y) ((0 : Space), X j y) *
    ∏ l ∈ Finset.univ.erase j, w (omProj k m l y)) Zk

theorem norm_vIn_apply (i : Fin k) (X : Space) : ‖vIn i X‖ = ‖X‖ := by
  rw [vIn_apply, Pi.norm_single, Prod.norm_def, norm_zero]
  exact max_eq_right (norm_nonneg _)

theorem integrable_G_mul {N : ℕ} {G R : PS N → ℝ} (hG : Integrable G) (hR : Continuous R) {c : ℝ}
    (hRc : ∀ y, |R y| ≤ c) : Integrable fun y => G y * R y :=
  (hG.mul_bdd hR.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hRc y))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ}

/-- **The marked equation in weak form, before symmetrization** (eq:markedeq, the corresponding source passage). -/
theorem marked_eq_weak_pre [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν) {Y₀ : Ω → PS (k + m)}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    (hT : 0 < T) (G : ℝ → PS (k + m) → ℝ)
    (hG : ∀ s ∈ Icc 0 T, ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z)
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hφ : HRS.IsC12On T univ φ) {ρ : ℝ} (hφρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0)
    (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ Z, φ t Z * markedMarginal k m (G t) (w t) Z =
      (∫ Z, φ 0 Z * markedMarginal k m (G 0) (w 0) Z) +
        ∫ s in Icc 0 t,
          ((∫ Z, retGen T ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (G s) (w s) Z) +
            (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (preJ ψ ζ a (G s) (w s) Z i))) +
            (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxC ψ ξ a b E s (G s) (w s) Z i))) +
            (∫ Z, φ s Z * omSource (G s) (w s) (fun j y => markRet ψ ζ a j y) Z) +
            (∫ Z, φ s Z * omSource (G s) (w s) (fun j y => markOm ψ ζ a j y) Z) +
            ∫ Z, φ s Z * omSource (G s) (w s)
              (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z) := by
  obtain ⟨C, hf, hDf, hgen⟩ := markedTest_dynkin_bounds (k := k) (m := m) hψ hξ hζ ha hb hbpos hE
    hEM hT hν hφ hφρ hw hbw hwB hDwB
  have key := zetaAux_forward_eq hW hψ hξ hζ ha hb hbpos hE hY₀ hY hT.le G hG
    (isC12On_markedTest hT hφ hw) hf hDf hgen ht
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_of_vanish hφ hφρ
  set B1 := max B 1
  have hB1 : 1 ≤ B1 := le_max_right _ _
  have hw1 : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B1 := fun s hs z => (hwB s hs z).trans (le_max_left _ _)
  have hDw1 : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B1 := fun s hs z =>
    (hDwB s hs z).trans (le_max_left _ _)
  -- value pairing
  have hval : ∀ s ∈ Icc 0 T, ∫ z, G s z * markedTest k m φ w s z =
      ∫ Z, φ s Z * markedMarginal k m (G s) (w s) Z := fun s hs => by
    have := integral_mul_mul_retProj (hGi s hs) (continuous_markProd hs hw Finset.univ)
      (abs_prod_omProj_le hB1 (hw1 s hs) Finset.univ) (isC12On_continuous_slice hφ hs)
      (fun Z => (hCφ s hs Z).1)
    simp only [markedMarginal_eq_omInt]
    rw [← this]
    rfl
  rw [hval t ht, hval 0 ⟨le_rfl, hT.le⟩] at key
  rw [key]
  congr 1
  rw [integral_Icc_eq_integral_Ioo (x := (0 : ℝ)) (y := t),
    integral_Icc_eq_integral_Ioo (x := (0 : ℝ)) (y := t)]
  refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := t)) fun s hs => ?_
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hsT
  -- the pieces
  set Q : PS (k + m) → ℝ := fun y => ∏ j, w s (omProj k m j y) with hQ
  have hQc : Continuous Q := continuous_markProd hsI hw Finset.univ
  have hQb : ∀ y, |Q y| ≤ B1 ^ m := abs_prod_omProj_le hB1 (hw1 s hsI) Finset.univ
  obtain ⟨hRc, cR, hRb⟩ := retGen_cont_bound (ν := ν) hψ hζ ha hE (k + m) hφ hφρ hsI
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_kLoc hψ hζ ha
  set L : Fin k → (Fin k → Phase1) → Space →L[ℝ] ℝ := fun i Z => (fderiv ℝ (φ s) Z).comp (vIn i)
  have hLc : ∀ i, Continuous (L i) := fun i =>
    (ContinuousLinearMap.compL ℝ Space (Fin k → Phase1) ℝ).flip (vIn i) |>.continuous.comp
      (isC12On_continuous_fderiv_slice hφ hsI)
  have hLb : ∀ i Z, ‖L i Z‖ ≤ Cφ := fun i Z =>
    ContinuousLinearMap.opNorm_le_bound _ hCφ0 fun X => by
      simp only [L, ContinuousLinearMap.comp_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_vIn_apply]
      exact mul_le_mul_of_nonneg_right (hCφ s hsI Z).2.1 (norm_nonneg _)
  have hOc : ∀ i : Fin k, Continuous (omPair (m := m) ψ ζ a i) := continuous_omPair hψ hζ ha
  have hOb : ∀ (i : Fin k) y, ‖omPair (m := m) ψ ζ a i y‖ ≤ |((k + m : ℕ) : ℝ)⁻¹| * (m * Kb) :=
    fun i y => by
      have := norm_smul_sum_kLoc_le hKb (((k + m : ℕ) : ℝ)⁻¹) (Finset.univ : Finset (Fin m))
        (fun j => y.1 (Fin.castAdd m i) - y.1 (Fin.natAdd k j))
      simpa [omPair] using this
  have hCc : ∀ i : Fin k, Continuous fun y : PS (k + m) =>
      clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i) := fun i =>
    continuous_clipTerm_slice hξ hψ ha hb hbpos hE s _
  have hCb : ∀ (i : Fin (k + m)) (y : PS (k + m)),
      ‖clipTerm ψ ξ a b E (k + m) s y.1 i‖ ≤ 2 * b s := fun i y =>
    norm_clipTerm_le hξ (hbpos s) E a (k + m) y.1 i
  have hMRb : ∀ (j : Fin m) (y : PS (k + m)), ‖markRet (k := k) ψ ζ a j y‖ ≤
      |((k + m : ℕ) : ℝ)⁻¹| * (k * Kb) := fun j y => by
    have := norm_smul_sum_kLoc_le hKb (((k + m : ℕ) : ℝ)⁻¹) (Finset.univ : Finset (Fin k))
      (fun i => y.1 (Fin.natAdd k j) - y.1 (Fin.castAdd m i))
    simpa [markRet] using this
  have hMOb : ∀ (j : Fin m) (y : PS (k + m)), ‖markOm (k := k) ψ ζ a j y‖ ≤
      |((k + m : ℕ) : ℝ)⁻¹| * (m * Kb) := fun j y => by
    have := norm_smul_sum_kLoc_le hKb (((k + m : ℕ) : ℝ)⁻¹) (Finset.univ.erase j)
      (fun j' => y.1 (Fin.natAdd k j) - y.1 (Fin.natAdd k j'))
    refine le_trans (by unfold markOm; exact this) ?_
    gcongr
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  obtain ⟨hS1c, hS1b⟩ := omSum_cont_bound hsI hw hB1 (hw1 s hsI) (hDw1 s hsI)
    (fun j => continuous_markRet hψ hζ ha j) hMRb
  obtain ⟨hS2c, hS2b⟩ := omSum_cont_bound hsI hw hB1 (hw1 s hsI) (hDw1 s hsI)
    (fun j => continuous_markOm hψ hζ ha j) hMOb
  obtain ⟨hS3c, hS3b⟩ := omSum_cont_bound hsI hw hB1 (hw1 s hsI) (hDw1 s hsI)
    (fun j => continuous_clipTerm_slice hξ hψ ha hb hbpos hE s (Fin.natAdd k j))
    (fun j y => hCb _ y)
  have hφc := isC12On_continuous_slice hφ hsI
  have hφb : ∀ Z, |φ s Z| ≤ Cφ := fun Z => (hCφ s hsI Z).1
  have hGs := hGi s hsI
  -- integrability of the six pieces
  have hsumL : ∀ {X : Fin k → PS (k + m) → Space}, (∀ i, Continuous (X i)) → ∀ {cX : ℝ},
      (∀ i y, ‖X i y‖ ≤ cX) → Integrable fun y =>
        G s y * (Q y * ∑ i, L i (retProj k m y) (X i y)) := fun {X} hX {cX} hXb => by
    refine integrable_G_mul hGs (hQc.mul (continuous_finsetSum _ fun i _ =>
      isBoundedBilinearMap_apply.continuous.comp (((hLc i).comp (retProj k m).continuous).prodMk
        (hX i)))) (c := B1 ^ m * (k * (Cφ * cX))) fun y => ?_
    rw [abs_mul]
    refine mul_le_mul (hQb y) ?_ (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin k, Cφ * cX := Finset.sum_le_sum fun i _ => by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hLb i _) (hXb i y) (norm_nonneg _) hCφ0)
      _ = k * (Cφ * cX) := by simp
  have hI1 := integrable_G_mul (R := fun y => Q y * retGen T ν φ ψ ζ a (k + m) E s (retProj k m y))
    hGs (hQc.mul (hRc.comp (retProj k m).continuous))
    (c := B1 ^ m * cR) fun y => by
      rw [abs_mul]; exact mul_le_mul (hQb y) (hRb _) (abs_nonneg _) (by positivity)
  have hI2 := hsumL hOc hOb
  have hI3 := hsumL hCc (fun i y => hCb _ y)
  have hφS : ∀ {R : PS (k + m) → ℝ}, Continuous R → ∀ {c : ℝ}, (∀ y, |R y| ≤ c) →
      Integrable fun y => G s y * (φ s (retProj k m y) * R y) := fun {R} hR {c} hc =>
    integrable_G_mul (R := fun y => φ s (retProj k m y) * R y) hGs
      ((hφc.comp (retProj k m).continuous).mul hR) (c := Cφ * c) fun y => by
      rw [abs_mul]; exact mul_le_mul (hφb _) (hc y) (abs_nonneg _) hCφ0
  have hI4 := hφS hS1c hS1b
  have hI5 := hφS hS2c hS2b
  have hI6 := hφS hS3c hS3b
  -- split and convert
  have hsplit : ∀ y, G s y * genDrift T (markedTest k m φ w) (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) s y =
      G s y * (Q y * retGen T ν φ ψ ζ a (k + m) E s (retProj k m y)) +
      G s y * (Q y * ∑ i, L i (retProj k m y) (omPair ψ ζ a i y)) +
      G s y * (Q y * ∑ i, L i (retProj k m y) (clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))) +
      G s y * (φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), markRet ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y)) +
      G s y * (φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), markOm ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y)) +
      G s y * (φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y)) := fun y => by
    rw [genDrift_markedTest_split hψ hT hν hφ hw hbw hsT y]
    simp only [L, ContinuousLinearMap.comp_apply, vIn_apply, Q]
    ring
  rw [integral_congr_ae (ae_of_all _ hsplit)]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add]
  rotate_left
  · exact hI1
  · exact hI2
  · exact hI1.add hI2
  · exact hI3
  · exact (hI1.add hI2).add hI3
  · exact hI4
  · exact ((hI1.add hI2).add hI3).add hI4
  · exact hI5
  · exact (((hI1.add hI2).add hI3).add hI4).add hI5
  · exact hI6
  have e1 : ∫ y, G s y * (Q y * retGen T ν φ ψ ζ a (k + m) E s (retProj k m y)) =
      ∫ Z, retGen T ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (G s) (w s) Z := by
    simp only [markedMarginal_eq_omInt]
    rw [← integral_mul_mul_retProj hGs hQc hQb hRc hRb]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [Q]; ring)
  have e2 := integral_mul_sum_clm hGs hQc hQb hLc hLb hOc hOb
  have e3 := integral_mul_sum_clm hGs hQc hQb hLc hLb hCc (fun i y => hCb _ y)
  have e4 := integral_mul_mul_retProj hGs hS1c hS1b hφc hφb
  have e5 := integral_mul_mul_retProj hGs hS2c hS2b hφc hφb
  have e6 := integral_mul_mul_retProj hGs hS3c hS3b hφc hφb
  rw [e1, e2, e3, e4, e5, e6]
  rfl

end TerminalFieldCoulomb.Hierarchy
