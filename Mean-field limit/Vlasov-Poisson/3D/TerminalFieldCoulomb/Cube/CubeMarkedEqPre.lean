import Mathlib
import TerminalFieldCoulomb.Cube.CubeMarkedDynkinSrc
import TerminalFieldCoulomb.Hierarchy.MarkedEqPre

/-!
# The cube level-`k` marked equation, before symmetrization (the corresponding source passage)

The cube analogue of `marked_eq_weak_pre` (registered).  The density `G s` of the path-weighted
law `F_N(s)` satisfies the forward equation with scalar potential `Vp = -d ∑_j c_j ∇_v u_j`
(hypothesis `hforward`, instantiated by `pathWeighted_forward_eq_concrete`).  Testing it with
`φ(Z_k) ∏_{j>k} w(s, z_j)`, where `w` has `(∂_s + L) w = S` (`IsBackwardSolSrc`) and
`∇ w = d w ∇ g` (`hcomp`, e.g. `w = e^{d(g-m)}`, `S = ν d² |∇_v g|² w`), gives the weak level-`k`
equation with the registered retained flux `preJ`, clip flux `fluxC`, pair sources `omSource
markRet`, `omSource markOm`, and two new scalar sources:

* `cubeCompSrc`: the compensator of the *retained* labels `-d ∑_{i ≤ k} ∇_v g(Z_i)·c_i` (the
  omitted labels' compensator cancels the drift `c_j · ∇_v w_j` exactly, `cube_cancel`);
* `cubeDiffSrc`: the diffusion source `∑_j S(z_j) ∏_{l ≠ j} w(z_l)` of the omitted labels
  (`(N-k) ν d² ∫ |∇u|² w H_{k+1}` after symmetrization).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {k m : ℕ}

/-- The retained-label compensator source `∫ G ∏ w · (-d ∑_{i ≤ k} ∇_v g(Z_i)·c_i)` over the
omitted labels. -/
noncomputable def cubeCompSrc (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (d : ℝ) (g : ℝ → Phase1 → ℝ) (s : ℝ) (G : PS (k + m) → ℝ)
    (w : Phase1 → ℝ) (Zk : Fin k → Phase1) : ℝ :=
  omInt k m (fun y => G y * (-d * (∏ j, w (omProj k m j y)) *
    ∑ i : Fin k, fderiv ℝ (g s) (retProj k m y i)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i)))) Zk

/-- The diffusion source `∫ G ∑_j S(z_j) ∏_{l ≠ j} w(z_l)` over the omitted labels. -/
noncomputable def cubeDiffSrc (G : PS (k + m) → ℝ) (w S : Phase1 → ℝ) (Zk : Fin k → Phase1) : ℝ :=
  omInt k m (fun y => G y * ∑ j, S (omProj k m j y) *
    ∏ l ∈ Finset.univ.erase j, w (omProj k m l y)) Zk

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w S g : ℝ → Phase1 → ℝ}

/-- **Exact cancellation** (the corresponding source passage): the drift `c_j · ∇_v w_j = d w_j c_j · ∇_v g_j` of an omitted
label cancels its scalar compensator; only the retained labels' compensator remains. -/
theorem cube_cancel {d : ℝ} {s : ℝ} {Vp : ℝ → PS (k + m) → ℝ}
    (hcomp : ∀ z e, fderiv ℝ (w s) z e = d * w s z * fderiv ℝ (g s) z e) (y : PS (k + m))
    (hVp : Vp s y = ∑ j : Fin (k + m), fderiv ℝ (g s) (y.1 j, y.2 j)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 j)) (φv : ℝ) :
    φv * ∑ j, fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) -
      d * Vp s y * (φv * ∏ j, w s (omProj k m j y)) =
    φv * (-d * (∏ j, w s (omProj k m j y)) * ∑ i : Fin k, fderiv ℝ (g s) (retProj k m y i)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))) := by
  rw [hVp, Fin.sum_univ_add]
  have h1 : ∀ j : Fin m, fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) *
          ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) =
      d * (∏ j, w s (omProj k m j y)) * fderiv ℝ (g s) (y.1 (Fin.natAdd k j), y.2 (Fin.natAdd k j))
        ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) := fun j => by
    rw [hcomp, ← Finset.mul_prod_erase Finset.univ (fun l => w s (omProj k m l y))
      (Finset.mem_univ j)]
    simp only [omProj_apply]
    ring
  simp only [h1, ← Finset.mul_sum, retProj_apply]
  ring

variable {ρ : ℝ}

/-- **The cube level-`k` marked equation in weak form, before symmetrization** (the corresponding source passage). -/
theorem cube_marked_eq_weak_pre
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν) (hT : 0 < T) {d : ℝ}
    (G Vp : ℝ → PS (k + m) → ℝ)
    (hforward : ∀ f : ℝ → PS (k + m) → ℝ, HRS.IsC12On T univ f → ∀ {C : ℝ},
      (∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C) → (∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
      (∀ t ∈ Icc 0 T, ∀ y, |genDrift T f (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) t y| ≤ C) → ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∫ z, G t z * f t z = (∫ z, G 0 z * f 0 z) +
        ∫ s in Icc 0 t, ∫ z, G s z * (genDrift T f (zetaAuxDrift ψ ξ ζ a b E (k + m))
          (noiseVec (k + m) ν) s z - d * Vp s z * f s z))
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hg : HRS.IsC12On T univ g) {Bg : ℝ} (hDgB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg)
    (hVp : ∀ s ∈ Icc 0 T, ∀ y, Vp s y = ∑ j : Fin (k + m), fderiv ℝ (g s) (y.1 j, y.2 j)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 j))
    (hφ : HRS.IsC12On T univ φ) (hφρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0)
    (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSolSrc T ν E w S)
    (hcomp : ∀ s ∈ Icc 0 T, ∀ z e, fderiv ℝ (w s) z e = d * w s z * fderiv ℝ (g s) z e)
    {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) {BS : ℝ}
    (hSB : ∀ s ∈ Icc 0 T, ∀ z, |S s z| ≤ BS) (hScont : ∀ s ∈ Icc 0 T, Continuous (S s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ Z, φ t Z * markedMarginal k m (G t) (w t) Z =
      (∫ Z, φ 0 Z * markedMarginal k m (G 0) (w 0) Z) +
        ∫ s in Icc 0 t,
          ((∫ Z, retGen T ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (G s) (w s) Z) +
            (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (preJ ψ ζ a (G s) (w s) Z i))) +
            (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxC ψ ξ a b E s (G s) (w s) Z i))) +
            (∫ Z, φ s Z * omSource (G s) (w s) (fun j y => markRet ψ ζ a j y) Z) +
            (∫ Z, φ s Z * omSource (G s) (w s) (fun j y => markOm ψ ζ a j y) Z) +
            (∫ Z, φ s Z * cubeCompSrc ψ ξ a b E d g s (G s) (w s) Z) +
            ∫ Z, φ s Z * cubeDiffSrc (G s) (w s) (S s) Z) := by
  obtain ⟨C, hf, hDf, hgen⟩ := markedTest_dynkin_bounds_src (k := k) (m := m) hψ hξ hζ ha hb hbpos
    hE hEM hT hν hφ hφρ hw hbw hwB hDwB hSB
  have key := hforward _ (isC12On_markedTest hT hφ hw) hf hDf hgen ht
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hDgB 0 ⟨le_rfl, hT.le⟩ 0)
  have hBS0 : 0 ≤ BS := (abs_nonneg _).trans (hSB 0 ⟨le_rfl, hT.le⟩ 0)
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
  have hDgc := isC12On_continuous_fderiv_slice hg hsI
  have hDgb1 : ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg := hDgB s hsI
  set R6 : PS (k + m) → ℝ := fun y => -d * Q y * ∑ i : Fin k, fderiv ℝ (g s) (retProj k m y i)
    ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i)) with hR6
  set R7 : PS (k + m) → ℝ := fun y => ∑ j, S s (omProj k m j y) *
    ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y) with hR7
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
  have hFc : ∀ i : Fin k, Continuous fun y : PS (k + m) => fderiv ℝ (g s) (retProj k m y i)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i)) := fun i =>
    isBoundedBilinearMap_apply.continuous.comp
      ((hDgc.comp ((continuous_apply i).comp (retProj k m).continuous)).prodMk
        (continuous_const.prodMk (hCc i)))
  have hFb : ∀ (i : Fin k) y, |fderiv ℝ (g s) (retProj k m y i)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))| ≤ Bg * (2 * b s) :=
    fun i y => by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hDgb1 _) ?_ (norm_nonneg _) hBg0)
      rw [Prod.norm_def, norm_zero]
      exact max_le (by linarith [hbpos s]) (hCb _ y)
  have hR6c : Continuous R6 :=
    (continuous_const.mul hQc).mul (continuous_finsetSum _ fun i _ => hFc i)
  have hR6b : ∀ y, |R6 y| ≤ |d| * B1 ^ m * (k * (Bg * (2 * b s))) := fun y => by
    simp only [R6]
    rw [abs_mul, abs_mul, abs_neg]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hQb y) (abs_nonneg _)) ?_ (abs_nonneg _)
      (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin k, Bg * (2 * b s) := Finset.sum_le_sum fun i _ => hFb i y
      _ = k * (Bg * (2 * b s)) := by simp
  have hSc : Continuous (S s) := hScont s hsI
  have hR7c : Continuous R7 :=
    continuous_finsetSum _ fun j _ =>
      (hSc.comp (omProj k m j).continuous).mul (continuous_markProd hsI hw (Finset.univ.erase j))
  have hR7b : ∀ y, |R7 y| ≤ m * (BS * B1 ^ m) := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin m, BS * B1 ^ m := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hSB s hsI _) (abs_prod_omProj_le hB1 (hw1 s hsI) _ y)
            (abs_nonneg _) hBS0
      _ = m * (BS * B1 ^ m) := by simp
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
  have hI6 := hφS hR6c hR6b
  have hI7 := hφS hR7c hR7b
  -- split and convert
  have hsplit : ∀ y, G s y * (genDrift T (markedTest k m φ w) (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) s y - d * Vp s y * markedTest k m φ w s y) =
      G s y * (Q y * retGen T ν φ ψ ζ a (k + m) E s (retProj k m y)) +
      G s y * (Q y * ∑ i, L i (retProj k m y) (omPair ψ ζ a i y)) +
      G s y * (Q y * ∑ i, L i (retProj k m y) (clipTerm ψ ξ a b E (k + m) s y.1 (Fin.castAdd m i))) +
      G s y * (φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), markRet ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y)) +
      G s y * (φ s (retProj k m y) * ∑ j, fderiv ℝ (w s) (omProj k m j y)
        ((0 : Space), markOm ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y)) +
      G s y * (φ s (retProj k m y) * R6 y) + G s y * (φ s (retProj k m y) * R7 y) := fun y => by
    rw [genDrift_markedTest_split_src hψ hT hν hφ hw hbw hsT y]
    have hc := cube_cancel (hcomp s hsI) y (hVp s hsI y) (φ s (retProj k m y))
    simp only [L, ContinuousLinearMap.comp_apply, vIn_apply, Q, R6, R7, markedTest] at hc ⊢
    linear_combination (G s y) * hc
  rw [integral_congr_ae (ae_of_all _ hsplit)]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add, integral_add]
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
  · exact ((((hI1.add hI2).add hI3).add hI4).add hI5).add hI6
  · exact hI7
  have e1 : ∫ y, G s y * (Q y * retGen T ν φ ψ ζ a (k + m) E s (retProj k m y)) =
      ∫ Z, retGen T ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (G s) (w s) Z := by
    simp only [markedMarginal_eq_omInt]
    rw [← integral_mul_mul_retProj hGs hQc hQb hRc hRb]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [Q]; ring)
  have e2 := integral_mul_sum_clm hGs hQc hQb hLc hLb hOc hOb
  have e3 := integral_mul_sum_clm hGs hQc hQb hLc hLb hCc (fun i y => hCb _ y)
  have e4 := integral_mul_mul_retProj hGs hS1c hS1b hφc hφb
  have e5 := integral_mul_mul_retProj hGs hS2c hS2b hφc hφb
  have e6 := integral_mul_mul_retProj hGs hR6c hR6b hφc hφb
  have e7 := integral_mul_mul_retProj hGs hR7c hR7b hφc hφb
  rw [e1, e2, e3, e4, e5, e6, e7]
  rfl


end TerminalFieldCoulomb.Cube
