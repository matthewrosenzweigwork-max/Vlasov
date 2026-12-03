import Mathlib
import TerminalFieldCoulomb.Cube.CubeMarkedGenSrc
import TerminalFieldCoulomb.Hierarchy.MarkedBounds

/-!
# Dynkin bounds for the marked tests with a sourced mark (the corresponding source passage)

`markedTest_dynkin_bounds_src` is `markedTest_dynkin_bounds` for a mark with
`(∂_s + L) w = S` and `S` bounded on `[0, T]`: the generator bound acquires the additional
summand `Cφ · m · BS · B^m`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {k m : ℕ}
variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ}

/-- **Dynkin bounds for the marked tests** (the corresponding source passage). -/
theorem markedTest_dynkin_bounds_src (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hT : 0 < T) (hν : 0 ≤ ν)
    (hφ : HRS.IsC12On T univ φ) {ρ : ℝ} (hφρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0)
    (hw : HRS.IsC12On T univ w) {S : ℝ → Phase1 → ℝ} (hbw : IsBackwardSolSrc T ν E w S) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) {BS : ℝ}
    (hSB : ∀ s ∈ Icc 0 T, ∀ z, |S s z| ≤ BS) :
    ∃ C : ℝ, (∀ t ∈ Icc 0 T, ∀ y, |markedTest k m φ w t y| ≤ C) ∧
      (∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (markedTest k m φ w t) y‖ ≤ C) ∧
      (∀ t ∈ Icc 0 T, ∀ y,
        |genDrift T (markedTest k m φ w) (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
          t y| ≤ C) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_of_vanish hφ hφρ
  set B1 := max B 1 with hB1
  have hB1 : 1 ≤ B1 := le_max_right _ _
  have hB10 : 0 ≤ B1 := zero_le_one.trans hB1
  have hw1 : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B1 := fun s hs z => (hwB s hs z).trans (le_max_left _ _)
  have hDw1 : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B1 := fun s hs z =>
    (hDwB s hs z).trans (le_max_left _ _)
  have hP : ∀ s ∈ Icc 0 T, ∀ (S : Finset (Fin m)) (y : PS (k + m)),
      |∏ j ∈ S, w s (omProj k m j y)| ≤ B1 ^ m := fun s hs S y =>
    abs_prod_omProj_le hB1 (hw1 s hs) S y
  have hPm0 : 0 ≤ B1 ^ m := pow_nonneg hB10 m
  -- the force bound
  obtain ⟨CK, hCK0, hCK⟩ := exists_bound_zetaAuxForce hψ hξ
  obtain ⟨Bb, hBb⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    hb.continuousOn
  set CF := CK * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) + ME + 2 * Bb with hCF
  have hME0 : 0 ≤ ME := (norm_nonneg _).trans (hEM 0 0)
  have hF : ∀ s ∈ Icc 0 T, ∀ (x : Cfg (k + m)) i, ‖zetaAuxForce ψ ξ ζ a b E (k + m) s x i‖ ≤ CF := by
    intro s hs x i
    refine (hCK ζ a hζ ha b E ME hEM (k + m) s (hbpos s) x i).trans ?_
    have := hBb s hs
    rw [Real.norm_eq_abs, abs_of_pos (hbpos s)] at this
    rw [hCF]; linarith
  have hBb0 : 0 ≤ Bb := (norm_nonneg _).trans (hBb 0 ⟨le_rfl, hT.le⟩)
  have hCF0 : 0 ≤ CF := by rw [hCF]; positivity
  set Sσ := ∑ ik : Fin (k + m) × Fin 3, ‖noiseVec (k + m) ν ik‖ ^ 2 with hSσ
  have hSσ0 : 0 ≤ Sσ := Finset.sum_nonneg fun _ _ => by positivity
  set Kret := Cφ + Cφ * (|ρ| + CF) + Cφ * Sσ with hKret
  set C1 := Cφ * B1 ^ m
  set C2 := Cφ * (m * (B1 ^ m * B1)) + B1 ^ m * Cφ
  have hBS0 : 0 ≤ BS := (abs_nonneg _).trans (hSB 0 ⟨le_rfl, hT.le⟩ 0)
  set C3 := B1 ^ m * Kret + Cφ * (m * (B1 * (CF + ME) * B1 ^ m)) + Cφ * (m * (BS * B1 ^ m))
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hKret0 : 0 ≤ Kret := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨C1 + C2 + C3, ?_, ?_, ?_⟩
  · -- the value
    intro t ht y
    refine le_trans ?_ (show C1 ≤ C1 + C2 + C3 by linarith)
    unfold markedTest
    rw [abs_mul]
    exact mul_le_mul (hCφ t ht _).1 (hP t ht _ y) (abs_nonneg _) hCφ0
  · -- the gradient
    intro t ht y
    refine le_trans ?_ (show C2 ≤ C1 + C2 + C3 by linarith)
    unfold markedTest
    rw [isC12On_fderiv_mul_eq (isC12On_comp_clm (retProj k m) hφ) (isC12On_markProd hT hw) ht y,
      isC12On_fderiv_comp_clm_eq (retProj k m) hφ ht y]
    have hprod := HasFDerivAt.finsetProd (u := Finset.univ) (x := y)
      (g := fun j y => w t (omProj k m j y))
      (g' := fun j => (fderiv ℝ (w t) (omProj k m j y)).comp (omProj k m j))
      fun j _ => (hw.hasFDerivAt t ht _ trivial).comp y (omProj k m j).hasFDerivAt
    rw [hprod.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hCφ t ht _).1 ?_ (norm_nonneg _) hCφ0
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖(∏ l ∈ Finset.univ.erase j, w t (omProj k m l y)) •
            (fderiv ℝ (w t) (omProj k m j y)).comp (omProj k m j)‖
          ≤ ∑ _j : Fin m, B1 ^ m * B1 := Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul (hP t ht _ y) ?_ (norm_nonneg _) hPm0
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            calc _ ≤ B1 * 1 := mul_le_mul (hDw1 t ht _) (opNorm_omProj_le j) (norm_nonneg _) hB10
              _ = B1 := mul_one _
        _ = m * (B1 ^ m * B1) := by simp
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hP t ht _ y) ?_ (norm_nonneg _) hPm0
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ Cφ * 1 := mul_le_mul (hCφ t ht _).2.1 opNorm_retProj_le (norm_nonneg _) hCφ0
        _ = Cφ := mul_one _
  · -- the generator: first on `(0, T)`, then by continuity
    have hIoo : ∀ s ∈ Ioo 0 T, ∀ y,
        |genDrift T (markedTest k m φ w) (zetaAuxDrift ψ ξ ζ a b E (k + m))
          (noiseVec (k + m) ν) s y| ≤ C3 := by
      intro s hs y
      have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      rw [genDrift_markedTest_src hT hν hφ hw hbw hs y, genDrift_comp_clm (retProj k m) hφ hsI y]
      set Z := retProj k m y with hZ
      have hret : |derivWithin (fun r => φ r Z) (Icc 0 T) s +
          fderiv ℝ (φ s) Z (retProj k m (zetaAuxDrift ψ ξ ζ a b E (k + m) s y)) +
          (1 / 2) * ∑ ik : Fin (k + m) × Fin 3, fderiv ℝ (fderiv ℝ (φ s)) Z
            (retProj k m (noiseVec (k + m) ν ik)) (retProj k m (noiseVec (k + m) ν ik))| ≤ Kret := by
        by_cases hZρ : ρ < ‖Z‖
        · rw [derivWithin_eq_zero_of_vanish hφρ hZρ hsI, fderiv_eq_zero_of_vanish (hφρ s hsI) hZρ,
            fderiv_fderiv_eq_zero_of_vanish (hφρ s hsI) hZρ]
          simp only [zero_apply, Finset.sum_const_zero, mul_zero, add_zero,
            abs_zero]
          exact hKret0
        have hZρ' : ‖Z‖ ≤ |ρ| := (not_lt.1 hZρ).trans (le_abs_self ρ)
        obtain ⟨h0, h1, h2, h3⟩ := hCφ s hsI Z
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans (add_le_add h3 ?_)) ?_
        · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 ?_ (norm_nonneg _) hCφ0)
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
          simp only [retProj_apply, zetaAuxDrift, Prod.norm_def]
          refine max_le ?_ ((hF s hsI _ _).trans (by linarith [abs_nonneg ρ]))
          have : ‖y.2 (Fin.castAdd m i)‖ ≤ ‖Z i‖ := by
            rw [hZ, retProj_apply, Prod.norm_def]; exact le_max_right _ _
          linarith [norm_le_pi_norm Z i]
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hs2 : |∑ ik : Fin (k + m) × Fin 3, fderiv ℝ (fderiv ℝ (φ s)) Z
              (retProj k m (noiseVec (k + m) ν ik)) (retProj k m (noiseVec (k + m) ν ik))| ≤
              Cφ * Sσ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [hSσ, Finset.mul_sum]
            refine Finset.sum_le_sum fun ik _ => ?_
            have hv := norm_retProj_le (noiseVec (k + m) ν ik)
            rw [← Real.norm_eq_abs]
            calc _ ≤ ‖fderiv ℝ (fderiv ℝ (φ s)) Z (retProj k m (noiseVec (k + m) ν ik))‖ *
                  ‖retProj k m (noiseVec (k + m) ν ik)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ (φ s)) Z‖ * ‖retProj k m (noiseVec (k + m) ν ik)‖) *
                  ‖retProj k m (noiseVec (k + m) ν ik)‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (Cφ * ‖noiseVec (k + m) ν ik‖) * ‖noiseVec (k + m) ν ik‖ := by gcongr
              _ = Cφ * ‖noiseVec (k + m) ν ik‖ ^ 2 := by ring
          nlinarith [abs_nonneg (∑ ik : Fin (k + m) × Fin 3, fderiv ℝ (fderiv ℝ (φ s)) Z
              (retProj k m (noiseVec (k + m) ν ik)) (retProj k m (noiseVec (k + m) ν ik))),
            mul_nonneg hCφ0 hSσ0]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul]; exact mul_le_mul (hP s hsI _ y) hret (abs_nonneg _) hPm0
      · rw [abs_mul]
        refine mul_le_mul (hCφ s hsI Z).1 ?_ (abs_nonneg _) hCφ0
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _j : Fin m, B1 * (CF + ME) * B1 ^ m := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              refine mul_le_mul ?_ (hP s hsI _ y) (abs_nonneg _) (by positivity)
              rw [← Real.norm_eq_abs]
              refine (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (hDw1 s hsI _) ?_ (norm_nonneg _) hB10)
              have he : zetaPairForce ψ ζ a (k + m) y.1 (Fin.natAdd k j) +
                  clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j) =
                  zetaAuxForce ψ ξ ζ a b E (k + m) s y.1 (Fin.natAdd k j) -
                    E s (y.1 (Fin.natAdd k j)) := by
                simp only [zetaAuxForce]; abel
              rw [Prod.norm_def, norm_zero, he]
              refine max_le (by positivity) ((norm_sub_le _ _).trans
                (add_le_add (hF s hsI _ _) (hEM _ _)))
          _ = m * (B1 * (CF + ME) * B1 ^ m) := by simp
      · rw [abs_mul]
        refine mul_le_mul (hCφ s hsI Z).1 ?_ (abs_nonneg _) hCφ0
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _j : Fin m, BS * B1 ^ m := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul (hSB s hsI _) (hP s hsI _ y) (abs_nonneg _) hBS0
          _ = m * (BS * B1 ^ m) := by simp
    intro t ht y
    refine le_trans ?_ (show C3 ≤ C1 + C2 + C3 by linarith)
    have hcl : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hT.ne
    have hcont : ContinuousOn (fun s => |genDrift T (markedTest k m φ w)
        (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) s y|) (closure (Ioo 0 T)) := by
      rw [hcl]
      refine ((continuousOn_genDrift (isC12On_markedTest hT hφ hw)
        (continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos hE (k + m)) _).comp
        (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, trivial⟩).abs
    exact le_on_closure (fun s hs => hIoo s hs y) hcont continuousOn_const (hcl ▸ ht)

end TerminalFieldCoulomb.Cube
