import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedGenSplit
import TerminalFieldCoulomb.Hierarchy.ZetaForceC1

/-!
# Dynkin bounds for the marked tests (`cmp_marked_eq`, the corresponding source passage)

For a `C^{1,2}` retained test `φ` vanishing for `|Z_k| > ρ` (uniformly in `s ∈ [0, T]`) and a
bounded `C^{1,2}` mark `w` with bounded phase gradient solving the prescribed backward equation,
the marked test `f = φ ∏ w` satisfies the bounds required by Dynkin's formula on `[0, T]`:
`|f|`, `‖D_y f‖` and `|(∂_s + L_aux) f|` are bounded (`markedTest_dynkin_bounds`).  The generator
bound is proved on `(0, T)`, where the backward equation cancels the unbounded transport of the
omitted labels, and extended to the endpoints by continuity (`continuousOn_genDrift`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section CompactSupport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T ρ s : ℝ} {φ : ℝ → F → ℝ}

theorem fderiv_eq_zero_of_vanish (hρ : ∀ Z, ρ < ‖Z‖ → φ s Z = 0) {Z : F} (hZ : ρ < ‖Z‖) :
    fderiv ℝ (φ s) Z = 0 := by
  have h : φ s =ᶠ[𝓝 Z] fun _ => 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hZ)
      fun Z' hZ' => hρ Z' hZ'
  rw [h.fderiv_eq]; simp

theorem fderiv_fderiv_eq_zero_of_vanish (hρ : ∀ Z, ρ < ‖Z‖ → φ s Z = 0) {Z : F}
    (hZ : ρ < ‖Z‖) : fderiv ℝ (fderiv ℝ (φ s)) Z = 0 := by
  have h : fderiv ℝ (φ s) =ᶠ[𝓝 Z] fun _ => 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hZ)
      fun Z' hZ' => fderiv_eq_zero_of_vanish hρ hZ'
  rw [h.fderiv_eq]; simp

omit [NormedSpace ℝ F] in
theorem derivWithin_eq_zero_of_vanish (hρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0) {Z : F}
    (hZ : ρ < ‖Z‖) (hs : s ∈ Icc 0 T) :
    derivWithin (fun r => φ r Z) (Icc 0 T) s = 0 := by
  rw [derivWithin_congr (f := fun _ => (0 : ℝ)) (fun r hr => hρ r hr Z hZ) (hρ s hs Z hZ)]
  simp

/-- A compactly supported `C^{1,2}` function has bounded value, gradient, Hessian and time
derivative on `[0, T]`. -/
theorem exists_bound_of_vanish [FiniteDimensional ℝ F] (hφ : HRS.IsC12On T univ φ)
    (hρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ Z, |φ s Z| ≤ C ∧ ‖fderiv ℝ (φ s) Z‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (φ s)) Z‖ ≤ C ∧ |derivWithin (fun r => φ r Z) (Icc 0 T) s| ≤ C := by
  have hK : IsCompact (Icc 0 T ×ˢ closedBall (0 : F) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : Icc 0 T ×ˢ closedBall (0 : F) ρ ⊆ Icc 0 T ×ˢ univ :=
    prod_mono subset_rfl (subset_univ _)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hφ.cont.mono hsub)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hφ.cont_fderiv.mono hsub)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × F => fderiv ℝ (fderiv ℝ (φ p.1)) p.2) (hφ.cont_fderiv₂.mono hsub)
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (hφ.cont_deriv.mono hsub)
  refine ⟨max (max C₀ C₁) (max C₂ C₃) ⊔ 0, le_max_right _ _, fun s hs Z => ?_⟩
  by_cases hZ : ρ < ‖Z‖
  · rw [hρ s hs Z hZ, fderiv_eq_zero_of_vanish (hρ s hs) hZ,
      fderiv_fderiv_eq_zero_of_vanish (hρ s hs) hZ, derivWithin_eq_zero_of_vanish hρ hZ hs]
    have h0 : (0 : ℝ) ≤ max (max C₀ C₁) (max C₂ C₃) ⊔ 0 := le_max_right _ _
    simp only [abs_zero, norm_zero]
    exact ⟨h0, by simp [h0], (le_of_eq (norm_zero (E := F →L[ℝ] F →L[ℝ] ℝ))).trans h0, h0⟩
  · have hm : (s, Z) ∈ Icc 0 T ×ˢ closedBall (0 : F) ρ :=
      ⟨hs, by rw [mem_closedBall, dist_zero_right]; linarith⟩
    have h0 := hC₀ _ hm; have h1 := hC₁ _ hm; have h2 := hC₂ _ hm; have h3 := hC₃ _ hm
    simp only [uncurry_apply_pair, Real.norm_eq_abs] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · refine le_trans ?_ (le_max_left _ _)
      first
      | exact h0.trans (le_max_left _ _ |>.trans (le_max_left _ _))
      | exact h1.trans (le_max_right _ _ |>.trans (le_max_left _ _))
      | exact h2.trans (le_max_left _ _ |>.trans (le_max_right _ _))
      | exact h3.trans (le_max_right _ _ |>.trans (le_max_right _ _))

end CompactSupport

variable {k m : ℕ}

theorem norm_retProj_le (y : PS (k + m)) : ‖retProj k m y‖ ≤ ‖y‖ := by
  rw [retProj_eq]; exact norm_markSplit_fst_le k m y

theorem norm_omProj_le (j : Fin m) (y : PS (k + m)) : ‖omProj k m j y‖ ≤ ‖y‖ :=
  norm_labelEquiv_apply_le (k + m) y (Fin.natAdd k j)

theorem opNorm_retProj_le : ‖retProj k m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_retProj_le y

theorem opNorm_omProj_le (j : Fin m) : ‖omProj k m j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_omProj_le j y

theorem abs_prod_le_of_card_le {ι : Type*} (S : Finset ι) {g : ι → ℝ} {B : ℝ} (hB : 1 ≤ B)
    {n : ℕ} (hn : S.card ≤ n) (hg : ∀ i, |g i| ≤ B) : |∏ i ∈ S, g i| ≤ B ^ n := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ S, |g i| ≤ ∏ _i ∈ S, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hg i
    _ = B ^ S.card := Finset.prod_const _
    _ ≤ B ^ n := pow_le_pow_right₀ hB hn

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ}

theorem abs_prod_omProj_le {B : ℝ} (hB : 1 ≤ B) {s : ℝ} (hw : ∀ z, |w s z| ≤ B)
    (S : Finset (Fin m)) (y : PS (k + m)) : |∏ j ∈ S, w s (omProj k m j y)| ≤ B ^ m :=
  abs_prod_le_of_card_le S hB (by simpa using Finset.card_le_univ S) fun _ => hw _

/-- **Dynkin bounds for the marked tests** (the corresponding source passage). -/
theorem markedTest_dynkin_bounds (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hT : 0 < T) (hν : 0 ≤ ν)
    (hφ : HRS.IsC12On T univ φ) {ρ : ℝ} (hφρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0)
    (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) :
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
  set C3 := B1 ^ m * Kret + Cφ * (m * (B1 * (CF + ME) * B1 ^ m))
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
      rw [genDrift_markedTest hT hν hφ hw hbw hs y, genDrift_comp_clm (retProj k m) hφ hsI y]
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
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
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

end TerminalFieldCoulomb.Hierarchy
