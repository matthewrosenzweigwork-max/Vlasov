module

public import KineticRiesz.Impl.LaneW.IsoVarFormula
public import KineticRiesz.Impl.LaneG.FailFiv5LowerSplit

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] L3c: the isolated readout has a lower bound in the observed block (lane W)

`isoALower_holds : ChartLowerSplit.IsoALowerP d` for every `d`, against the def `IsoALowerP` of F's staged module
`FailFiv5LowerSplit` (byte-copied from `Workers/F/shared/CHART_LOWER_SPLIT.lean.txt`, sha 16527d73).

From the explicit isolated variation (`fderiv_gz_apply`, lane W's `IsoVarFormula`): the observed block of the readout at time `s` is
`(C₀ + s P₀, P₀)` for the centre of group `0`, `(C_{j+1} + s P_{j+1}, P_{j+1})` for the singles, and `D_w y'(s) ζ_w` for the pair-0 half
velocity difference. With `|s| ≤ 1` one has `‖(C, P)‖ ≤ 2 ‖(C + s P, P)‖` (`norm_pair_le`), and `‖ζ_w‖ ≤ 2 ‖D_w y'(s) ζ_w‖` is the hypothesis, so
`‖ζ‖ ≤ 2 ‖X‖ ≤ 4 ‖X‖` when `ζ.2.2 = 0`. (The left inverse of norm `≤ 4` follows from F's staged `exists_leftInv_of_lower`.)
UNCONDITIONAL; no extra hypotheses. Author W.
-/

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

namespace KineticRiesz.Impl.LaneW

variable {d : ℕ}

theorem norm_pair_le {C P : Pos d} {s : ℝ} (hs : |s| ≤ 1) : ‖(C, P)‖ ≤ 2 * ‖(C + s • P, P)‖ := by
  have hN : 0 ≤ ‖(C + s • P, P)‖ := norm_nonneg _
  have hP : ‖P‖ ≤ ‖(C + s • P, P)‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have hCs : ‖C + s • P‖ ≤ ‖(C + s • P, P)‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have hsP : ‖s • P‖ ≤ ‖(C + s • P, P)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖P‖ ≤ 1 * ‖P‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact hP
  have hC : ‖C‖ ≤ 2 * ‖(C + s • P, P)‖ := by
    calc ‖C‖ = ‖(C + s • P) - s • P‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖C + s • P‖ + ‖s • P‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Prod.norm_def]
  exact max_le hC (by linarith)

/-- **L3c** -/
theorem isoALower_holds (d : ℕ) : ChartLowerSplit.IsoALowerP d := by
  unfold ChartLowerSplit.IsoALowerP
  intro lam n k hkn hk l hl σ ρ pr pat z hb hw hne s hs hDW ζ hζ
  have h0 : 0 < k - 1 := by omega
  have hn : 0 < n := by omega
  have hneg1 : (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') s 1).1) =
      fun w' => -(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') s 0).1 := rfl
  have hneg2 : (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') s 1).2) =
      fun w' => -(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') s 0).2 := rfl
  have e0 := fderiv_gz_apply lam l σ ρ pr hb hw hne s ζ 0 ⟨0, hn⟩
  have e1 := fderiv_gz_apply lam l σ ρ pr hb hw hne s ζ 1 ⟨0, hn⟩
  rw [hneg1, hneg2, fderiv_fun_neg, fderiv_fun_neg] at e1
  simp only [h0, ↓reduceDIte, ↓reduceIte, neg_apply] at e0 e1
  have hsingle : ∀ (j : Fin (k - 2)) (a : Fin 2),
      fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
        (finProdFinEquiv (a, (⟨j.val + 1, by omega⟩ : Fin n))) =
      ((ζ.1 ⟨j.val + 1, by omega⟩).1 + s • (ζ.1 ⟨j.val + 1, by omega⟩).2, (ζ.1 ⟨j.val + 1, by omega⟩).2) := by
    intro j a
    rw [fderiv_gz_apply lam l σ ρ pr hb hw hne s ζ a ⟨j.val + 1, by omega⟩]
    have hj : j.val + 1 < k - 1 := by omega
    simp [hj]
  set Dv := fderiv ℝ (fun w' : Pos d =>
    (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') s 0).2) z.2.1 ζ.2.1 with hDv
  have key : ∀ X : (Pos d × Pos d) × (Fin (k - 2) → Pos d × Pos d) × Pos d,
      X.1 = ((ζ.1 ⟨0, h0⟩).1 + s • (ζ.1 ⟨0, h0⟩).2, (ζ.1 ⟨0, h0⟩).2) → X.2.2 = Dv →
      (∀ j : Fin (k - 2), X.2.1 j = ((ζ.1 ⟨j.val + 1, by omega⟩).1 + s • (ζ.1 ⟨j.val + 1, by omega⟩).2,
        (ζ.1 ⟨j.val + 1, by omega⟩).2)) → ‖ζ‖ ≤ 4 * ‖X‖ := by
    intro X h1 h3 h2
    have hM : 0 ≤ ‖X‖ := norm_nonneg _
    have hX1n : ‖((ζ.1 ⟨0, h0⟩).1 + s • (ζ.1 ⟨0, h0⟩).2, (ζ.1 ⟨0, h0⟩).2)‖ ≤ ‖X‖ := by
      rw [← h1]; exact norm_fst_le X
    have hX3n : ‖Dv‖ ≤ ‖X‖ := by
      rw [← h3]; exact (norm_snd_le X.2).trans (norm_snd_le X)
    have hX2n : ∀ j, ‖X.2.1 j‖ ≤ ‖X‖ := fun j =>
      (norm_le_pi_norm X.2.1 j).trans ((norm_fst_le X.2).trans (norm_snd_le X))
    have hw' : ‖ζ.2.1‖ ≤ 2 * ‖X‖ := (hDW ζ.2.1).trans (by linarith [hX3n])
    have h1' : ‖ζ.1‖ ≤ 2 * ‖X‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, h0⟩ := Fin.ext hi
        subst hi'
        exact (norm_pair_le (C := (ζ.1 ⟨0, h0⟩).1) (P := (ζ.1 ⟨0, h0⟩).2) hs).trans (by linarith [hX1n])
      · have hj : i.val - 1 < k - 2 := by omega
        have hij : (⟨(⟨i.val - 1, hj⟩ : Fin (k - 2)).val + 1, by omega⟩ : Fin (k - 1)) = i :=
          Fin.ext (by simp only; omega)
        have h2j := h2 ⟨i.val - 1, hj⟩
        simp only [hij] at h2j
        refine (norm_pair_le (C := (ζ.1 i).1) (P := (ζ.1 i).2) hs).trans ?_
        rw [← h2j]
        linarith [hX2n ⟨i.val - 1, hj⟩]
    rw [Prod.norm_def, Prod.norm_def, hζ, norm_zero]
    refine max_le ?_ (max_le ?_ (by positivity)) <;> linarith
  refine key _ ?_ ?_ (fun j => ?_)
  · show ((1 / 2 : ℝ) • _, (1 / 2 : ℝ) • _) = _
    rw [e0, e1]
    refine Prod.ext ?_ ?_
    · simp only
      module
    · simp only
      module
  · show (1 / 2 : ℝ) • _ = Dv
    rw [e0, e1]
    simp only
    module
  · exact hsingle j (pat j)

end KineticRiesz.Impl.LaneW
