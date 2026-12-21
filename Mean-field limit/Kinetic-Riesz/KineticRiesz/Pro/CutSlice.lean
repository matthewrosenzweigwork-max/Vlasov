module
public import KineticRiesz.Pro.CutControl
public import KineticRiesz.Pro.CutMass
public import KineticRiesz.Impl.LaneE.C4PlaneDist
public import KineticRiesz.Impl.LaneA.LemEstAngMom
public import KineticRiesz.Impl.LaneE.C4Life

/-! Bootstrap on the actual solutions, manuscript lines 5360–5376. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set
open LaneA.LemEst
open scoped NNReal ENNReal
variable {d q : ℕ}

noncomputable def cutErr (d q : ℕ) (s m R M₀ M₁ ε C b1 : ℝ) : ℝ :=
  (fieldRhoConst d s R * (M₀ * (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2)))) +
    |m⁻¹ - 1| * (fieldC1Const d s R * M₀)) +
  (fieldRhoConst d s R * ((1 * (M₁ * (C * C)) + M₀ * (b1 * (C * C))) *
    (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2)))) +
    |m⁻¹ - 1| * (fieldC1Const d s R * (1 * (M₁ * (C * C)) + M₀ * (b1 * (C * C)))))

theorem phase_add_one {E G : Pos d → Pos d} {K : ℝ≥0} {W : ℝ}
    (hV : LipschitzWith K (fun z : Phase d => (z.2, E z.1)))
    (hw : 0 ≤ W) (hw1 : W ≤ 1)
    (hG : ∀ x y, ‖(G x - E x) - (G y - E y)‖ ≤ W * ‖x - y‖) :
    LipschitzWith (K + 1) (fun z : Phase d => (z.2, G z.1)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  have u := hV.dist_le_mul z w
  simp only [dist_eq_norm] at u
  have v := (phaseField_diff_lip hw hG z w).trans (mul_le_of_le_one_left (norm_nonneg _) hw1)
  exact (le_trans (le_of_eq (congrArg norm (show ((z.2, G z.1) : Phase d) - (w.2, G w.1) =
    ((z.2, E z.1) - (w.2, E w.1)) +
      (((z.2, G z.1) - (z.2, E z.1)) - ((w.2, G w.1) - (w.2, E w.1))) by abel)))
    ((norm_add_le _ _).trans (add_le_add u v)))

theorem cut_initial {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (hq : 2 * q ≤ d)
    {F B : Phase d → ℝ} {m : ℝ} (hF : ContDiff ℝ 1 F) (hB : ContDiff ℝ 1 B)
    {b1 ε C R M₀ M₁ M₂ : ℝ} (hε : 0 ≤ ε) (hC : 1 ≤ C) (hR : 0 ≤ R) (hM₂ : 0 ≤ M₂)
    (hB01 : ∀ z, 0 ≤ B z ∧ B z ≤ 1) (hb1 : ∀ z, ‖fderiv ℝ B z‖ ≤ b1)
    (hBsupp : ∀ w, 1 - B w ≠ 0 → ∃ k : Fin q, ‖pvec hq k w.1‖ ≤ ε ∧ ‖pvec hq k w.2‖ ≤ ε)
    (hf0 : ∀ z, |F z| ≤ M₀) (hf1 : ∀ z, ‖fderiv ℝ F z‖ ≤ M₁)
    (hf2 : ∀ p p', ‖fderiv ℝ F p - fderiv ℝ F p'‖ ≤ M₂ * ‖p - p'‖)
    (hsupp : ∀ z, F z ≠ 0 → ‖z‖ ≤ R)
    {D W : ℝ} (hD : ∀ A, (∀ x, ‖rieszFieldSmooth s (fun z => B z * F z / m) x -
      rieszFieldSmooth s F x‖ ≤ A) → D ≤ A)
    (hW : ∀ A, (∀ x, ‖fderiv ℝ (fun y => rieszFieldSmooth s (fun z => B z * F z / m) y -
      rieszFieldSmooth s F y) x‖ ≤ A) → W ≤ A) :
    D + W ≤ cutErr d q s m R M₀ M₁ ε C b1 := by
  have hΛ : ∀ z : Phase d, ‖fderiv ℝ (id : Phase d → Phase d) z‖ ≤ C * C := by
    intro z
    rw [fderiv_id]
    exact ContinuousLinearMap.norm_id_le.trans (one_le_mul_of_one_le_of_one_le hC hC)
  have h := field_gap_c1_static (Φ := id) (Zi := id) (Yi := id) (m := m) (f := F)
    (g := fun z => B z * F z / m) hs0 hsd hq (fun w => by simp [div_eq_mul_inv, mul_comm])
    (fun w => rfl) hF hB contDiff_id contDiff_id (fun w => rfl) hε (zero_le_one.trans hC) hR hM₂
    hB01 hb1 hBsupp hf0 hf1 hf2 hΛ (ζ := 0) (κ := 0) (fun w => by simp)
    (fun w => by simp) hsupp hsupp (fun k z => by
      have hl := norm_snd_le ((pvec hq k z.1, pvec hq k z.2) : Phase d)
      exact hl.trans ((le_mul_of_one_le_right (norm_nonneg _) hC).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))))
  have a := hD _ fun x => (h x).1
  have b := hW _ fun x => (h x).2
  simpa only [cutErr, zero_mul, mul_zero, zero_add, add_zero] using add_le_add a b

end KineticRiesz.Impl.LaneE.C4
