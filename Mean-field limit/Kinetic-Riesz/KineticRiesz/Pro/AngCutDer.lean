module
public import KineticRiesz.Pro.CutInvariant

/-! Angular momentum cutoff, derivative on a compact phase ball. The product rule and
the estimate for the fixed profile follow C4TCut.exists_norm_fderiv_transCut_le. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology
open LaneA.LemEst KineticRiesz.LaneF
open scoped NNReal ENNReal
variable {d q : ℕ}

noncomputable def afac (hq : 2 * q ≤ d) (ε : ℝ) (k : Fin q) (z : Phase d) :=
  psi (angMom q hq k z ^ 2 / ε ^ 2)

theorem afac_smooth (hq : 2 * q ≤ d) (ε : ℝ) (k : Fin q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (afac hq ε k) :=
  contDiff_psi.comp (((contDiff_angMom q hq k).pow 2).div_const _)

theorem ang_der (hq : 2 * q ≤ d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ z : Phase d, ‖z‖ ≤ R →
      ‖fderiv ℝ (angCut q hq δ) z‖ ≤ K / δ := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_lip_psiSq
  have hL : ∀ k : Fin q, ∃ L : ℝ≥0, LipschitzOnWith L (angMom q hq k) (closedBall 0 (R + 1)) :=
    fun k => ((contDiff_angMom q hq k).of_le (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  choose L hL using hL
  let A : ℝ := ∑ k, (L k : ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨q * (C * A), by positivity, fun δ hδ z hz => ?_⟩
  have hfac : ∀ k : Fin q, ‖fderiv ℝ (afac hq δ k) z‖ ≤ C * A / δ := by
    intro k
    refine norm_fderiv_le_of_lip' ℝ (by positivity : 0 ≤ C * A / δ) ?_
    have hz' : z ∈ ball (0 : Phase d) (R + 1) := mem_ball_zero_iff.mpr (by linarith)
    filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
    have hh := (hL k).dist_le_mul y (ball_subset_closedBall hy) z (ball_subset_closedBall hz')
    rw [Real.dist_eq, dist_eq_norm] at hh
    have hka : (L k : ℝ) ≤ A := Finset.single_le_sum (fun i _ => (L i).2) (Finset.mem_univ k)
    have hg := hh.trans (mul_le_mul_of_nonneg_right hka (norm_nonneg _))
    rw [afac, afac, ← div_pow, ← div_pow, Real.norm_eq_abs]
    refine (hC _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hδ.le) hC0).trans_eq (by ring)
  have hd : HasFDerivAt (angCut q hq δ)
      (∑ k ∈ Finset.univ, (∏ j ∈ Finset.univ.erase k, afac hq δ j z) • fderiv ℝ (afac hq δ k) z) z := by
    have := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun k => afac hq δ k) (x := z)
      (fun k _ => ((afac_smooth hq δ k).differentiable (by simp) z).hasFDerivAt)
    exact this
  rw [hd.fderiv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.univ, ‖(∏ j ∈ Finset.univ.erase k, afac hq δ j z) • fderiv ℝ (afac hq δ k) z‖
      ≤ ∑ _k ∈ (Finset.univ : Finset (Fin q)), C * A / δ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hp0 : 0 ≤ ∏ j ∈ Finset.univ.erase k, afac hq δ j z := Finset.prod_nonneg fun _ _ => psi_nonneg _
        have hp1 : ∏ j ∈ Finset.univ.erase k, afac hq δ j z ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ => psi_nonneg _) fun _ _ => psi_le_one _
        rw [abs_of_nonneg hp0]
        calc (∏ j ∈ Finset.univ.erase k, afac hq δ j z) * ‖fderiv ℝ (afac hq δ k) z‖
            ≤ 1 * (C * A / δ) := mul_le_mul hp1 (hfac k) (norm_nonneg _) zero_le_one
          _ = C * A / δ := one_mul _
    _ = q * (C * A) / δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end KineticRiesz.Impl.LaneE.C4
