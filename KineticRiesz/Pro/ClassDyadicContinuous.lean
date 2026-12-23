module

public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Impl.LaneJ.LemEst.LemEst10b

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

open Metric

theorem dyadic_continuous (s : ℝ) (hq : 2*q ≤ d) {b : ℝ} (hb : 0 < b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2) :
    Continuous (fun x : Pos d × Pos d => dyadicPiece s q hq φ b x.1 x.2) := by
  let F := fun (x : Pos d × Pos d) (α : Fin q → ℝ) =>
    φ (gridDist q hq x.1 x.2 / b) • rieszForce s (x.1 - planeRotation q hq α x.2)
  have hD : Continuous (fun p : (Pos d × Pos d) × (Fin q → ℝ) => gridDist q hq p.1.1 p.1.2 / b) :=
    ((continuous_gridDist q hq).comp continuous_fst).div_const _
  have hf : Continuous (Function.uncurry F) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : gridDist q hq p.1.1 p.1.2 / b < 1/2
    · refine (continuousAt_const (y := (0 : Pos d))).congr ?_
      filter_upwards [hD.continuousAt.eventually (gt_mem_nhds hp)] with y hy
      have hz : φ (gridDist q hq y.1.1 y.1.2 / b) = 0 := by
        by_contra hn; exact (not_le.mpr hy) (hsupp _ hn).1
      simp [Function.uncurry, F, hz]
    · have hg : 0 < gridDist q hq p.1.1 p.1.2 := by
        have h := (le_div_iff₀ hb).mp (not_lt.mp hp)
        linarith
      have hn : p.1.1 - planeRotation q hq p.2 p.1.2 ≠ 0 :=
        norm_pos_iff.mp (hg.trans_le (gridDist_le_dist_rot q hq p.1.1 p.1.2 p.2))
      have hr : Continuous (fun y : (Pos d × Pos d) × (Fin q → ℝ) =>
          y.1.1 - planeRotation q hq y.2 y.1.2) :=
        continuous_fst.fst.sub ((continuous_planeRotation_joint q hq).comp
          (continuous_snd.prodMk continuous_fst.snd))
      exact (hφ.comp hD).continuousAt.smul
        ((contDiffAt_rieszForce s hn (n := 0)).continuousAt.comp (x := p) (g := rieszForce s) (f := fun y : (Pos d × Pos d) × (Fin q → ℝ) => y.1.1 - planeRotation q hq y.2 y.1.2) hr.continuousAt)
  let A := Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_Icc
  have h := continuous_parametric_integral_of_continuous (μ := volume) (f := F) hf hA
  refine (h.const_smul (((2 * Real.pi) ^ q)⁻¹)).congr ?_
  intro x
  simp only [Pi.smul_apply, F, integral_smul, dyadicPiece, angAvgForce, A]
  exact smul_comm _ _ _

/-- The mean term as a continuous function of time and first position.
The density family is extended by clamping before applying this lemma. -/
theorem dyadic_mean_cont {μ : ℝ → Phase d → ℝ} {R : ℝ}
    (hμ : Continuous (Function.uncurry μ)) (hμ0 : ∀ u y, 0 ≤ μ u y)
    (hR : ∀ u y, μ u y ≠ 0 → ‖y‖ ≤ R)
    {J : Pos d → Pos d → Pos d} (hJ : Continuous (Function.uncurry J)) :
    Continuous (fun p : ℝ × Pos d => ∫ y, J p.2 y.1 ∂densMeas (μ p.1)) := by
  let F := fun (p : ℝ × Pos d) (y : Phase d) => μ p.1 y • J p.2 y.1
  have hF : Continuous (Function.uncurry F) :=
    (hμ.comp (continuous_fst.fst.prodMk continuous_snd)).smul
      (hJ.comp (continuous_fst.snd.prodMk continuous_snd.fst))
  have h := continuous_parametric_integral_of_continuous (μ := volume) (f := F) hF
    (isCompact_closedBall (0 : Phase d) R)
  refine h.congr ?_
  intro p
  have hm : Measurable (μ p.1) := (hμ.comp (Continuous.prodMk_right p.1)).measurable
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hμ0 _ _)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : μ p.1 y = 0 := by
    by_contra hn
    exact hy (mem_closedBall_zero_iff.mpr (hR _ _ hn))
  simp [F, hz]

end KineticRiesz.Pro.Class
