module

public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneH.FieldOffSupport
public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.LaneF.DyadicPiece
public import KineticRiesz.Frozen.LaneF.IsDyadicPartition
public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.LaneF.GridDist
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.Compact

/-!
# LE-10b (lane J, helper H1 for lem:est, author lane A): integrability of the dyadic piece against a density

Statement: Workers/J/notes/LE10b_STATEMENT.lean.txt (sha256 e046feeb...), the second D-E1 conjunct of the frozen
`lem_est` in generic form (hs0 and hbst are frozen hypotheses; hd and hs are unused and dropped).

Proof: on the support of the cutoff, `gridDist ≥ b/2` with `b = bst / 2^k`, and `gridDist` lower-bounds
`‖x - planeRotation α x'‖` for every `α`; the angular average is therefore bounded uniformly, and the dyadic piece
is bounded by a constant times the indicator of `K ×ˢ K`, `K = closedBall 0 R`. The density is bounded and supported
in `K ×ˢ K`, so the weighted integrand is dominated by an integrable function.
Split into small helper declarations (each within the heartbeat budget); the failed single-declaration version is kept
at Workers/J/notes/LemEst10b_v1_59d1088a.lean.txt.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneJ.LemEst.Tor10b

theorem ang_bound_10b {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) (b : ℝ)
    (hb : 0 < b) :
    ∃ M : ℝ, ∀ p : Pos d, b / 2 ≤ gridDist q hq x p → ‖angAvgForce s q hq x p‖ ≤ M := by
  have hTfin : (volume : Measure (Fin q → ℝ))
      (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))) < ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  refine ⟨((2 * Real.pi) ^ q)⁻¹ * ((b / 2) ^ (-(s + 1)) *
    (volume : Measure (Fin q → ℝ)).real (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)))),
    fun p hp => ?_⟩
  unfold angAvgForce
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ q)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_setIntegral_le_of_norm_le_const hTfin (fun α _ => ?_)
  show ‖rieszForce s (x - planeRotation q hq α p)‖ ≤ (b / 2) ^ (-(s + 1))
  have hn : b / 2 ≤ ‖x - planeRotation q hq α p‖ :=
    hp.trans (KineticRiesz.Impl.LaneF.gridDist_le_dist_rot q hq x p α)
  have hne : x - planeRotation q hq α p ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    linarith
  rw [KineticRiesz.Impl.LaneH.norm_rieszForce s hne]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hn (by linarith)

theorem dyadic_bound_10b {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) (φ : ℝ → ℝ) (b : ℝ)
    (hb : 0 < b) (Cφ M : ℝ) (hφB : ∀ r, ‖φ r‖ ≤ Cφ) (hφ0 : 0 ≤ Cφ)
    (hφsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2)
    (hM : ∀ p : Pos d, b / 2 ≤ gridDist q hq x p → ‖angAvgForce s q hq x p‖ ≤ M) (p : Pos d) :
    ‖dyadicPiece s q hq φ b x p‖ ≤ Cφ * max M 0 := by
  unfold dyadicPiece
  by_cases hφp : φ (gridDist q hq x p / b) = 0
  · rw [hφp, zero_smul, norm_zero]
    exact mul_nonneg hφ0 (le_max_right _ _)
  · have hmem := hφsupp _ hφp
    have hge : b / 2 ≤ gridDist q hq x p := by
      have h1 : (1 / 2 : ℝ) ≤ gridDist q hq x p / b := hmem.1
      rw [le_div_iff₀ hb] at h1
      linarith
    rw [norm_smul]
    exact mul_le_mul (hφB _) ((hM p hge).trans (le_max_left _ _)) (norm_nonneg _) hφ0

theorem measurable_dyadic_10b {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) (φ : ℝ → ℝ)
    (hφc : Continuous φ) (b : ℝ) :
    Measurable (fun y : Phase d => dyadicPiece s q hq φ b x y.1) := by
  have hpair : Continuous (fun y : Phase d => (x, y.1)) := continuous_const.prodMk continuous_fst
  have hgc : Continuous (fun y : Phase d => gridDist q hq x y.1) :=
    Continuous.comp (g := fun p : Pos d × Pos d => gridDist q hq p.1 p.2)
      (f := fun y : Phase d => (x, y.1)) (KineticRiesz.Impl.LaneF.continuous_gridDist q hq) hpair
  have hmeasφ : Measurable (fun y : Phase d => φ (gridDist q hq x y.1 / b)) :=
    Measurable.comp (g := φ) (f := fun y : Phase d => gridDist q hq x y.1 / b) hφc.measurable
      (hgc.div_const b).measurable
  have hmeasA : Measurable (fun y : Phase d => angAvgForce s q hq x y.1) :=
    Measurable.comp (g := fun x' : Pos d => angAvgForce s q hq x x') (f := fun y : Phase d => y.1)
      (KineticRiesz.Impl.LaneA.ThClass.measurable_angAvgForce_right s q hq x) measurable_fst
  unfold dyadicPiece
  exact hmeasφ.smul hmeasA

theorem integrable_bound_10b {d : ℕ} (R c : ℝ) :
    Integrable (fun y : Phase d => c * (indicator (closedBall (0 : Pos d) R) (fun _ : Pos d => (1 : ℝ)) y.1 *
      indicator (closedBall (0 : Pos d) R) (fun _ : Pos d => (1 : ℝ)) y.2)) volume := by
  have hKc : IsCompact (closedBall (0 : Pos d) R) := isCompact_closedBall 0 R
  have hKmeas : MeasurableSet (closedBall (0 : Pos d) R) := measurableSet_closedBall
  have h1 : Integrable (indicator (closedBall (0 : Pos d) R) (fun _ : Pos d => (1 : ℝ))) volume :=
    (integrable_indicator_iff hKmeas).2 (integrableOn_const (C := (1 : ℝ)) hKc.measure_lt_top.ne)
  exact (h1.mul_prod h1).const_mul c

theorem lemEst_10b {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d)
    (bst : ℝ) (hbst : 0 < bst) (φ φfar : ℝ → ℝ) (hφ : IsDyadicPartition bst φ φfar) (k : ℕ)
    (ρ : Phase d → ℝ) (hρ : Continuous ρ) (R : ℝ) (hR : ∀ z : Phase d, ρ z ≠ 0 → ‖z‖ ≤ R) (x : Pos d) :
    Integrable (fun y : Phase d => dyadicPiece s q hq φ (bst / 2 ^ k) x y.1) (densMeas ρ) := by
  have hb : 0 < bst / 2 ^ k := div_pos hbst (pow_pos two_pos k)
  obtain ⟨hφd, hφsupp, -⟩ := hφ
  have hφc : Continuous φ := hφd.continuous
  obtain ⟨Cφ, hCφ⟩ := (isCompact_Icc : IsCompact (Icc (1 / 2 : ℝ) 2)).exists_bound_of_continuousOn
    hφc.continuousOn
  have hφB : ∀ r, ‖φ r‖ ≤ max Cφ 0 := by
    intro r
    by_cases hr : φ r = 0
    · rw [hr, norm_zero]
      exact le_max_right _ _
    · exact (hCφ r (hφsupp r hr)).trans (le_max_left _ _)
  obtain ⟨Mang, hMang⟩ := ang_bound_10b s hs0 q hq x (bst / 2 ^ k) hb
  have hdyad : ∀ p : Pos d, ‖dyadicPiece s q hq φ (bst / 2 ^ k) x p‖ ≤ max Cφ 0 * max Mang 0 :=
    fun p => dyadic_bound_10b s q hq x φ (bst / 2 ^ k) hb (max Cφ 0) Mang hφB (le_max_right _ _)
      hφsupp hMang p
  have hmeasG : Measurable (fun y : Phase d => dyadicPiece s q hq φ (bst / 2 ^ k) x y.1) :=
    measurable_dyadic_10b s q hq x φ hφc (bst / 2 ^ k)
  have hmeasD : Measurable (fun y : Phase d => (ENNReal.ofReal (ρ y)).toReal) :=
    ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp hρ.measurable)
  have hKc : IsCompact (closedBall (0 : Pos d) R) := isCompact_closedBall 0 R
  have hS : ∀ y : Phase d, ρ y ≠ 0 → y ∈ closedBall (0 : Pos d) R ×ˢ closedBall (0 : Pos d) R := by
    intro y hy
    have hyR : ‖y‖ ≤ R := hR y hy
    exact ⟨mem_closedBall_zero_iff.2 ((norm_fst_le y).trans hyR),
      mem_closedBall_zero_iff.2 ((norm_snd_le y).trans hyR)⟩
  obtain ⟨C, hC⟩ := (hKc.prod hKc).exists_bound_of_continuousOn hρ.continuousOn
  have hM0nn : 0 ≤ max C 0 := le_max_right _ _
  have hM0 : ∀ y : Phase d, ‖ρ y‖ ≤ max C 0 := by
    intro y
    by_cases hy : ρ y = 0
    · rw [hy, norm_zero]
      exact hM0nn
    · exact (hC y (hS y hy)).trans (le_max_left _ _)
  have hdom : Integrable (fun y : Phase d => max C 0 * (max Cφ 0 * max Mang 0) *
      (indicator (closedBall (0 : Pos d) R) (fun _ : Pos d => (1 : ℝ)) y.1 *
        indicator (closedBall (0 : Pos d) R) (fun _ : Pos d => (1 : ℝ)) y.2)) volume :=
    integrable_bound_10b R (max C 0 * (max Cφ 0 * max Mang 0))
  refine (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp hρ.measurable) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
  refine Integrable.mono' hdom (hmeasD.smul hmeasG).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  by_cases hy : ρ y = 0
  · simp only [Function.comp_apply, hy, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul, norm_zero]
    exact mul_nonneg (mul_nonneg hM0nn (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
      (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  · have hyS := hS y hy
    have hf1y : indicator (closedBall (0 : Pos d) R) (fun _ : Pos d => (1 : ℝ)) y.1 = 1 :=
      Set.indicator_of_mem hyS.1 _
    have hf2y : indicator (closedBall (0 : Pos d) R) (fun _ : Pos d => (1 : ℝ)) y.2 = 1 :=
      Set.indicator_of_mem hyS.2 _
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, hf1y, hf2y, mul_one, mul_one]
    have hle : (ENNReal.ofReal (ρ y)).toReal ≤ max C 0 := by
      rw [ENNReal.toReal_ofReal']
      exact max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM0 y)) hM0nn
    exact mul_le_mul hle (hdyad y.1) (norm_nonneg _) hM0nn

end KineticRiesz.Impl.LaneJ.LemEst.Tor10b
