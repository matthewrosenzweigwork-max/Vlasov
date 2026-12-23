module
public import KineticRiesz.Ext.KRLaw.Cap
public import KineticRiesz.Ext.KRReview.Good
public import KineticRiesz.Impl.LaneC.FailIII.I3DkCore
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


open Metric KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped NNReal

@[expose] def normal (δ : FailData d) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹)

/-- The proof of FailIII.i3dk_core works for any unpermuted law with the same
per-selection bound, even if the estimate only holds at sufficiently large levels. -/
theorem avg {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ)
    {M : ℕ → (n : ℕ) → Measure (Config d (2*n))}
    (hPG : ∀ {mm : ℝ≥0}, 1 < mm → ∀ k : ℕ, ∀ {ε₀ ε₁ : ℝ}, 0 < ε₀ → 0 < ε₁ →
      ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ g : Fin k → Fin n, Function.Injective g →
        ∀ B : Set (Config d k), MeasurableSet B →
        ENNReal.ofReal (1 - ε₀) *
            ∑ a : Fin k → Fin 2, ((M j n).map (Impl.LaneC.FailIII.pick (secIdx g a))) B ≤
          (normal δ j ^ k *
            (ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞))) * (2 : ℝ≥0∞) ^ k *
            prodLaw (failF δ s) k B) :
    GoodDom (failF δ s) M := by
  have hm0 : 0 < (2 : ℕ) := by decide
  intro k hk ε hε
  by_cases hε1 : 1 ≤ ε
  · refine Eventually.of_forall fun j => Eventually.of_forall fun n hkn => ?_
    rw [ENNReal.ofReal_of_nonpos (by linarith), zero_smul]
    exact Measure.zero_le _
  push_neg at hε1
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ (1 - ε) * (1 + η) ^ (2 * k + 1) ≤ 1 - η := by
    have hc : Continuous fun η : ℝ => (1 - ε) * (1 + η) ^ (2 * k + 1) + η := by fun_prop
    have h0 : (1 - ε) * (1 + (0 : ℝ)) ^ (2 * k + 1) + 0 < 1 := by simp; linarith
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (1 - ε) * (1 + η) ^ (2 * k + 1) + η < 1 :=
      ((hc.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨η, h2, h3⟩ := (h1.and (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ))).exists
    exact ⟨η, h3, by linarith⟩
  set mm : ℝ≥0 := Real.toNNReal (1 + η) with hmmdef
  have hmm : 1 < mm := by
    have : ((1 : ℝ≥0) : ℝ) < (mm : ℝ) := by
      simp only [hmmdef, NNReal.coe_one, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 1 + η)]
      linarith
    exact_mod_cast this
  have hmmE : (mm : ℝ≥0∞) = ENNReal.ofReal (1 + η) := rfl
  filter_upwards [eventually_Zinv_le hδ hη0,hPG hmm k hη0 hη0] with j hj he
  filter_upwards [he, eventually_ge_atTop k] with n hn hkn
  intro hk'
  rw [labelAvg_eq hk' (M j n)]
  refine Measure.le_iff.2 fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have hbound := avg_bound hm0 hkn (M j n) (prodLaw (failF δ s) k) (ENNReal.ofReal (1 - η))
    (ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + η) ^ k * (mm : ℝ≥0∞)))
    (fun g hg B hB => hn g hg B hB) hB
  have hW : ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + η) ^ k * (mm : ℝ≥0∞)) ≤ ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) := by
    rw [ENNReal.ofReal_pow (by linarith), hmmE]
    calc _ ≤ ENNReal.ofReal (1 + η) ^ k * (ENNReal.ofReal (1 + η) ^ k * ENNReal.ofReal (1 + η)) := by
          gcongr
      _ = _ := by ring
  have hw0 : 0 < (1 + η) ^ (2 * k + 1) := by positivity
  have hne0 : ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 hw0).ne'
  have hnet : ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hc : ENNReal.ofReal (1 - ε) * ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≤ ENNReal.ofReal (1 - η) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set A := ((((Finset.univ.filter fun φ : Fin k → Fin (2 * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := 2) (φ i)).card : ℝ≥0∞)⁻¹) •
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin (2 * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := 2) (φ i)),
        (M j n).map (Impl.LaneC.FailIII.pick φ)) B with hA
  refine (ENNReal.mul_le_mul_iff_right hne0 hnet).1 ?_
  calc ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) * (ENNReal.ofReal (1 - ε) * A)
      = (ENNReal.ofReal (1 - ε) * ENNReal.ofReal ((1 + η) ^ (2 * k + 1))) * A := by ring
    _ ≤ ENNReal.ofReal (1 - η) * A := by gcongr
    _ ≤ _ := hbound.trans (by gcongr)


end KineticRiesz.Pro.Round
