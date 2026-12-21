module

public import KineticRiesz.Pro.GradMeanTransport

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.GradMean

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Terminal-frame estimates, valid for every b > 0. -/
theorem g8_tframe_weight_lip {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      (∀ c : Phase d, ‖f t c‖ ≤ C * shearWeight w t c ∧
        ‖f t c • regScore ψ b (aAt a₀ Zf u) (f u) (flowAt Zf u t c)‖ ≤ C * shearWeight w t c) ∧
      ∀ c c' : Phase d, ‖c - c'‖ ≤ R →
        |f t c - f t c'| ≤ C * shearWeight w t c * ‖c - c'‖ ∧
        ‖f t c • regScore ψ b (aAt a₀ Zf u) (f u) (flowAt Zf u t c) -
          f t c' • regScore ψ b (aAt a₀ Zf u) (f u) (flowAt Zf u t c')‖ ≤
          C * shearWeight w t c * ‖c - c'‖ := by
  intro R _
  obtain ⟨Cs, hS⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cf, hF⟩ := hsol.weighted
  set B := max (max Cs Cf) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBs : Cs ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBf : Cf ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨hinv, ⟨L, hL⟩, -⟩ := flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨A, hA, hweight⟩ := shearWeight_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨D, hD, hcmp⟩ := shear_compare hw T (L * R)
  set C := B * A + B * D * A * L
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun b hb u hu t ht => ?_⟩
  have hωc : Continuous (shearWeight w u) := by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have hω : ∀ z, 0 ≤ shearWeight w u z := fun _ => (hw.1 _).le
  have hωt : ∀ z, 0 ≤ shearWeight w t z := fun _ => (hw.1 _).le
  have hwZ : ∀ c, shearWeight w u (flowAt Zf u t c) ≤ A * shearWeight w t c := fun c => by
    have h := hweight t ht u hu (flowAt Zf u t c)
    rw [hinv u hu t ht] at h
    exact h
  have hft := density_at_flow hd hs hK2 hKb hr hw hsol hZ hu ht
  have hbase : ∀ c, B * shearWeight w u (flowAt Zf u t c) ≤ C * shearWeight w t c := fun c => by
    calc _ ≤ B * (A * shearWeight w t c) := mul_le_mul_of_nonneg_left (hwZ _) hB
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hωt c)
  have hfu : ContDiff ℝ 1 (f u) := (hsol.regular u hu).1
  have hSu := hS (min b 1) ⟨lt_min hb zero_lt_one, min_le_right _ _⟩ u hu
  simp only at hSu
  obtain ⟨⟨_, hLb⟩, -, -, -, hpb, hpd⟩ := hSu
  have hmb := smul_lipschitzOn_balls hfu hLb
  simp only [score_min (Zf := Zf) (f := f) hψ ha₀ b u]
  constructor
  · intro c
    rw [← hft c]
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg (hsol.nonneg u hu _)]
      exact ((hF u hu).1 _).trans ((mul_le_mul_of_nonneg_right hBf (hω _)).trans (hbase c))
    · exact (hpb _).trans ((mul_le_mul_of_nonneg_right hBs (hω _)).trans (hbase c))
  · intro c c' hcc
    have hll := (hL u t).norm_sub_le c c'
    have hlen := hll.trans (mul_le_mul_of_nonneg_left hcc L.2)
    have hfin : B * D * shearWeight w u (flowAt Zf u t c) *
        ‖flowAt Zf u t c - flowAt Zf u t c'‖ ≤ C * shearWeight w t c * ‖c - c'‖ := by
      calc _ ≤ B * D * (A * shearWeight w t c) * (L * ‖c - c'‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hwZ c) (by positivity)) hll
              (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hA.le (hωt c)))
        _ = B * D * A * L * shearWeight w t c * ‖c - c'‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg hB hA.le)) (hωt c)) (norm_nonneg _)
    rw [← hft c, ← hft c']
    constructor
    · rw [← Real.norm_eq_abs]
      refine (translated hωc hω hD.le (hcmp u hu) hB hfu.continuous
        (fun r => hfu.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
          (isCompact_closedBall 0 r)) (Filter.Eventually.of_forall fun z =>
            hfu.differentiable one_ne_zero z) ?_ hlen).trans hfin
      exact Filter.Eventually.of_forall fun z => ((hF u hu).2.1 z).trans
        (mul_le_mul_of_nonneg_right hBf (hω z))
    · refine (translated hωc hω hD.le (hcmp u hu) hB (hfu.continuous.smul hLb.continuous)
        hmb.1 hmb.2 ?_ hlen).trans hfin
      filter_upwards [hpd] with z hz
      exact hz.trans (mul_le_mul_of_nonneg_right hBs (hω z))

#print axioms g8_tframe_weight_lip

end KineticRiesz.Pro.GradMean
