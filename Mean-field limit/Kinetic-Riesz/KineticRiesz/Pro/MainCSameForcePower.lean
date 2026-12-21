module

public import KineticRiesz.Pro.MainCSameRegular

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {r α δ : ℝ} {wt S g : Phase d → ℝ} {C A B W V : ℝ≥0∞}
  {D : Phase d × Phase d → ℝ≥0∞}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Exponents
variable {w f₀ a₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {ψ : ℝ → ℝ}

theorem force_power_decay (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    {CK : ℝ} (hK : KernelBounds s CK K) (hm : Measurable K) (hχ : IsRadialCutoff χ)
    (hα : 1+s ≤ α) {q : ℝ} (hq : 1 ≤ q) (hαd : α*q < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (R : ℝ) (y : Pos d),
      PairDecay (fun x => pairForceSize K χ R y x ^ q) y C (α*q) := by
  have hq' : 0 ≤ q := by linarith
  have ha : 0 ≤ α := by linarith
  let A := |CK|+‖K 0‖
  let B := ENNReal.ofReal (2*A)
  have hB : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC : B^q*(2:ℝ≥0∞)^(q-1) ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq' hB)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) (by norm_num))
  obtain ⟨C,hC',h⟩ := decay_of_envelope (by omega : 1 ≤ d) (mul_nonneg ha hq') hαd hC
  obtain ⟨_,_,hkm⟩ := force_decay hd hs hK hm hχ hα
    (by nlinarith [mul_le_mul_of_nonneg_left hq ha])
  refine ⟨C,hC',fun R y => h y _ ((hkm R y).1.pow_const q) fun x => ?_⟩

  have hx : pairForceSize K χ R y x ≤ B*(1+ENNReal.ofReal (‖x-y‖^(-α))) := by
    have h₁ := (diff_kr_norm (K := K) (R := R) hχ (x-y)).trans (kernel_envelope hd hs hK hα _)
    have h₂ := (diff_kr_norm (K := K) (R := R) hχ (y-x)).trans (kernel_envelope hd hs hK hα _)
    rw [norm_sub_rev y x] at h₂
    rw [pairForceSize, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      show 1 + ENNReal.ofReal (‖x-y‖ ^ (-α)) = ENNReal.ofReal (1+‖x-y‖ ^ (-α)) by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one]]
    unfold B A
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (ENNReal.rpow_le_rpow hx hq').trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq',mul_assoc]
  apply mul_le_mul' le_rfl
  have hx' := ENNReal.rpow_add_le_mul_rpow_add_rpow 1 (ENNReal.ofReal (‖x-y‖^(-α))) hq
  rw [ENNReal.one_rpow,ENNReal.ofReal_rpow_of_nonneg (by positivity) hq',
    ← Real.rpow_mul (by positivity),neg_mul] at hx'
  exact hx'

#print axioms force_power_decay

end KineticRiesz.Pro.MainC
