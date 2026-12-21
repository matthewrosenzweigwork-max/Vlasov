module

public import KineticRiesz.Impl.LaneG.FailEntPairGrp
public import KineticRiesz.LaneG.FailureLawData

/-!
# th:failure (iv), node Fiv2 (part d2c, first half): pair bound at group size `grpSize d` (lane F)

Source: sec:jointentropy, l.6434-6440 ("the remaining density ... cost bounded factors per group").

* `pairGrp_le_cast`: `pairGrp_le` restated for a group size `m` with `m = 2` (used with
  `m := grpSize d`, `2 ≤ d`), all hypotheses read through G's `castCfg`;
* `cpLaw_le`: the restricted centre/boost law `cpLaw δ j` is at most `p⁻¹ Mc Mp · volume` on the
  two balls, when `rC ≤ Mc`, `rP ≤ Mp` and the balls have probability at least `p > 0`.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set ProbabilityTheory KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

theorem castCfg_rfl {a : ℕ} (Z : Config d a) : castCfg rfl Z = Z := by
  funext i; simp [castCfg]

/-- `pairGrp_le` at a group size `m = 2`, read through `castCfg`. -/
theorem pairGrp_le_cast {m : ℕ} (hm : m = 2) {cp : Measure (Pos d × Pos d)} [IsFiniteMeasure cp]
    {θ : Measure (Config d m)} [IsFiniteMeasure θ] {W : Config d m → ℝ → Config d m}
    {U K₀ : Set (Phase d)} (hU : MeasurableSet U) (hK₀ : MeasurableSet K₀) {c₁ M L : ℝ}
    (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M) (hL : 0 < L)
    (hcp : ∀ A, MeasurableSet A → cp A ≤ ENNReal.ofReal c₁ * volume (A ∩ U))
    (hW : ∀ᵐ X ∂θ, castCfg hm (W X 0) = castCfg hm X ∧ castCfg hm X 1 = -castCfg hm X 0)
    {ρ₀ : Phase d → ℝ} (hρM : ∀ z, ρ₀ z ≤ M) (hρK : ∀ z ∉ K₀, ρ₀ z = 0)
    (hθ : θ.map (fun X => (L • (castCfg hm X 0).1, (castCfg hm X 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)) :
    ∀ A, MeasurableSet A → (cp.prod θ).map (grpPhase W) A ≤
      ENNReal.ofReal (c₁ * (M * L ^ d) / 2 ^ (2 * d)) *
        volume (A ∩ castCfg hm ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
          (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K₀))))) := by
  subst hm
  simp only [castCfg_rfl] at hW hθ ⊢
  exact pairGrp_le hU hK₀ hc₁ hM hL hcp hW hρM hρK hθ

/-- The restricted centre/boost law has bounded Lebesgue density on the two balls. -/
theorem cpLaw_le (δ : FailData d) (j : ℕ) {Mc Mp p : ℝ} (hMc : 0 ≤ Mc) (hp : 0 < p)
    (hrC : ∀ x : Pos d, δ.rC ‖x‖ ≤ Mc) (hrP : ∀ v : Pos d, δ.rP ‖v‖ ≤ Mp)
    (hB : ENNReal.ofReal p ≤
      (((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (δ.rC ‖x‖)).prod
        ((volume : Measure (Pos d)).withDensity fun v => ENNReal.ofReal (δ.rP ‖v‖)))
        (Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
          Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP))) :
    ∀ A, MeasurableSet A → cpLaw δ j A ≤ ENNReal.ofReal (p⁻¹ * (Mc * Mp)) *
      volume (A ∩ Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
          Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP)) := by
  intro A hA
  set B := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hBdef
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet.prod
    Metric.isClosed_closedBall.measurableSet
  have hle : ∀ (f : Pos d → ℝ) (c : ℝ), (∀ x, f x ≤ c) →
      (volume : Measure (Pos d)).withDensity (fun x => ENNReal.ofReal (f x)) ≤
        c.toNNReal • (volume : Measure (Pos d)) := fun f c hf => Measure.le_iff.2 fun S hS => by
    rw [withDensity_apply _ hS, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    calc ∫⁻ x in S, ENNReal.ofReal (f x) ≤ ∫⁻ _ in S, ENNReal.ofReal c :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf x)
      _ = _ := by rw [setLIntegral_const]; rfl
  set μ := ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (δ.rC ‖x‖)).prod
    ((volume : Measure (Pos d)).withDensity fun v => ENNReal.ofReal (δ.rP ‖v‖))
  have hμ : μ (A ∩ B) ≤ ENNReal.ofReal Mc * ENNReal.ofReal Mp * volume (A ∩ B) := by
    calc μ (A ∩ B) ≤ ((Mc.toNNReal • (volume : Measure (Pos d))).prod
          (Mp.toNNReal • (volume : Measure (Pos d)))) (A ∩ B) :=
          Measure.prod_mono (hle _ _ hrC) (hle _ _ hrP) _
      _ = _ := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply,
          Measure.smul_apply, ← Measure.volume_eq_prod, ENNReal.smul_def, ENNReal.smul_def,
          smul_eq_mul, smul_eq_mul, ← mul_assoc]
        rfl
  have hinv : (μ B)⁻¹ ≤ ENNReal.ofReal p⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp]; exact ENNReal.inv_le_inv.2 hB
  rw [cpLaw, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  calc (μ B)⁻¹ * μ (A ∩ B)
      ≤ ENNReal.ofReal p⁻¹ * (ENNReal.ofReal Mc * ENNReal.ofReal Mp * volume (A ∩ B)) :=
        mul_le_mul' hinv hμ
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hp.le) hMc), mul_assoc p⁻¹]

end KineticRiesz.Impl.LaneG.FailEnt
