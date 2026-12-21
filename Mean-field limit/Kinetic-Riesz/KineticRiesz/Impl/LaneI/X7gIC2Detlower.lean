module

public import KineticRiesz.Impl.LaneI.X7gIC2Basic
public import KineticRiesz.Impl.LaneI.X7gIC2Pow

set_option autoImplicit false

/-!
# X7g IC.2 provider: `eq:detlower` (source l.8928-8950)

The approved statement (Workers/A/REVIEW_I_IC2.md b578ac0a, statement text X7gIC2_stmt_v1.txt sha256 0f0ff0ed...)
for `phaseMat`/`augVec` from `X7gIC2Basic` (the same definitions the Serre step must use): for `d >= 1` there is
`C > 0` (depending on `d` only) with `(int h)^((d+3)/d) <= C b^(2/d) (det A_h)^(1/d)` for every `0 <= h <= b` with
`h` and `|v|^2 h` integrable. Proof: step (e) `m^(d+3) <= K b^2 det A_h` and `d`-th roots (`C = K^(1/d)`).
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory

theorem detlower {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (h : Pos d → ℝ),
      (∀ v, 0 ≤ h v) → (∀ v, h v ≤ b) →
      Integrable h volume → Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume →
      (∫ v, h v) ^ (((d : ℝ) + 3) / d) ≤ C * b ^ (2 / (d : ℝ)) * (phaseMat h).det ^ (1 / (d : ℝ))
    := by
  obtain ⟨K, hK, hKh⟩ := pow_lower hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨K ^ (1 / (d : ℝ)), Real.rpow_pos_of_pos hK _, ?_⟩
  intro b h h0 hb hint hint2
  have hb0 : 0 ≤ b := le_trans (h0 0) (hb 0)
  have hm0 : 0 ≤ ∫ v, h v := integral_nonneg h0
  have hdet0 : 0 ≤ (phaseMat h).det := det_phaseMat_nonneg h0 hint hint2
  have key := hKh b h h0 hb hint hint2
  have e1 : (∫ v, h v) ^ (((d : ℝ) + 3) / d) = ((∫ v, h v) ^ (d + 3)) ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    congr 1
    push_cast
    ring
  have e2 : (b ^ 2) ^ (1 / (d : ℝ)) = b ^ (2 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]
    congr 1
    push_cast
    ring
  have hKb : 0 ≤ K * b ^ 2 := mul_nonneg hK.le (sq_nonneg b)
  rw [e1]
  calc ((∫ v, h v) ^ (d + 3)) ^ (1 / (d : ℝ))
      ≤ (K * b ^ 2 * (phaseMat h).det) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hm0 _) key (by positivity)
    _ = K ^ (1 / (d : ℝ)) * b ^ (2 / (d : ℝ)) * (phaseMat h).det ^ (1 / (d : ℝ)) := by
        rw [Real.mul_rpow hKb hdet0, Real.mul_rpow hK.le (sq_nonneg b), e2]

end KineticRiesz.Impl.LaneI.X7gIC2
