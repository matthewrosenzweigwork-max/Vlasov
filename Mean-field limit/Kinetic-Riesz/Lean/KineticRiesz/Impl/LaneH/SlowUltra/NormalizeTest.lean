module
public import KineticRiesz.Impl.LaneH.SlowUltra.PacketTargetTest
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set KineticRiesz
open scoped ContDiff

variable {d : ℕ}

/-- A bounded nonnegative compact test keeps the positive odd moment and a
baseline that is exactly one half on the target. On any other probability
law this baseline is at most one half. -/
theorem normalize_position_test {q : Phase d → ℝ} (hq : IsProbDensity q)
    (hqc : HasCompactSupport q) (hqs : Continuous q)
    {ψ : Pos d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ (φ χ : Pos d → ℝ) (a : ℝ), 0 < a ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      φ = (fun x => a * ψ x + χ x / 2) ∧
      (∫ z, φ z.1 * q z) = 1/2 + a * (∫ z, ψ z.1 * q z) := by
  let K := tsupport ψ ∪ Prod.fst '' tsupport q
  have hK : IsCompact K := hψc.union (hqc.image continuous_fst)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Pos d)
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let η : ContDiffBump (0 : Pos d) := ⟨r,r+1,hr,lt_add_one r⟩
  let χ : Pos d → ℝ := η
  have hχ0 (x : Pos d) : 0 ≤ χ x := ContDiffBump.nonneg' _ _
  have hχ1 (x : Pos d) : χ x ≤ 1 := ContDiffBump.le_one _
  have hχK (x : Pos d) (hx : x ∈ K) : χ x = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    exact (Metric.closedBall_subset_closedBall (by dsimp [η,r]; linarith [le_max_left R 0])) (hR hx)
  obtain ⟨M,hM⟩ := hψc.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let a : ℝ := 1 / (2*B)
  have ha : 0 < a := by dsimp [a]; positivity
  have haB : a * B = 1/2 := by dsimp [a]; field_simp
  let φ : Pos d → ℝ := fun x => a * ψ x + χ x / 2
  refine ⟨φ,χ,a,ha,(contDiff_const.mul hψ).add (η.contDiff.div_const _),
    hψc.mul_left.add (η.hasCompactSupport.mono (fun x hx => by
      change χ x ≠ 0
      intro he
      exact hx (by change χ x / 2 = 0; rw [he]; norm_num))),?_,η.contDiff,η.hasCompactSupport,
    fun x => ⟨hχ0 x,hχ1 x⟩,rfl,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport ψ
    · have han : |a * ψ x| ≤ 1/2 := by
        rw [abs_mul,abs_of_pos ha,← haB]
        exact mul_le_mul_of_nonneg_left
          ((hM x hx).trans (by dsimp [B]; linarith [le_max_left M 0])) ha.le
      have hb := abs_le.1 han
      have hχ := hχK x (Or.inl hx)
      dsimp only [φ]; rw [hχ]; exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
    · have hz := image_eq_zero_of_notMem_tsupport hx
      dsimp only [φ]; rw [hz,mul_zero,zero_add]; exact ⟨by linarith [hχ0 x],by linarith [hχ1 x]⟩
  · have he (z : Phase d) : χ z.1 * q z = q z := by
      by_cases hz : z ∈ tsupport q
      · rw [hχK _ (Or.inr ⟨z,hz,rfl⟩),one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
    have hI : Integrable (fun z => ψ z.1 * q z) :=
      ((hψ.continuous.comp continuous_fst).mul hqs).integrable_of_hasCompactSupport hqc.mul_left
    have he' : (fun z => φ z.1 * q z) = (fun z => a * (ψ z.1 * q z) + (1/2) * q z) := by
      funext z; dsimp only [φ]
      calc _ = a * (ψ z.1 * q z) + (1/2) * (χ z.1 * q z) := by ring
        _ = _ := by rw [he]
    rw [he',integral_add (hI.const_mul _) (hq.2.1.const_mul _),integral_const_mul,integral_const_mul,hq.2.2,mul_one,add_comm]
end KineticRiesz.Impl.LaneH.SlowUltra
