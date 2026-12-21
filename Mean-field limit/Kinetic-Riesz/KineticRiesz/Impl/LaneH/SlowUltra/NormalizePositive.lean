module
public import KineticRiesz.Impl.LaneH.SlowUltra.NormalizeTest
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

/-- On a noncompact probability target, enlarge a symmetric support cutoff
until its loss is smaller than the fixed positive odd signal. The particle
baseline is still bounded above by one half without a tail premise. -/
theorem normalize_positive_position_test {q : Phase d → ℝ} (hq : IsProbDensity q)
    {ψ : Pos d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hS : 0 < ∫ z, ψ z.1 * q z) :
    ∃ (φ χ : Pos d → ℝ) (a δ : ℝ), 0 < a ∧ 0 < δ ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      φ = (fun x => a * ψ x + χ x / 2) ∧
      1/2 + δ ≤ ∫ z, φ z.1 * q z := by
  obtain ⟨R,hR⟩ := hψc.isBounded.subset_closedBall (0 : Pos d)
  obtain ⟨M,hM⟩ := hψc.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let a : ℝ := 1 / (2*B)
  have ha : 0 < a := by dsimp [a]; positivity
  have haB : a * B = 1/2 := by dsimp [a]; field_simp
  let r := fun n : ℕ => max R 0 + 1 + (n:ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let E : ℕ → ContDiffBump (0 : Pos d) := fun n => ⟨r n,r n + 1,hr n,lt_add_one _⟩
  let C := fun (n : ℕ) (x : Pos d) => E n x
  have hC0 (n : ℕ) (x : Pos d) : 0 ≤ C n x := ContDiffBump.nonneg' _ _
  have hC1 (n : ℕ) (x : Pos d) : C n x ≤ 1 := ContDiffBump.le_one _
  have hCr (n : ℕ) {x : Pos d} (hx : ‖x‖ ≤ r n) : C n x = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rwa [Metric.mem_closedBall,dist_zero_right]
  have hCψ (n : ℕ) (x : Pos d) (hx : x ∈ tsupport ψ) : C n x = 1 := by
    apply hCr
    have h := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    dsimp [r]; linarith [le_max_left R 0, show (0:ℝ) ≤ n from by positivity]
  have hCpt (z : Phase d) : Tendsto (fun n => C n z.1 * q z) atTop (𝓝 (q z)) := by
    have he : ∀ᶠ n : ℕ in atTop, ‖z.1‖ ≤ r n := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z.1‖] with n hn
      dsimp [r]; linarith [le_max_right R 0]
    exact tendsto_const_nhds.congr' (he.mono (fun n hn => by change q z = C n z.1*q z; rw [hCr n hn,one_mul]))
  have hCm (n : ℕ) : AEStronglyMeasurable (fun z : Phase d => C n z.1*q z) volume :=
    ((E n).continuous.comp continuous_fst).aestronglyMeasurable.mul hq.2.1.aestronglyMeasurable
  have hCI (n : ℕ) : Integrable (fun z : Phase d => C n z.1*q z) :=
    hq.2.1.mono' (hCm n) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hC0 _ _) (hq.1 z))]
      exact mul_le_of_le_one_left (hq.1 z) (hC1 _ _))
  have hlim : Tendsto (fun n => ∫ z, C n z.1*q z) atTop (𝓝 1) := by
    rw [← hq.2.2]
    refine tendsto_integral_of_dominated_convergence q hCm hq.2.1 (fun n => ae_of_all _ (fun z => ?_))
      (ae_of_all _ hCpt)
    rw [Real.norm_of_nonneg (mul_nonneg (hC0 _ _) (hq.1 z))]
    exact mul_le_of_le_one_left (hq.1 z) (hC1 _ _)
  let m := ∫ z, ψ z.1*q z
  have hm : 0 < a*m := mul_pos ha hS
  obtain ⟨n,hn⟩ := (hlim.eventually (eventually_gt_nhds (show 1-a*m < 1 by linarith))).exists
  let χ := C n
  let φ := fun x => a*ψ x + χ x/2
  have hχ : ContDiff ℝ ∞ χ := (E n).contDiff
  have hχK : HasCompactSupport χ := (E n).hasCompactSupport
  refine ⟨φ,χ,a,a*m/2,ha,half_pos hm,(contDiff_const.mul hψ).add (hχ.div_const _),
    hψc.mul_left.add (hχK.mono (fun x hx => by
      change χ x ≠ 0
      intro he
      exact hx (by change χ x / 2 = 0; rw [he]; norm_num))),?_,hχ,hχK,
    (fun x => ⟨hC0 n x,hC1 n x⟩),rfl,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport ψ
    · have hχx := hCψ n x hx
      have hav : |a*ψ x| ≤ 1/2 := by
        rw [abs_mul,abs_of_pos ha,← haB]
        exact mul_le_mul_of_nonneg_left ((hM x hx).trans (by dsimp [B]; linarith [le_max_left M 0])) ha.le
      obtain ⟨h₁,h₂⟩ := abs_le.mp hav
      dsimp only [φ,χ]; rw [hχx]; constructor <;> linarith
    · dsimp only [φ]; rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_add]
      exact ⟨by linarith [hC0 n x],by linarith [hC1 n x]⟩
  · have hψI : Integrable (fun z : Phase d => ψ z.1*q z) :=
      hq.2.1.norm.const_mul B |>.mono'
        ((hψ.continuous.comp continuous_fst).aestronglyMeasurable.mul hq.2.1.aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          by_cases hz : z.1 ∈ tsupport ψ
          · exact (hM z.1 hz).trans (by dsimp [B]; linarith [le_max_left M 0])
          · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]; exact hB.le)
    have he (z : Phase d) : φ z.1*q z = a*(ψ z.1*q z)+(1/2)*(χ z.1*q z) := by
      dsimp [φ]; ring
    simp_rw [he]
    rw [integral_add (hψI.const_mul _) ((hCI n).const_mul _), integral_const_mul,integral_const_mul]
    linarith

end KineticRiesz.Impl.LaneH.SlowUltra
