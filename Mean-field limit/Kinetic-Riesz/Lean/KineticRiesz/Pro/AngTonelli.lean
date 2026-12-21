module

public import KineticRiesz.Pro.AngKernel

/-! A time majorant for the omitted field. Integrating first along the shifted
path keeps the exceptional time bound uniform in the convolution variable. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

def angEnvelope (s M ε : ℝ) (B : ℝ → Pos d → ℝ) (t : ℝ) : ℝ :=
  ∫ y, angK s M ε y * B t y

theorem ang_integrable (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hM : 0 ≤ M) (hε : 0 < ε) {B : ℝ → Pos d → ℝ} {C : ℝ}
    (hm : Measurable (Function.uncurry B)) (hB : ∀ t y, 0 ≤ B t y ∧ B t y ≤ C)
    (t : ℝ) : Integrable (fun y => angK s M ε y * B t y) := by
  have hi := (angK_integral hs0 hs hs' hε M).1
  have hb : Measurable (B t) := hm.comp (measurable_const.prodMk measurable_id)
  refine (hi.mul_const C).mono' ((measurable_angK s M ε).mul hb).aestronglyMeasurable
    (ae_of_all _ (fun y => ?_))
  have hk := angK_nonneg hs0 hM hε y
  rw [Real.norm_of_nonneg (mul_nonneg hk (hB t y).1)]
  exact mul_le_mul_of_nonneg_left (hB t y).2 hk

theorem ang_prod_integrable (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hM : 0 ≤ M) (hε : 0 < ε) {B : ℝ → Pos d → ℝ} {C : ℝ}
    (hm : Measurable (Function.uncurry B)) (hB : ∀ t y, 0 ≤ B t y ∧ B t y ≤ C)
    (b : ℝ) : Integrable (fun p : ℝ × Pos d => angK s M ε p.2 * B p.1 p.2)
      ((volume.restrict (Ioc (0 : ℝ) b)).prod volume) := by
  have hi := (angK_integral hs0 hs hs' hε M).1
  have ht : Integrable (fun _ => C) (volume.restrict (Ioc (0 : ℝ) b)) := integrable_const C
  refine (ht.mul_prod hi).mono' (((measurable_angK s M ε).comp measurable_snd).mul hm).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  have hk := angK_nonneg hs0 hM hε p.2
  rw [Real.norm_of_nonneg (mul_nonneg hk (hB p.1 p.2).1)]
  exact (mul_le_mul_of_nonneg_left (hB p.1 p.2).2 hk).trans_eq (mul_comm _ _)

theorem ang_time_le (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hM : 0 ≤ M) (hε : 0 < ε) {B : ℝ → Pos d → ℝ} {C : ℝ}
    (hm : Measurable (Function.uncurry B)) (hB : ∀ t y, 0 ≤ B t y ∧ B t y ≤ C)
    {r b T J : ℝ} (hb : 0 ≤ b) (hbT : b ≤ T) (hεr : 2 * ε ≤ r) (hJ : 0 ≤ J)
    (hsmall : ∀ y, ‖y‖ ≤ r → ∫ t in Ioc (0 : ℝ) b, B t y ≤ J) :
    IntervalIntegrable (angEnvelope s M ε B) volume 0 b ∧
    ∫ t in (0 : ℝ)..b, angEnvelope s M ε B t ≤
      angCoeff d s M * ε ^ ((d : ℝ) - (s + 2)) * J +
      angCoeff d s M * (r / 2) ^ ((d : ℝ) - (s + 2)) * (T * C) := by
  have hC := (hB 0 0).1.trans (hB 0 0).2
  have hT := hb.trans hbT
  have hr : 0 < r := by linarith
  have hr2 : 0 < r/2 := by linarith
  have hi := ang_prod_integrable hs0 hs hs' hM hε hm hB b
  have hsw := integral_integral_swap (f := fun t y => angK s M ε y * B t y) hi
  obtain ⟨hi1,he1⟩ := angK_integral hs0 hs hs' hε M
  obtain ⟨hi2,he2⟩ := angK_integral hs0 hs hs' hr2 M
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hi.integral_prod_left,?_⟩
  unfold angEnvelope
  rw [intervalIntegral.integral_of_le hb, hsw, ← he1, ← he2, ← integral_mul_const,
    ← integral_mul_const, ← integral_add (hi1.mul_const J) (hi2.mul_const _)]
  refine integral_mono hi.integral_prod_right ((hi1.mul_const J).add (hi2.mul_const _)) ?_
  intro y
  dsimp only
  rw [integral_const_mul]
  have h1 := angK_nonneg hs0 hM hε y
  have h2 := angK_nonneg hs0 hM hr2 y
  by_cases hy : ‖y‖ ≤ r
  · exact (mul_le_mul_of_nonneg_left (hsmall y hy) h1).trans
      (le_add_of_nonneg_right (by positivity))
  · have hm' : Measurable (fun t => B t y) := hm.comp (measurable_id.prodMk measurable_const)
    have ht : Integrable (fun _ => C) (volume.restrict (Ioc (0 : ℝ) b)) := integrable_const C
    have hi' : Integrable (fun t => B t y) (volume.restrict (Ioc (0 : ℝ) b)) :=
      ht.mono' hm'.aestronglyMeasurable (ae_of_all _ (fun t => by
        rw [Real.norm_of_nonneg (hB t y).1]; exact (hB t y).2))
    have hle := integral_mono hi' ht (fun t => (hB t y).2)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hb, sub_zero, smul_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle h1).trans ((mul_le_mul
      (angK_far hr hεr s M y (not_le.mp hy)) (mul_le_mul_of_nonneg_right hbT hC)
      (by positivity) h2).trans (le_add_of_nonneg_left (by positivity)))

end KineticRiesz.Impl.LaneE.C4
