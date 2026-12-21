module
public import KineticRiesz.Impl.LaneA.ThClassSubmult
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A projection estimate for the smoothing body via Fubini and translation.
No choice of lifts measurable as a function of the projection is needed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal Pointwise
namespace KineticRiesz.Pro.Class

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]

theorem slice_bound {A D : Set E} (hD : MeasurableSet D) {P : E → F} (hm : Measurable P)
    (hp : ∀ x y, P (x+y) = P x + P y) {r : ℝ}
    (hlift : ∀ y : F, ‖y‖ < r → ∃ w : E, P w = y ∧ ∀ x ∈ A, x + w ∈ D)
    {B : Set F} (hB : MeasurableSet B) :
    μ (A ∩ P ⁻¹' B) * ν (ball 0 r) ≤ ν B * μ D := by
  let S : Set (E × F) := {p | p.1 ∈ D ∧ P p.1 + p.2 ∈ B}
  have hmS : MeasurableSet S := (measurable_fst hD).inter
    (((hm.comp measurable_fst).add measurable_snd) hB)
  calc
    _ = ∫⁻ _y in ball (0 : F) r, μ (A ∩ P ⁻¹' B) ∂ν := by rw [setLIntegral_const]
    _ ≤ (μ.prod ν) S := by
      rw [Measure.prod_apply_symm hmS]
      refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := ball (0:F) r)) le_rfl)
      apply setLIntegral_mono' measurableSet_ball
      intro y hy
      obtain ⟨w, hw, hadd⟩ := hlift (-y) (by simpa [mem_ball] using hy)
      rw [← measure_preimage_add_right μ w ((fun x => (x,y)) ⁻¹' S)]
      refine measure_mono fun x hx => ⟨hadd x hx.1, ?_⟩
      show P (x + w) + y ∈ B
      rw [hp,hw, neg_add_cancel_right]
      exact hx.2
    _ = _ := by
      rw [Measure.prod_apply hmS]
      have he (x : E) : ν (Prod.mk x ⁻¹' S) = D.indicator (fun _ => ν B) x := by
        by_cases hx : x ∈ D
        · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' S = (fun y => P x + y) ⁻¹' B by
            ext y; simp [S,hx], measure_preimage_add]
        · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' S = ∅ by ext y; simp [S,hx], measure_empty]
      simp_rw [he]
      rw [lintegral_indicator hD, setLIntegral_const]

def pad (D : ℕ) : ℝ := 1 / ((D : ℝ) + 1)
lemma pad_pos (D : ℕ) : 0 < pad D := by unfold pad; positivity

lemma pad_pow_le (D : ℕ) : (1 + 2 * pad D)^D ≤ Real.exp 2 := by
  have h : 0 < pad D := pad_pos D
  calc
    _ ≤ Real.exp (2 * pad D) ^ D := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = Real.exp (D * (2 * pad D)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold pad
      field_simp
      linarith

theorem large_ball_vol (G : E → ℝ) (hs : ∀ a x, G (a • x) = |a| * G x) (t : ℝ) :
    μ {x | G x ≤ (1 + 2 * pad (finrank ℝ E)) * t} ≤
      ENNReal.ofReal (Real.exp 2) * μ {x | G x ≤ t} := by
  let c := 1 + 2 * pad (finrank ℝ E)
  have hc : 0 < c := by have := pad_pos (finrank ℝ E); unfold c; positivity
  have hsub : {x | G x ≤ c * t} ⊆ c • {x | G x ≤ t} := by
    intro x hx
    refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc.ne' _⟩
    show G (c⁻¹ • x) ≤ t
    rw [hs, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact hx
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_smul, abs_of_pos (pow_pos hc _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pad_pow_le _)) _

end KineticRiesz.Pro.Class
