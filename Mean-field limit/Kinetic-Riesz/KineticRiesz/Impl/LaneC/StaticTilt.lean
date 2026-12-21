module

public import KineticRiesz.Impl.LaneC.EnergyNorm
public import KineticRiesz.Impl.LaneC.TiltEstimates

/-! Uniform control for arbitrary inverse temperatures up to B. Only the
centered singular remainder needs to be small, after scaling by 2β. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {L T : X → X → ℝ} {p : X → ℝ} {I : ℝ}

def offset (D P I : ℝ) := |D| + |P| + |I|

theorem static_tilt {D P b B : ℝ}
    (hL : Centered μ L) (ht : pairTest L) (hd : ∀ x, L x x ≤ D)
    (hT : Centered μ T) (hs : Small μ (fun x y => -(2*b) * T x y) (1/16))
    (hi : Integrable p μ) (hI : (∫ x, p x ∂μ) = I) (hp : ∀ x, p x ≤ P)
    (hb : 0 ≤ b) (hB : b ≤ B)
    {f : (Fin N → X) → ℝ}
    (hz : N = 0 → ∀ᵐ z ∂iid μ N, f z = 0)
    (he : 0 < N → ∀ᵐ z ∂iid μ N, f z = -b * normD L T p I z) :
    Tilt.Control (iid μ N) f (Real.exp (2*B*offset D P I) * Real.exp 1) (B * |I|) := by
  let A := offset D P I
  have hA : 0 ≤ A := by unfold A offset; positivity
  have hB0 := hb.trans hB
  rcases Nat.eq_zero_or_pos N with hzero | hN
  · have h0 : f =ᵐ[iid μ N] fun _ => 0 := hz hzero
    have h1 : (fun z => Real.exp (f z) ^ 2) =ᵐ[iid μ N] fun _ => (1 : ℝ) := by
      filter_upwards [h0] with z h using by simp [h]
    refine ⟨(integrable_const _).congr h0.symm, ?_, (integrable_const _).congr h1.symm, ?_⟩
    · rw [integral_congr_ae h0, integral_zero]
      exact neg_nonpos.mpr (by positivity)
    · rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul, ← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by change 0 ≤ 2*B*A + 1; positivity)
  obtain ⟨hint,hmean⟩ := normD_mean hL hT hi hI hN
  have hf : Integrable f (iid μ N) := (hint.const_mul (-b)).congr (Filter.EventuallyEq.symm (he hN))
  have havg : -(B * |I|) ≤ ∫ z, f z ∂iid μ N := by
    rw [integral_congr_ae (he hN), integral_const_mul, hmean]
    nlinarith [neg_le_abs I, abs_nonneg I, mul_le_mul_of_nonneg_right hB (abs_nonneg I),
      mul_nonneg hb (abs_nonneg I)]
  let W := fun x y => -(2*b) * T x y
  let G := fun z : Fin N → X => Real.exp (2*B*A) * Real.exp ((N : ℝ)⁻¹ * pairs W z)
  have hg : Integrable G (iid μ N) :=
    (hs.weightInt (show 0 ≤ (N : ℝ)⁻¹ by positivity) N).const_mul _
  have hdom : ∀ᵐ z ∂iid μ N, Real.exp (f z) ^ 2 ≤ G z := by
    filter_upwards [he hN] with z h
    have hK : D + P - I / 2 ≤ A := by
      unfold A offset
      linarith [le_abs_self D,le_abs_self P,neg_le_abs I,abs_nonneg I]
    have H := normD_bound (T := T) (b := 2*b) (B := 2*B) hN hL ht hd hp
      (by positivity) (by linarith) hK hA z
    unfold G W
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, h]
    linarith
  have hi2 : Integrable (fun z => Real.exp (f z) ^ 2) (iid μ N) := by
    refine hg.mono' ((Real.continuous_exp.comp_aestronglyMeasurable
      hf.aestronglyMeasurable).pow 2) ?_
    filter_upwards [hdom] with z h
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h
  refine ⟨hf,havg,hi2,(integral_mono_ae hi2 hg hdom).trans ?_⟩
  unfold G
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hs.uniform N) (Real.exp_pos _).le

end KineticRiesz.Impl.LaneC.Elimination
