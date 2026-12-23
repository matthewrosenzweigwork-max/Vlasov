module

public import KineticRiesz.Pro.AngRegular
public import KineticRiesz.Pro.AngTonelli
public import KineticRiesz.Pro.AngVisit

/-! Along transverse trajectories the omitted field costs a bounded amount
independent of the derivative estimate being bootstrapped. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

theorem ang_decomp_le (hs0 : 0 ≤ s) (hs : s+1 < d) {m : ℝ} (hm : 1/2 ≤ m)
    {f g V W : Phase d → ℝ}
    (hf : FieldOK f) (hV : FieldOK V) (hW : FieldOK W)
    (hg : ∀ z, g z = m⁻¹ * (f z + V z - W z))
    (x : Pos d) {L H : ℝ} (hf' : ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤ L)
    (hV' : ‖fderiv ℝ (rieszFieldSmooth s V) x‖ ≤ 1)
    (hW' : ‖fderiv ℝ (rieszFieldSmooth s W) x‖ ≤ H) :
    ‖fderiv ℝ (rieszFieldSmooth s g) x‖ ≤ 2 * (L + 1 + H) := by
  let F := fun z => 1 * f z + 1 * V z
  have hF : FieldOK F := hf.lin2 hV 1 1
  have hge : g = fun z => m⁻¹ * F z + (-m⁻¹) * W z := by
    funext z
    rw [hg]; unfold F; ring
  have hEq := field_lin2 hs0 hs hf hV 1 1
  change rieszFieldSmooth s F = _ at hEq
  rw [one_smul,one_smul] at hEq
  have hd : ∀ {u : Phase d → ℝ}, FieldOK u → DifferentiableAt ℝ (rieszFieldSmooth s u) x :=
    fun h => (h.contDiff_field hs0 hs).differentiable one_ne_zero x
  have hm0 : 0 < m := by linarith
  have hm2 : m⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hm0]; linarith
  rw [hge,field_lin2 hs0 hs hF hW,fderiv_add ((hd hF).const_smul _) ((hd hW).const_smul _),
    fderiv_const_smul (hd hF),fderiv_const_smul (hd hW),hEq,fderiv_add (hd hf) (hd hV)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hm0.le),mul_add]
  exact add_le_add (mul_le_mul hm2 ((norm_add_le _ _).trans (add_le_add hf' hV'))
    (norm_nonneg _) zero_le_two) (mul_le_mul hm2 hW' (norm_nonneg _) zero_le_two)

def angBudget (d q : ℕ) (s M C T A c L : ℝ) : ℝ :=
  2 * (T * (L + 1) +
    (angCoeff d s M * (T * C + visitC q T A c * C) +
     angCoeff d s M * (c/2/2) ^ ((d : ℝ) - (s + 2)) * (T * (2 * C))))

theorem angBudget_nonneg (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hM : 0 ≤ M) (q : ℕ) {C T A c L : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hc : 0 < c) (hL : 0 ≤ L) :
    0 ≤ angBudget d q s M C T A c L := by
  have := angCoeff_nonneg hs0 hs hs' hM
  have := visitC_nonneg q T A hc
  unfold angBudget
  positivity

theorem ang_budget_arith {p C J : ℝ} (hp : 0 ≤ p + 1/2) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    C * ε ^ p * (J * Real.sqrt ε) ≤ C * J := by
  rw [Real.sqrt_eq_rpow, mul_mul_mul_comm, ← Real.rpow_add hε]
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hε.le hε1 hp)


theorem ang_path_bound (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hγ : s + 2 - (d : ℝ) < 1/2) {hq : 2*q ≤ d}
    (hM : ∀ y, ‖fderiv ℝ (sbump d) y‖ ≤ M)
    {C T A c L b m : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hbT : b ≤ T)
    (hA : 0 ≤ A) (hc : 0 < c) (hL : 0 ≤ L) (hm : 1/2 ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεc : 2 * ε ≤ c/2) (hεs : Real.sqrt ε ≤ c/2)
    {x v : ℝ → Pos d} (hx : Continuous x) (hp : PlanePaths hq b c A x v)
    {f g V W : ℝ → Phase d → ℝ}
    (hint : IntervalIntegrable (fun t => ‖fderiv ℝ (rieszFieldSmooth s (g t)) (x t)‖) volume 0 b)
    (hdata : ∀ t ∈ Icc 0 b,
      FieldOK (f t) ∧ FieldOK (V t) ∧ FieldOK (W t) ∧
      (∀ z, g t z = m⁻¹ * (f t z + V t z - W t z)) ∧
      ‖fderiv ℝ (rieszFieldSmooth s (f t)) (x t)‖ ≤ L ∧
      ‖fderiv ℝ (rieszFieldSmooth s (V t)) (x t)‖ ≤ 1 ∧
      ∀ y, let w := spatialDensity (W t)
           |w y| + ε * ‖fderiv ℝ w y‖ ≤ C ∧
           ((∀ k, Real.sqrt ε ≤ ‖pvec hq k y‖) → |w y| + ε * ‖fderiv ℝ w y‖ ≤ C * Real.sqrt ε)) :
    ∫ t in (0:ℝ)..b, ‖fderiv ℝ (rieszFieldSmooth s (g t)) (x t)‖ ≤ angBudget d q s M C T A c L := by
  let B := visitEnv hq C ε x
  have hBm := visitEnv_measurable hq C ε hx
  have hBb := visitEnv_bounded hq hC hε1 x
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hI := ang_integrable hs0 hs hs' hM0 hε hBm hBb
  have hT := hb.trans hbT
  have hD := angCoeff_nonneg hs0 hs hs' hM0
  have hJ : 0 ≤ T * C + visitC q T A c * C := by have := visitC_nonneg q T A hc; positivity
  obtain ⟨hE,hEl⟩ := ang_time_le hs0 hs hs' hM0 hε hBm hBb hb hbT hεc
    (mul_nonneg hJ (Real.sqrt_nonneg _)) (visitEnv_integral hc hA hb hbT hC hp hεs hx)
  have hEl' := hEl.trans (add_le_add_left
    (ang_budget_arith (p := (d : ℝ) - (s+2)) (by linarith) hD hJ hε hε1) _)
  have hU : IntervalIntegrable (fun t => 2 * (L + 1 + angEnvelope s M ε B t)) volume 0 b :=
    (intervalIntegrable_const.add hE).const_mul _
  refine (intervalIntegral.integral_mono_on hb hint hU ?_).trans ?_
  swap
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hE,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hbT (by positivity)) hEl')
      zero_le_two
  · intro t ht
    obtain ⟨hf,hV,hW,hg,hf',hV',hw⟩ := hdata t ht
    exact ang_decomp_le hs0 hs hm hf hV hW hg _ hf' hV'
      (ang_grad_bound hs0 hs hε hM hW (x t) (B t) (fun y =>
        visitEnv_le hq hC (hw (x t - y))) (hI t))

end KineticRiesz.Impl.LaneE.C4
