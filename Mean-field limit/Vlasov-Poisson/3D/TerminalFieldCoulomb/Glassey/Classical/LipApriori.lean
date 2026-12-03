import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.SupportApriori

/-!
# A priori Lipschitz bound (Glassey (4.28)–(4.34)) — first pieces

Graph nodes `g_density_derivative`, `g_field_derivative` (consumption), toward `hlip`.

Route for (6d) (chosen to avoid continuity of a sup-defined Lipschitz constant): the coefficient
is `k(r) = sup_{‖x‖ ≤ ρ} ‖DE(r, x)‖` over a (solution-dependent, qualitative) ball containing all
relevant characteristics on `[0, T]`; `k` is CONTINUOUS (`IsCompact.continuous_sSup`, `DE` jointly
continuous), so `y(t) = ∫₀ᵗ k` is `C¹`, the flow Grönwall below applies with the continuous
coefficient `1 + k`, and `ln*` of `exp(t + y)` is linear in `y`, so the bound from
`Analytic.field_derivative_lipschitz` closes as `y ≤ A t + B ∫ y`, handled by
`Analytic.log_gronwall_bound` (whose constants do not see the radius `ρ`).

* `norm_le_mul_exp_integral`: (6a) Grönwall with a continuous time-dependent coefficient, backwards
  in time: `‖Δ'‖ ≤ c ‖Δ‖` on `[0, t]` ⇒ `‖Δ(0)‖ ≤ ‖Δ(t)‖ exp(∫₀ᵗ c)`.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function Real
open scoped ENNReal NNReal

/-- **(6a)** Backward Grönwall with a continuous coefficient. -/
theorem norm_le_mul_exp_integral {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Δ Δ' : ℝ → G} {c : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : Continuous c)
    (hΔ : ∀ s, HasDerivAt Δ (Δ' s) s) (hb : ∀ s ∈ Icc 0 t, ‖Δ' s‖ ≤ c s * ‖Δ s‖) :
    ‖Δ 0‖ ≤ ‖Δ t‖ * Real.exp (∫ s in (0 : ℝ)..t, c s) := by
  set Ig : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, c r with hIg
  have hIgd : ∀ s, HasDerivAt Ig (c s) s := fun s =>
    (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  set ψ : ℝ → ℝ := fun s => ‖Δ s‖ ^ 2 * Real.exp (2 * Ig s) with hψ
  have hψd : ∀ s, HasDerivAt ψ ((2 * inner ℝ (Δ s) (Δ' s)) * Real.exp (2 * Ig s) +
      ‖Δ s‖ ^ 2 * (Real.exp (2 * Ig s) * (2 * c s))) s := fun s =>
    (hΔ s).norm_sq.mul (((hIgd s).const_mul 2).exp)
  have hmono : MonotoneOn ψ (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s _ => (hψd s).continuousAt.continuousWithinAt) (fun s _ => (hψd s).hasDerivWithinAt)
      (fun s hs => ?_)
    rw [interior_Icc] at hs
    have h1 := hb s (Ioo_subset_Icc_self hs)
    have h2 : -(‖Δ s‖ * ‖Δ' s‖) ≤ inner ℝ (Δ s) (Δ' s) := by
      have := abs_real_inner_le_norm (Δ s) (Δ' s)
      linarith [neg_abs_le (inner ℝ (Δ s) (Δ' s))]
    have h3 : ‖Δ s‖ * ‖Δ' s‖ ≤ ‖Δ s‖ * (c s * ‖Δ s‖) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have hE := Real.exp_pos (2 * Ig s)
    have : 0 ≤ 2 * inner ℝ (Δ s) (Δ' s) + ‖Δ s‖ ^ 2 * (2 * c s) := by nlinarith
    nlinarith
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [hψ, hIg, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at hle
  have hsq : ‖Δ 0‖ ^ 2 ≤ (‖Δ t‖ * Real.exp (∫ s in (0 : ℝ)..t, c s)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    convert hle using 3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- The coefficient `k(s) = sup_{‖x‖ ≤ ρ} ‖DE(s, x)‖`. -/
noncomputable def derivSup (DE : ℝ → Space → Space →L[ℝ] Space) (ρ s : ℝ) : ℝ :=
  sSup ((fun x => ‖DE s x‖) '' closedBall (0 : Space) ρ)

theorem continuous_derivSup (hE : IsC1SpaceField E DE) (ρ : ℝ) : Continuous (derivSup DE ρ) :=
  (isCompact_closedBall (0 : Space) ρ).continuous_sSup (f := fun s x => ‖DE s x‖)
    (continuous_norm.comp hE.continuous_deriv)

theorem norm_deriv_le_derivSup (hE : IsC1SpaceField E DE) {ρ s : ℝ} {x : Space}
    (hx : x ∈ closedBall (0 : Space) ρ) : ‖DE s x‖ ≤ derivSup DE ρ s :=
  le_csSup ((isCompact_closedBall (0 : Space) ρ).image
    (continuous_norm.comp (hE.continuous_deriv.comp (continuous_const.prodMk continuous_id)))
    |>.bddAbove) (mem_image_of_mem _ hx)

theorem norm_field_sub_le (hE : IsC1SpaceField E DE) {ρ s : ℝ} {x x' : Space}
    (hx : x ∈ closedBall (0 : Space) ρ) (hx' : x' ∈ closedBall (0 : Space) ρ) :
    ‖E s x - E s x'‖ ≤ derivSup DE ρ s * ‖x - x'‖ :=
  (convex_closedBall (0 : Space) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hE.hasFDerivAt s y).hasFDerivWithinAt)
    (fun _ hy => norm_deriv_le_derivSup hE hy) hx' hx

/-- **(6a) for a pair of characteristics** staying in `‖x‖ ≤ ρ` on `[0, t]`. -/
theorem norm_flow_sub_le (hE : IsC1SpaceField E DE) {ρ t : ℝ} (ht : 0 ≤ t) (z z' : Phase)
    (hz : ∀ s ∈ Icc 0 t, ‖(hE.isC1Field.lip.flow t z s).pos‖ ≤ ρ)
    (hz' : ∀ s ∈ Icc 0 t, ‖(hE.isC1Field.lip.flow t z' s).pos‖ ≤ ρ) :
    ‖hE.isC1Field.lip.flow t z 0 - hE.isC1Field.lip.flow t z' 0‖ ≤
      ‖z - z'‖ * Real.exp (∫ s in (0 : ℝ)..t, (1 + derivSup DE ρ s)) := by
  set b := hE.isC1Field.lip
  have h := norm_le_mul_exp_integral (Δ := fun s => b.flow t z s - b.flow t z' s)
    (Δ' := fun s => charField E s (b.flow t z s) - charField E s (b.flow t z' s))
    (c := fun s => 1 + derivSup DE ρ s) ht (continuous_const.add (continuous_derivSup hE ρ))
    (fun s => (b.hasDerivAt_flow t z s).sub (b.hasDerivAt_flow t z' s)) (fun s hs => ?_)
  · simpa only [b.flow_self] using h
  set w := b.flow t z s
  set w' := b.flow t z' s
  have hx := mem_closedBall_zero_iff.2 (hz s hs)
  have hx' := mem_closedBall_zero_iff.2 (hz' s hs)
  have h1 := norm_field_sub_le hE (s := s) hx hx'
  have h2 : ‖w.pos - w'.pos‖ ≤ ‖w - w'‖ := by rw [← pos_sub]; exact norm_pos_le _
  have h3 : ‖w.vel - w'.vel‖ ≤ ‖w - w'‖ := by rw [← vel_sub]; exact norm_vel_le _
  have hk : 0 ≤ derivSup DE ρ s := (norm_nonneg (DE s 0)).trans
    (norm_deriv_le_derivSup hE (mem_closedBall_self ((norm_nonneg _).trans (hz s hs))))
  show ‖charField E s w - charField E s w'‖ ≤ (1 + derivSup DE ρ s) * ‖w - w'‖
  simp only [charField, phase_sub]
  refine (norm_phase_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

end TerminalFieldCoulomb.Glassey
