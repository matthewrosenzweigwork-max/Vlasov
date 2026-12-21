module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2


/-!
# lem:est LE-8d, part 1 (lane AH, helper for lane A): weighted second-order bounds for the second variation

Source of the target: Workers/A/shared/LE8d_hier.lean.txt (sha256 790b6d95). Provenance of the route: the second
variation `Ψ` and the first variation `Φ` of the reversed flow come from `IsC1FieldM.flow_c2`; the three bounds
(`psi_bound`, `dphi_bound`, `dpsi_bound`) are Volterra-Gronwall estimates (`vol_bound`) with the exponentially
decaying source `e^{-bσ}` that results from running the reversed flow from time `t` (largest weights first).
All constants depend only on `L`, `t` (through `exp (L * t)`), never on `b`, `a₂`, `a₃` except as displayed.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace KineticRiesz.Impl.LaneAH.LemEstHier

open KineticRiesz.Impl.Holtsmark

/-- `∫₀^ρ e^{-bσ} ≤ 1/b`. -/
theorem int_exp_neg_le {b ρ : ℝ} (hb : 0 < b) :
    ∫ σ in (0 : ℝ)..ρ, Real.exp (-(b * σ)) ≤ 1 / b := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) ρ,
      HasDerivAt (fun σ : ℝ => -(Real.exp (-(b * σ))) / b) (Real.exp (-(b * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun σ : ℝ => -(b * σ)) (-b) x := by
      have := (hasDerivAt_id x).const_mul (-b)
      convert this using 1
      · funext σ; simp
      · simp
    have h2 := (h1.exp).neg.div_const b
    convert h2 using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  have : 0 ≤ Real.exp (-(b * ρ)) := (Real.exp_pos _).le
  simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [show -Real.exp (-(b * ρ)) / b - -1 / b = (1 - Real.exp (-(b * ρ))) / b by ring]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

/-- Volterra-Gronwall with an exponentially decaying source. -/
theorem vol_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ξ F : ℝ → V}
    {t K G b : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G) (hb : 0 < b)
    (hΞ : Continuous Ξ)
    (heq : ∀ ρ ∈ Icc (0 : ℝ) t, Ξ ρ = ∫ σ in (0 : ℝ)..ρ, F σ)
    (hF : ∀ σ ∈ Icc (0 : ℝ) t, ‖F σ‖ ≤ K * ‖Ξ σ‖ + G * Real.exp (-(b * σ))) :
    ∀ ρ ∈ Icc (0 : ℝ) t, ‖Ξ ρ‖ ≤ G / b * Real.exp (K * ρ) := by
  refine gronwall_integral (A := G / b) hK hΞ.norm.continuousOn (fun ρ hρ => ?_)
  have hi1 : IntervalIntegrable (fun σ => K * ‖Ξ σ‖) volume 0 ρ :=
    (continuous_const.mul hΞ.norm).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun σ => G * Real.exp (-(b * σ))) volume 0 ρ :=
    (by fun_prop : Continuous fun σ : ℝ => G * Real.exp (-(b * σ))).intervalIntegrable _ _
  have h1 : ‖Ξ ρ‖ ≤ ∫ σ in (0 : ℝ)..ρ, (K * ‖Ξ σ‖ + G * Real.exp (-(b * σ))) := by
    rw [heq ρ hρ]
    exact intervalIntegral.norm_integral_le_of_norm_le hρ.1
      (Eventually.of_forall fun σ hσ => hF σ ⟨hσ.1.le, hσ.2.trans hρ.2⟩) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left (int_exp_neg_le (ρ := ρ) hb) hG
  have h4 : G * (1 / b) = G / b := by ring
  linarith

/-- A derivative bound gives a Lipschitz bound for the (operator-valued) derivative. -/
theorem lip_of_bound {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Dh : B → B →L[ℝ] B} {Dh2 : B → B →L[ℝ] (B →L[ℝ] B)} {c : ℝ}
    (hd : ∀ y, HasFDerivAt Dh (Dh2 y) y) (hb : ∀ y, ‖Dh2 y‖ ≤ c) (y y' : B) :
    ‖Dh y - Dh y'‖ ≤ c * ‖y - y'‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := Dh) (f' := Dh2)
    (s := univ) (C := c) (fun x _ => (hd x).hasFDerivWithinAt)
    (fun x _ => hb x) convex_univ (mem_univ y') (mem_univ y)

/-- `‖A k h‖ ≤ ‖A‖ ‖k‖ ‖h‖` for a bilinear operator. -/
theorem norm_bil_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (A : B →L[ℝ] (B →L[ℝ] B)) (k h : B) : ‖A k h‖ ≤ ‖A‖ * ‖k‖ * ‖h‖ :=
  ((A k).le_opNorm h).trans (mul_le_mul_of_nonneg_right (A.le_opNorm k) (norm_nonneg _))


/-- The data for the hierarchy estimate on a horizon `[0,t]`: a field `Hh` with `C¹` and `C²` data, the
exponential bounds on `D²`, a family of solutions `u` and the first and second variations `Φ`, `Ψ`. -/
structure Setup {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ B] (Hh : ℝ → B → B) (Dh : ℝ → B → B →L[ℝ] B)
    (Dh2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)) (L t b a₂ a₃ : ℝ) (u : B → ℝ → B)
    (Φ : B → ℝ → B →L[ℝ] B) (Ψ : B → ℝ → B →L[ℝ] (B →L[ℝ] B)) : Prop where
  hF : IsC1FieldM Hh Dh L
  ht : 0 ≤ t
  hb : 1 ≤ b
  ha₂ : 0 ≤ a₂
  ha₃ : 0 ≤ a₃
  hDh : ∀ r y, HasFDerivAt (Dh r) (Dh2 r y) y
  hd2 : ∀ r ∈ Icc (0 : ℝ) t, ∀ y, ‖Dh2 r y‖ ≤ a₂ * Real.exp (b * (t - r))
  hd3 : ∀ r ∈ Icc (0 : ℝ) t, ∀ y y', ‖Dh2 r y - Dh2 r y'‖ ≤
    a₃ * Real.exp (2 * b * (t - r)) * ‖y - y'‖
  huc : ∀ z, Continuous (u z)
  hulip : ∀ z z', ∀ ρ ∈ Icc (0 : ℝ) t, ‖u z ρ - u z' ρ‖ ≤ ‖z - z'‖ * Real.exp (L * ρ)
  hΦc : ∀ z, Continuous (Φ z)
  hΦe : ∀ z, ∀ ρ ∈ Icc (0 : ℝ) t,
    Φ z ρ = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..ρ, (Dh s (u z s)).comp (Φ z s)
  hΦb : ∀ z, ∀ ρ ∈ Icc (0 : ℝ) t, ‖Φ z ρ‖ ≤ Real.exp (L * ρ)
  hΨc : ∀ z, Continuous (Ψ z)
  hΨe : ∀ z, ∀ ρ ∈ Icc (0 : ℝ) t, ∀ k h : B, Ψ z ρ k h = ∫ s in (0 : ℝ)..ρ,
    (Dh2 s (u z s) (Φ z s k) (Φ z s h) + Dh s (u z s) (Ψ z s k h))
  hΨi : ∀ z, ∀ ρ ∈ Icc (0 : ℝ) t, ∀ k h : B, IntervalIntegrable (fun s =>
    (Dh2 s (u z s) (Φ z s k) (Φ z s h) + Dh s (u z s) (Ψ z s k h))) volume 0 ρ

section Bounds

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B] {Hh : ℝ → B → B} {Dh : ℝ → B → B →L[ℝ] B}
  {Dh2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)} {L t b a₂ a₃ : ℝ} {u : B → ℝ → B}
  {Φ : B → ℝ → B →L[ℝ] B} {Ψ : B → ℝ → B →L[ℝ] (B →L[ℝ] B)}

theorem exp_split (b t σ : ℝ) :
    Real.exp (b * (t - σ)) = Real.exp (b * t) * Real.exp (-(b * σ)) := by
  rw [← Real.exp_add]; congr 1; ring

theorem exp_split2 (b t σ : ℝ) :
    Real.exp (2 * b * (t - σ)) = Real.exp (b * t) ^ 2 * Real.exp (-(b * σ)) ^ 2 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

theorem exp_L_le {L t ρ : ℝ} (hL : 0 ≤ L) (hρ : ρ ≤ t) : Real.exp (L * ρ) ≤ Real.exp (L * t) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hρ hL)

theorem Setup.phi_apply (S : Setup Hh Dh Dh2 L t b a₂ a₃ u Φ Ψ) (z : B) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) t) (k : B) : ‖Φ z ρ k‖ ≤ Real.exp (L * t) * ‖k‖ :=
  ((Φ z ρ).le_opNorm k).trans (mul_le_mul_of_nonneg_right
    ((S.hΦb z ρ hρ).trans (exp_L_le S.hF.L_nonneg hρ.2)) (norm_nonneg _))


theorem Setup.psi_bound (S : Setup Hh Dh Dh2 L t b a₂ a₃ u Φ Ψ) (z k h : B) :
    ∀ ρ ∈ Icc (0 : ℝ) t, ‖Ψ z ρ k h‖ ≤
      Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) / b * (‖k‖ * ‖h‖) := by
  have hL := S.hF.L_nonneg
  have hb0 : 0 < b := by linarith [S.hb]
  have ha₂ := S.ha₂
  have hE1 : 0 ≤ Real.exp (L * t) := (Real.exp_pos _).le
  have hG : 0 ≤ a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * (‖k‖ * ‖h‖)) := by
    positivity
  have key := vol_bound (Ξ := fun ρ => Ψ z ρ k h)
    (F := fun σ => Dh2 σ (u z σ) (Φ z σ k) (Φ z σ h) + Dh σ (u z σ) (Ψ z σ k h)) (t := t) (K := L)
    (G := a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * (‖k‖ * ‖h‖))) hL hG hb0
    (((S.hΨc z).clm_apply continuous_const).clm_apply continuous_const)
    (fun ρ hρ => S.hΨe z ρ hρ k h) (fun σ hσ => ?_)
  · intro ρ hρ
    refine (key ρ hρ).trans ?_
    have h1 : Real.exp (L * ρ) ≤ Real.exp (L * t) := exp_L_le hL hρ.2
    calc a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * (‖k‖ * ‖h‖)) / b * Real.exp (L * ρ)
        ≤ a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * (‖k‖ * ‖h‖)) / b * Real.exp (L * t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity [S.ha₂])
      _ = _ := by ring
  · show ‖Dh2 σ (u z σ) (Φ z σ k) (Φ z σ h) + Dh σ (u z σ) (Ψ z σ k h)‖ ≤
      L * ‖Ψ z σ k h‖ + a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * (‖k‖ * ‖h‖)) *
        Real.exp (-(b * σ))
    refine (norm_add_le _ _).trans ((add_comm _ _).le.trans (add_le_add ?_ ?_))
    · refine ((Dh σ (u z σ)).le_opNorm _).trans ?_
      exact mul_le_mul_of_nonneg_right (S.hF.bound _ _) (norm_nonneg _)
    · refine (norm_bil_le _ _ _).trans ?_
      have h1 : ‖Dh2 σ (u z σ)‖ ≤ a₂ * (Real.exp (b * t) * Real.exp (-(b * σ))) := by
        rw [← exp_split]; exact S.hd2 σ hσ _
      have h2 := S.phi_apply z hσ k
      have h3 := S.phi_apply z hσ h
      have hE : 0 ≤ Real.exp (L * t) := hE1
      calc ‖Dh2 σ (u z σ)‖ * ‖Φ z σ k‖ * ‖Φ z σ h‖
          ≤ (a₂ * (Real.exp (b * t) * Real.exp (-(b * σ)))) * (Real.exp (L * t) * ‖k‖) *
              (Real.exp (L * t) * ‖h‖) := by gcongr
        _ = _ := by ring

theorem Setup.dphi_bound (S : Setup Hh Dh Dh2 L t b a₂ a₃ u Φ Ψ) (z z' : B) :
    ∀ ρ ∈ Icc (0 : ℝ) t, ‖Φ z ρ - Φ z' ρ‖ ≤
      Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) / b * ‖z - z'‖ := by
  have hL := S.hF.L_nonneg
  have hb0 : 0 < b := by linarith [S.hb]
  have hE1 : 0 ≤ Real.exp (L * t) := (Real.exp_pos _).le
  have hG : 0 ≤ a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * ‖z - z'‖) := by
    have := S.ha₂; positivity
  have hint : ∀ w : B, ∀ ρ : ℝ,
      IntervalIntegrable (fun s => (Dh s (u w s)).comp (Φ w s)) volume 0 ρ := fun w ρ =>
    intvl_comp (S.hF.meas_D (S.huc w)) (fun s => S.hF.bound _ _) (S.hΦc w) 0 ρ
  have key := vol_bound (Ξ := fun ρ => Φ z ρ - Φ z' ρ)
    (F := fun σ => (Dh σ (u z σ)).comp (Φ z σ) - (Dh σ (u z' σ)).comp (Φ z' σ)) (t := t) (K := L)
    (G := a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * ‖z - z'‖)) hL hG hb0
    ((S.hΦc z).sub (S.hΦc z'))
    (fun ρ hρ => by
      show Φ z ρ - Φ z' ρ = _
      rw [S.hΦe z ρ hρ, S.hΦe z' ρ hρ, intervalIntegral.integral_sub (hint z ρ) (hint z' ρ)]
      abel)
    (fun σ hσ => ?_)
  · intro ρ hρ
    refine (key ρ hρ).trans ?_
    have h1 : Real.exp (L * ρ) ≤ Real.exp (L * t) := exp_L_le hL hρ.2
    calc a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * ‖z - z'‖) / b * Real.exp (L * ρ)
        ≤ a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * ‖z - z'‖) / b * Real.exp (L * t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity [S.ha₂])
      _ = _ := by ring
  · show ‖(Dh σ (u z σ)).comp (Φ z σ) - (Dh σ (u z' σ)).comp (Φ z' σ)‖ ≤
      L * ‖Φ z σ - Φ z' σ‖ + a₂ * Real.exp (b * t) * (Real.exp (L * t) ^ 2 * ‖z - z'‖) *
        Real.exp (-(b * σ))
    have e : (Dh σ (u z σ)).comp (Φ z σ) - (Dh σ (u z' σ)).comp (Φ z' σ) =
        (Dh σ (u z σ)).comp (Φ z σ - Φ z' σ) +
          (Dh σ (u z σ) - Dh σ (u z' σ)).comp (Φ z' σ) := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (S.hF.bound _ _) (norm_nonneg _))
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hD : ‖Dh σ (u z σ) - Dh σ (u z' σ)‖ ≤
          a₂ * (Real.exp (b * t) * Real.exp (-(b * σ))) * ‖u z σ - u z' σ‖ := by
        have := lip_of_bound (S.hDh σ) (fun y => S.hd2 σ hσ y) (u z σ) (u z' σ)
        rwa [exp_split] at this
      have hu : ‖u z σ - u z' σ‖ ≤ ‖z - z'‖ * Real.exp (L * t) :=
        (S.hulip z z' σ hσ).trans (mul_le_mul_of_nonneg_left (exp_L_le hL hσ.2) (norm_nonneg _))
      have hΦ' : ‖Φ z' σ‖ ≤ Real.exp (L * t) := (S.hΦb z' σ hσ).trans (exp_L_le hL hσ.2)
      have hw : 0 ≤ Real.exp (-(b * σ)) := (Real.exp_pos _).le
      have ha := S.ha₂
      calc ‖Dh σ (u z σ) - Dh σ (u z' σ)‖ * ‖Φ z' σ‖
          ≤ (a₂ * (Real.exp (b * t) * Real.exp (-(b * σ))) * (‖z - z'‖ * Real.exp (L * t))) *
              Real.exp (L * t) := by gcongr; exact hD.trans (by gcongr)
        _ = _ := by ring


theorem norm_add5_le {V : Type*} [NormedAddCommGroup V] (a b c d e : V) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_add_le (a + b + c + d) e
  have h2 := norm_add_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith

theorem Setup.dpsi_src (S : Setup Hh Dh Dh2 L t b a₂ a₃ u Φ Ψ) (z z' k h : B) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) t) :
    ‖(Dh2 σ (u z σ) (Φ z σ k) (Φ z σ h) + Dh σ (u z σ) (Ψ z σ k h)) -
        (Dh2 σ (u z' σ) (Φ z' σ k) (Φ z' σ h) + Dh σ (u z' σ) (Ψ z' σ k h))‖ ≤
      L * ‖Ψ z σ k h - Ψ z' σ k h‖ +
        Real.exp (b * t) ^ 2 * (a₃ * Real.exp (L * t) ^ 3 + 3 * a₂ ^ 2 * Real.exp (L * t) ^ 4) *
          (‖z - z'‖ * (‖k‖ * ‖h‖)) * Real.exp (-(b * σ)) := by
  have hL := S.hF.L_nonneg
  have hb0 : 0 < b := by linarith [S.hb]
  have ha₂ := S.ha₂
  have ha₃ := S.ha₃
  have hE0 : 0 ≤ Real.exp (L * t) := (Real.exp_pos _).le
  have hM0 : 0 ≤ Real.exp (b * t) := (Real.exp_pos _).le
  have hw0 : 0 < Real.exp (-(b * σ)) := Real.exp_pos _
  have hw1 : Real.exp (-(b * σ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb0.le hσ.1))
  have hδ0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hΦk := S.phi_apply z hσ k
  have hΦh := S.phi_apply z hσ h
  have hΦk' := S.phi_apply z' hσ k
  have hΦh' := S.phi_apply z' hσ h
  have hdp := S.dphi_bound z z' σ hσ
  have hQ : Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) / b * ‖z - z'‖ ≤
      Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) * ‖z - z'‖ :=
    mul_le_mul_of_nonneg_right (div_le_self (by positivity) S.hb) hδ0
  have hΔk : ‖Φ z σ k - Φ z' σ k‖ ≤
      Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) * ‖z - z'‖ * ‖k‖ := by
    have : ‖Φ z σ k - Φ z' σ k‖ ≤ ‖Φ z σ - Φ z' σ‖ * ‖k‖ := by
      rw [← sub_apply]; exact (Φ z σ - Φ z' σ).le_opNorm k
    exact this.trans (mul_le_mul_of_nonneg_right (hdp.trans hQ) (norm_nonneg _))
  have hΔh : ‖Φ z σ h - Φ z' σ h‖ ≤
      Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) * ‖z - z'‖ * ‖h‖ := by
    have : ‖Φ z σ h - Φ z' σ h‖ ≤ ‖Φ z σ - Φ z' σ‖ * ‖h‖ := by
      rw [← sub_apply]; exact (Φ z σ - Φ z' σ).le_opNorm h
    exact this.trans (mul_le_mul_of_nonneg_right (hdp.trans hQ) (norm_nonneg _))
  have hΨ' : ‖Ψ z' σ k h‖ ≤ Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) * (‖k‖ * ‖h‖) :=
    (S.psi_bound z' k h σ hσ).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) S.hb) (by positivity))
  have hd2' : ‖Dh2 σ (u z' σ)‖ ≤ a₂ * (Real.exp (b * t) * Real.exp (-(b * σ))) := by
    have := S.hd2 σ hσ (u z' σ); rwa [exp_split] at this
  have hu : ‖u z σ - u z' σ‖ ≤ ‖z - z'‖ * Real.exp (L * t) :=
    (S.hulip z z' σ hσ).trans (mul_le_mul_of_nonneg_left (exp_L_le hL hσ.2) hδ0)
  have hd3' : ‖Dh2 σ (u z σ) - Dh2 σ (u z' σ)‖ ≤
      a₃ * (Real.exp (b * t) ^ 2 * Real.exp (-(b * σ))) * (‖z - z'‖ * Real.exp (L * t)) := by
    have h1 := S.hd3 σ hσ (u z σ) (u z' σ)
    rw [exp_split2] at h1
    have h2 : Real.exp (b * t) ^ 2 * Real.exp (-(b * σ)) ^ 2 ≤
        Real.exp (b * t) ^ 2 * Real.exp (-(b * σ)) := by
      gcongr
      nlinarith
    refine h1.trans ?_
    gcongr
  have hDl' : ‖Dh σ (u z σ) - Dh σ (u z' σ)‖ ≤
      a₂ * (Real.exp (b * t) * Real.exp (-(b * σ))) * (‖z - z'‖ * Real.exp (L * t)) := by
    have := lip_of_bound (S.hDh σ) (fun y => S.hd2 σ hσ y) (u z σ) (u z' σ)
    rw [exp_split] at this
    refine this.trans ?_
    gcongr
  have hDb : ‖Dh σ (u z σ)‖ ≤ L := S.hF.bound _ _
  have e : (Dh2 σ (u z σ) (Φ z σ k) (Φ z σ h) + Dh σ (u z σ) (Ψ z σ k h)) -
        (Dh2 σ (u z' σ) (Φ z' σ k) (Φ z' σ h) + Dh σ (u z' σ) (Ψ z' σ k h)) =
      Dh σ (u z σ) (Ψ z σ k h - Ψ z' σ k h) + (Dh σ (u z σ) - Dh σ (u z' σ)) (Ψ z' σ k h) +
        (Dh2 σ (u z σ) - Dh2 σ (u z' σ)) (Φ z σ k) (Φ z σ h) +
        Dh2 σ (u z' σ) (Φ z σ k - Φ z' σ k) (Φ z σ h) +
        Dh2 σ (u z' σ) (Φ z' σ k) (Φ z σ h - Φ z' σ h) := by
    simp only [map_sub, sub_apply]
    abel
  rw [e]
  generalize Real.exp (L * t) = E at *
  generalize Real.exp (b * t) = M at *
  generalize Real.exp (-(b * σ)) = w at *
  generalize ‖z - z'‖ = δ at *
  have t1 : ‖Dh σ (u z σ) (Ψ z σ k h - Ψ z' σ k h)‖ ≤ L * ‖Ψ z σ k h - Ψ z' σ k h‖ :=
    ((Dh σ (u z σ)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hDb (norm_nonneg _))
  have t2 : ‖(Dh σ (u z σ) - Dh σ (u z' σ)) (Ψ z' σ k h)‖ ≤
      a₂ ^ 2 * E ^ 4 * M ^ 2 * (w * (δ * (‖k‖ * ‖h‖))) := by
    calc _ ≤ ‖Dh σ (u z σ) - Dh σ (u z' σ)‖ * ‖Ψ z' σ k h‖ := ((Dh σ (u z σ) - Dh σ (u z' σ)).le_opNorm _)
      _ ≤ (a₂ * (M * w) * (δ * E)) * (E ^ 3 * a₂ * M * (‖k‖ * ‖h‖)) := by gcongr
      _ = _ := by ring
  have t3 : ‖(Dh2 σ (u z σ) - Dh2 σ (u z' σ)) (Φ z σ k) (Φ z σ h)‖ ≤
      a₃ * E ^ 3 * M ^ 2 * (w * (δ * (‖k‖ * ‖h‖))) := by
    calc _ ≤ ‖Dh2 σ (u z σ) - Dh2 σ (u z' σ)‖ * ‖Φ z σ k‖ * ‖Φ z σ h‖ := norm_bil_le _ _ _
      _ ≤ (a₃ * (M ^ 2 * w) * (δ * E)) * (E * ‖k‖) * (E * ‖h‖) := by gcongr
      _ = _ := by ring
  have t4 : ‖Dh2 σ (u z' σ) (Φ z σ k - Φ z' σ k) (Φ z σ h)‖ ≤
      a₂ ^ 2 * E ^ 4 * M ^ 2 * (w * (δ * (‖k‖ * ‖h‖))) := by
    calc _ ≤ ‖Dh2 σ (u z' σ)‖ * ‖Φ z σ k - Φ z' σ k‖ * ‖Φ z σ h‖ := norm_bil_le _ _ _
      _ ≤ (a₂ * (M * w)) * (E ^ 3 * a₂ * M * δ * ‖k‖) * (E * ‖h‖) := by gcongr
      _ = _ := by ring
  have t5 : ‖Dh2 σ (u z' σ) (Φ z' σ k) (Φ z σ h - Φ z' σ h)‖ ≤
      a₂ ^ 2 * E ^ 4 * M ^ 2 * (w * (δ * (‖k‖ * ‖h‖))) := by
    calc _ ≤ ‖Dh2 σ (u z' σ)‖ * ‖Φ z' σ k‖ * ‖Φ z σ h - Φ z' σ h‖ := norm_bil_le _ _ _
      _ ≤ (a₂ * (M * w)) * (E * ‖k‖) * (E ^ 3 * a₂ * M * δ * ‖h‖) := by gcongr
      _ = _ := by ring
  refine (norm_add5_le _ _ _ _ _).trans ?_
  linarith [t1, t2, t3, t4, t5]

theorem Setup.dpsi_bound (S : Setup Hh Dh Dh2 L t b a₂ a₃ u Φ Ψ) (z z' k h : B) :
    ∀ ρ ∈ Icc (0 : ℝ) t, ‖Ψ z ρ k h - Ψ z' ρ k h‖ ≤
      3 * Real.exp (L * t) ^ 5 * (a₃ + a₂ ^ 2) * Real.exp (2 * b * t) / b * ‖z - z'‖ *
        (‖k‖ * ‖h‖) := by
  have hL := S.hF.L_nonneg
  have hb0 : 0 < b := by linarith [S.hb]
  have ha₂ := S.ha₂
  have ha₃ := S.ha₃
  have hE1 : 1 ≤ Real.exp (L * t) := Real.one_le_exp (mul_nonneg hL S.ht)
  have hM0 : 0 ≤ Real.exp (b * t) := (Real.exp_pos _).le
  have hM2 : Real.exp (2 * b * t) = Real.exp (b * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hδ0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hκ0 : 0 ≤ ‖k‖ * ‖h‖ := by positivity
  have hint : ∀ w : B, ∀ ρ ∈ Icc (0 : ℝ) t, IntervalIntegrable (fun s =>
      (Dh2 s (u w s) (Φ w s k) (Φ w s h) + Dh s (u w s) (Ψ w s k h))) volume 0 ρ :=
    fun w ρ hρ => S.hΨi w ρ hρ k h
  have hG : 0 ≤ Real.exp (b * t) ^ 2 * (a₃ * Real.exp (L * t) ^ 3 +
      3 * a₂ ^ 2 * Real.exp (L * t) ^ 4) * (‖z - z'‖ * (‖k‖ * ‖h‖)) := by positivity
  have key := vol_bound (Ξ := fun ρ => Ψ z ρ k h - Ψ z' ρ k h)
    (F := fun σ => (Dh2 σ (u z σ) (Φ z σ k) (Φ z σ h) + Dh σ (u z σ) (Ψ z σ k h)) -
      (Dh2 σ (u z' σ) (Φ z' σ k) (Φ z' σ h) + Dh σ (u z' σ) (Ψ z' σ k h))) (t := t) (K := L)
    (G := Real.exp (b * t) ^ 2 * (a₃ * Real.exp (L * t) ^ 3 + 3 * a₂ ^ 2 * Real.exp (L * t) ^ 4) *
      (‖z - z'‖ * (‖k‖ * ‖h‖))) hL hG hb0
    ((((S.hΨc z).clm_apply continuous_const).clm_apply continuous_const).sub
      (((S.hΨc z').clm_apply continuous_const).clm_apply continuous_const))
    (fun ρ hρ => by
      show Ψ z ρ k h - Ψ z' ρ k h = _
      rw [S.hΨe z ρ hρ k h, S.hΨe z' ρ hρ k h,
        intervalIntegral.integral_sub (hint z ρ hρ) (hint z' ρ hρ)])
    (fun σ hσ => S.dpsi_src z z' k h hσ)
  intro ρ hρ
  refine (key ρ hρ).trans ?_
  have h1 : Real.exp (L * ρ) ≤ Real.exp (L * t) := exp_L_le hL hρ.2
  rw [hM2]
  generalize Real.exp (L * ρ) = e1 at *
  generalize Real.exp (L * t) = E at *
  generalize Real.exp (b * t) = M at *
  generalize ‖z - z'‖ = δ at *
  generalize ‖k‖ * ‖h‖ = κ at *
  have hE4 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hE0 : 0 ≤ E := by linarith
  calc M ^ 2 * (a₃ * E ^ 3 + 3 * a₂ ^ 2 * E ^ 4) * (δ * κ) / b * e1
      ≤ M ^ 2 * (a₃ * E ^ 3 + 3 * a₂ ^ 2 * E ^ 4) * (δ * κ) / b * E :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M ^ 2 * δ * κ / b * (a₃ * E ^ 4 + 3 * a₂ ^ 2 * E ^ 5) := by ring
    _ ≤ M ^ 2 * δ * κ / b * (3 * E ^ 5 * (a₃ + a₂ ^ 2)) := by
        gcongr
        nlinarith [mul_nonneg ha₃ (sub_nonneg.2 hE4), mul_nonneg ha₃ (pow_nonneg hE0 5)]
    _ = 3 * E ^ 5 * (a₃ + a₂ ^ 2) * M ^ 2 / b * δ * κ := by ring

end Bounds

end KineticRiesz.Impl.LaneAH.LemEstHier
