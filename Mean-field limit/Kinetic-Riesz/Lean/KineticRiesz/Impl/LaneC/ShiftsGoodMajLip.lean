module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import KineticRiesz.Impl.LaneC.ShiftsDefs

/-!
# S2 (eq:good): Lipschitz constants of the smooth majorants (l.1947 "Lipschitz constants bounded by a
fixed power of N")
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open Set KineticRiesz

variable {d : ℕ}

theorem abs_clamp_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  rw [abs_le]
  constructor <;>
  · simp only [max_def, min_def]
    split_ifs <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

/-- `smoothTransition` is globally Lipschitz. -/
theorem smoothTransition_lip : ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ a b : ℝ,
    |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b| := by
  obtain ⟨K, hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (s := Icc (0 : ℝ) 1) one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun a b => ?_⟩
  rw [← Real.smoothTransition.projIcc (x := a), ← Real.smoothTransition.projIcc (x := b)]
  have h := hK.dist_le_mul _ (projIcc (0 : ℝ) 1 zero_le_one a).2 _ (projIcc (0 : ℝ) 1 zero_le_one b).2
  rw [Real.dist_eq, Real.dist_eq, coe_projIcc, coe_projIcc] at h
  rw [coe_projIcc, coe_projIcc]
  exact h.trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_le a b) K.coe_nonneg)

/-- Lipschitz bound for a radial step `y ↦ s((‖y‖² - a)/(b - a))`, `b = ρ²`, `b - a ≥ b/2`, with `s`
`c₀`-Lipschitz, `[0,1]`-valued and constant on `[1, ∞)`. -/
theorem radial_step_lip {E : Type*} [NormedAddCommGroup E] {s : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hs : ∀ a b, |s a - s b| ≤ c₀ * |a - b|) (hs01 : ∀ x, 0 ≤ s x ∧ s x ≤ 1)
    (hs1 : ∀ x, 1 ≤ x → s x = s 1) {a b ρ : ℝ} (hρ : 0 < ρ) (hb : b = ρ ^ 2)
    (hab : b / 2 ≤ b - a) (y y' : E) :
    |s ((‖y‖ ^ 2 - a) / (b - a)) - s ((‖y'‖ ^ 2 - a) / (b - a))| ≤ (1 + 6 * c₀) / ρ * ‖y - y'‖ := by
  have hba : 0 < b - a := by rw [hb] at hab; nlinarith [sq_pos_of_pos hρ]
  have hD := norm_nonneg (y - y')
  have hK : 0 ≤ (1 + 6 * c₀) / ρ * ‖y - y'‖ := by positivity
  by_cases hfar : ρ ≤ ‖y - y'‖
  · have h1 : |s ((‖y‖ ^ 2 - a) / (b - a)) - s ((‖y'‖ ^ 2 - a) / (b - a))| ≤ 1 := by
      rw [abs_le]
      have := hs01 ((‖y‖ ^ 2 - a) / (b - a)); have := hs01 ((‖y'‖ ^ 2 - a) / (b - a))
      constructor <;> linarith
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith
  push Not at hfar
  by_cases hout : ρ ≤ ‖y‖ ∧ ρ ≤ ‖y'‖
  · have hge : ∀ z : E, ρ ≤ ‖z‖ → 1 ≤ (‖z‖ ^ 2 - a) / (b - a) := by
      intro z hz
      rw [le_div_iff₀ hba, hb]
      nlinarith
    rw [hs1 _ (hge y hout.1), hs1 _ (hge y' hout.2), sub_self, abs_zero]
    exact hK
  · have hsum : ‖y‖ + ‖y'‖ ≤ 3 * ρ := by
      have h1 := norm_sub_norm_le y y'
      have h2 := norm_sub_norm_le y' y
      rw [norm_sub_rev] at h2
      rcases not_and_or.1 hout with h | h <;> push Not at h <;> linarith
    have hdiff : |‖y‖ ^ 2 - ‖y'‖ ^ 2| ≤ 3 * ρ * ‖y - y'‖ := by
      have e : ‖y‖ ^ 2 - ‖y'‖ ^ 2 = (‖y‖ - ‖y'‖) * (‖y‖ + ‖y'‖) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ + ‖y'‖)]
      have := abs_norm_sub_norm_le y y'
      calc |‖y‖ - ‖y'‖| * (‖y‖ + ‖y'‖) ≤ ‖y - y'‖ * (3 * ρ) :=
            mul_le_mul this hsum (by positivity) hD
        _ = 3 * ρ * ‖y - y'‖ := by ring
    refine (hs _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hba]
    have hb2 : ρ ^ 2 / 2 ≤ b - a := by rw [← hb]; exact hab
    calc c₀ * (|‖y‖ ^ 2 - a - (‖y'‖ ^ 2 - a)| / (b - a))
        ≤ c₀ * (3 * ρ * ‖y - y'‖ / (ρ ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc₀
          rw [show ‖y‖ ^ 2 - a - (‖y'‖ ^ 2 - a) = ‖y‖ ^ 2 - ‖y'‖ ^ 2 by ring]
          exact div_le_div₀ (by positivity) hdiff (by positivity) hb2
      _ = 6 * c₀ / ρ * ‖y - y'‖ := by field_simp; ring
      _ ≤ (1 + 6 * c₀) / ρ * ‖y - y'‖ := by
          gcongr; linarith

theorem st_flip_lip {c₀ : ℝ} (h : ∀ a b : ℝ,
    |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|) (a b : ℝ) :
    |Real.smoothTransition (1 - a) - Real.smoothTransition (1 - b)| ≤ c₀ * |a - b| := by
  have := h (1 - a) (1 - b)
  rwa [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg] at this

/-- A radial step `stepDown (k₁ ρ²) (ρ²)`-type bound, outer radius `ρ`. -/
theorem stepDown_sq_lip {E : Type*} [NormedAddCommGroup E] {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {a b ρ : ℝ} (hρ : 0 < ρ) (hb : b = ρ ^ 2) (hab : b / 2 ≤ b - a) (y y' : E) :
    |stepDown a b (‖y‖ ^ 2) - stepDown a b (‖y'‖ ^ 2)| ≤ (1 + 6 * c₀) / ρ * ‖y - y'‖ := by
  have hba : b - a ≠ 0 := by rw [hb] at hab; nlinarith [sq_pos_of_pos hρ]
  have e : ∀ x : ℝ, stepDown a b x = Real.smoothTransition (1 - (x - a) / (b - a)) := by
    intro x; simp only [stepDown]; congr 1; field_simp; ring
  rw [e, e]
  refine radial_step_lip (s := fun t => Real.smoothTransition (1 - t)) hc₀ (st_flip_lip h)
    (fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun x hx => by
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]) hρ hb hab y y'

theorem stepUp_sq_lip {E : Type*} [NormedAddCommGroup E] {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {a b ρ : ℝ} (hρ : 0 < ρ) (hb : b = ρ ^ 2) (hab : b / 2 ≤ b - a) (y y' : E) :
    |stepUp a b (‖y‖ ^ 2) - stepUp a b (‖y'‖ ^ 2)| ≤ (1 + 6 * c₀) / ρ * ‖y - y'‖ :=
  radial_step_lip (s := Real.smoothTransition) hc₀ h
    (fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun x hx => by rw [Real.smoothTransition.one_of_one_le hx, Real.smoothTransition.one])
    hρ hb hab y y'

theorem posMaj_lip {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {L : ℝ} (hL : 0 < L) (y y' : Pos d) :
    |posMaj L y - posMaj L y'| ≤ (1 + 6 * c₀) / (3 * L) * ‖y - y'‖ :=
  stepDown_sq_lip hc₀ h (by positivity) (by ring) (by nlinarith [sq_nonneg L]) y y'

theorem fastMaj_lip {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {δL : ℝ} (hδ : 0 < δL) (p p' : Pos d) :
    |fastMaj δL p - fastMaj δL p'| ≤ (1 + 6 * c₀) / δL * ‖p - p'‖ :=
  stepUp_sq_lip hc₀ h hδ rfl (by nlinarith [sq_nonneg δL]) p p'

theorem bandMaj_lip {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {δL : ℝ} (hδ : 0 < δL) (p p' : Pos d) :
    |bandMaj δL p - bandMaj δL p'| ≤ 2 * (1 + 6 * c₀) / δL * ‖p - p'‖ := by
  have h1 := fastMaj_lip hc₀ h hδ p p'
  have h2 : |stepDown (4 * δL ^ 2) (9 * δL ^ 2) (‖p‖ ^ 2) - stepDown (4 * δL ^ 2) (9 * δL ^ 2) (‖p'‖ ^ 2)|
      ≤ (1 + 6 * c₀) / (3 * δL) * ‖p - p'‖ :=
    stepDown_sq_lip hc₀ h (by positivity) (by ring) (by nlinarith [sq_nonneg δL]) p p'
  simp only [bandMaj]
  set f := fastMaj δL p; set f' := fastMaj δL p'
  set g := stepDown (4 * δL ^ 2) (9 * δL ^ 2) (‖p‖ ^ 2)
  set g' := stepDown (4 * δL ^ 2) (9 * δL ^ 2) (‖p'‖ ^ 2)
  have hg : |g| ≤ 1 := abs_le.2 ⟨by linarith [stepDown_nonneg (4 * δL ^ 2) (9 * δL ^ 2) (‖p‖ ^ 2)],
    stepDown_le_one _ _ _⟩
  have hf' : |f'| ≤ 1 := abs_le.2 ⟨by linarith [fastMaj_nonneg δL p'], fastMaj_le_one _ _⟩
  have e : f * g - f' * g' = (f - f') * g + f' * (g - g') := by ring
  rw [e]
  have hD := norm_nonneg (p - p')
  have hK : 0 ≤ (1 + 6 * c₀) / δL := by positivity
  calc |(f - f') * g + f' * (g - g')| ≤ |f - f'| * |g| + |f'| * |g - g'| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |f - f'| * 1 + 1 * |g - g'| := by gcongr
    _ ≤ (1 + 6 * c₀) / δL * ‖p - p'‖ + (1 + 6 * c₀) / (3 * δL) * ‖p - p'‖ := by
        rw [mul_one, one_mul]; exact add_le_add h1 h2
    _ ≤ 2 * (1 + 6 * c₀) / δL * ‖p - p'‖ := by
        have : (1 + 6 * c₀) / (3 * δL) ≤ (1 + 6 * c₀) / δL := by
          apply div_le_div_of_nonneg_left (by positivity) hδ; linarith
        have e2 : 2 * (1 + 6 * c₀) / δL = (1 + 6 * c₀) / δL + (1 + 6 * c₀) / δL := by ring
        rw [e2, add_mul]; gcongr

end KineticRiesz.Impl.LaneC.ShiftsAux
