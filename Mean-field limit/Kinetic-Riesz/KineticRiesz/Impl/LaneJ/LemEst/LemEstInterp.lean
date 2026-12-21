module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# LE-8a interpolation (lane J, helper H1 for lem:est, author lane A)

Source of the statement: Workers/A/shared/LE8a_interp.lean.txt (sha256 92e7a57f).

Only `LE8a_interp_small` is proved here, with its exact statement. The first interface
statement `LE8a_interp` is false as typed when `M < 0` and `E` is trivial (witness:
`Workers/J/probes/LE8a_negM_counterexample_J.lean`, refuted with rc=0). It is NOT in this file.
The corrected form with the extra hypothesis `0 ≤ M` is proved below as
`le8a_interp_of_nonneg`. Adding that hypothesis is a request to the coordinator, not a fix made here.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneJ.LemEst.Interp

open Set

/-- Mean-value bound at a fixed base point, for a unit-length direction (any direction).
`φ(s) = f(x + s v) - s Df(x) v` has derivative bounded by `M s ‖v‖²` on `[0,h]`. -/
theorem le8a_segment {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (Df : E → E →L[ℝ] F) (hf : ∀ x, HasFDerivAt f (Df x) x)
    (A M : ℝ) (hA : ∀ x, ‖f x‖ ≤ A) (hM : ∀ x y, ‖Df x - Df y‖ ≤ M * ‖x - y‖)
    (h : ℝ) (hh : 0 < h) (x v : E) :
    h * ‖Df x v‖ ≤ 2 * A + M * h ^ 2 * ‖v‖ ^ 2 / 2 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (x + s • v)) (Df (x + s • v) v) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    exact HasFDerivAt.comp_hasDerivAt s (hf (x + s • v)) h1
  set φ : ℝ → F := fun s => f (x + s • v) - s • Df x v with hφ
  have hφd : ∀ s : ℝ, HasDerivAt φ (Df (x + s • v) v - Df x v) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => s • Df x v) (Df x v) s := by
      simpa using (hasDerivAt_id s).smul_const (Df x v)
    exact (hderiv s).sub h2
  set B : ℝ → ℝ := fun s => A + M * s ^ 2 * ‖v‖ ^ 2 / 2 with hB
  have hBd : ∀ s : ℝ, HasDerivAt B (M * s * ‖v‖ ^ 2) s := by
    intro s
    have hfun : B = fun s : ℝ => A + (M * ‖v‖ ^ 2 / 2) * s ^ 2 := by
      funext s
      simp only [hB]
      ring
    rw [hfun]
    have h3 := ((hasDerivAt_pow 2 s).const_mul (M * ‖v‖ ^ 2 / 2)).const_add A
    convert h3 using 1
    norm_num
    ring
  have hbound : ∀ s ∈ Ico (0 : ℝ) h, ‖Df (x + s • v) v - Df x v‖ ≤ M * s * ‖v‖ ^ 2 := by
    intro s hs
    have h4 : Df (x + s • v) v - Df x v = (Df (x + s • v) - Df x) v := by
      rw [sub_apply]
    rw [h4]
    calc ‖(Df (x + s • v) - Df x) v‖ ≤ ‖Df (x + s • v) - Df x‖ * ‖v‖ :=
          (Df (x + s • v) - Df x).le_opNorm v
      _ ≤ (M * ‖x + s • v - x‖) * ‖v‖ := by
          gcongr
          exact hM _ _
      _ = M * s * ‖v‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          ring
  have hcont : ContinuousOn φ (Icc (0 : ℝ) h) := fun s _ => (hφd s).continuousAt.continuousWithinAt
  have hder : ∀ s ∈ Ico (0 : ℝ) h, HasDerivWithinAt φ (Df (x + s • v) v - Df x v) (Ici s) s :=
    fun s _ => (hφd s).hasDerivWithinAt
  have ha : ‖φ 0‖ ≤ B 0 := by
    have h0 : φ 0 = f x := by simp [hφ]
    have hB0 : B 0 = A := by simp [hB]
    rw [h0, hB0]
    exact hA x
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hder ha hBd hbound
    (x := h) ⟨hh.le, le_rfl⟩
  have e1 : h • Df x v = f (x + h • v) - φ h := by
    simp only [hφ]
    abel
  have e2 : ‖h • Df x v‖ ≤ ‖f (x + h • v)‖ + ‖φ h‖ := by
    rw [e1]
    exact norm_sub_le _ _
  have e3 : ‖f (x + h • v)‖ ≤ A := hA _
  have e4 : ‖h • Df x v‖ = h * ‖Df x v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have e5 : ‖φ h‖ ≤ A + M * h ^ 2 * ‖v‖ ^ 2 / 2 := key
  linarith

/-- Corrected form of `LE8a_interp` with the extra hypothesis `0 ≤ M`. This is a request to
the coordinator (see the module docstring). The headline interface statement is not proved here. -/
theorem le8a_interp_of_nonneg : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (Df : E → E →L[ℝ] F), (∀ x, HasFDerivAt f (Df x) x) →
    ∀ A M : ℝ, 0 ≤ M → (∀ x, ‖f x‖ ≤ A) → (∀ x y, ‖Df x - Df y‖ ≤ M * ‖x - y‖) →
    ∀ h : ℝ, 0 < h → ∀ x, ‖Df x‖ ≤ 2 * A / h + M * h / 2 := by
  intro E F _ _ _ _ f Df hf A M hM0 hA hM h hh x
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hC : 0 ≤ 2 * A / h + M * h / 2 :=
    add_nonneg (div_nonneg (by linarith) hh.le) (div_nonneg (mul_nonneg hM0 hh.le) (by norm_num))
  refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨u, hu⟩ : ∃ u : E, u = ‖v‖⁻¹ • v := ⟨_, rfl⟩
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    have hvu : v = ‖v‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have key := le8a_segment f Df hf A M hA hM h hh x u
    rw [hu1] at key
    have hU : ‖Df x u‖ ≤ 2 * A / h + M * h / 2 := by
      have h5 : ‖Df x u‖ ≤ (2 * A + M * h ^ 2 * 1 ^ 2 / 2) / h := by
        rw [le_div_iff₀ hh]
        nlinarith [key]
      have h6 : (2 * A + M * h ^ 2 * 1 ^ 2 / 2) / h = 2 * A / h + M * h / 2 := by
        field_simp
      linarith [h5, h6]
    calc ‖Df x v‖ = ‖Df x (‖v‖ • u)‖ := by rw [← hvu]
      _ = ‖v‖ * ‖Df x u‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnv]
      _ ≤ ‖v‖ * (2 * A / h + M * h / 2) := by gcongr
      _ = (2 * A / h + M * h / 2) * ‖v‖ := by ring

def LE8a_interp_small : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ℝ), 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (f : E → F) (Df : E → E →L[ℝ] F), (∀ x, HasFDerivAt f (Df x) x) →
    (∀ x, ‖f x‖ ≤ δ) → (∀ x y, ‖Df x - Df y‖ ≤ M * ‖x - y‖) → ∀ x, ‖Df x‖ ≤ ε

/-- LE-8a usable form (interface `LE8a_interp_small`, statement byte-copied from the interface). -/
theorem le8a_interp_small : LE8a_interp_small := by
  unfold LE8a_interp_small
  intro E F _ _ _ _ M hM ε hε
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = ε / (M + 1) := ⟨_, rfl⟩
  have hpos : 0 < h := by
    rw [hh_def]
    exact div_pos hε (by linarith)
  have hMh : M * h ≤ ε := by
    rw [hh_def, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨ε * h / 4, div_pos (mul_pos hε hpos) (by norm_num), ?_⟩
  intro f Df hf hfδ hLip x
  have key := le8a_interp_of_nonneg f Df hf (ε * h / 4) M hM hfδ hLip h hpos x
  have e : 2 * (ε * h / 4) / h = ε / 2 := by
    field_simp
    norm_num
  rw [e] at key
  linarith

end KineticRiesz.Impl.LaneJ.LemEst.Interp
