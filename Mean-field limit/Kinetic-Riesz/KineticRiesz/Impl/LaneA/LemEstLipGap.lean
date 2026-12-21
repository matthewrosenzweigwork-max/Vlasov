module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# lem:est LE-9b, part 2b (author A): Lipschitz bound for a composition gap

For `f` with bounded, Lipschitz derivative and two maps `P, Q`, the gap `f ∘ P - f ∘ Q` has Lipschitz quotient
`≤ A₁ λ + A₂ g (ℓ + λ)`, where `λ` bounds the Lipschitz quotient of `P - Q`, `g` bounds `‖P - Q‖`, and `ℓ` the
Lipschitz quotient of `Q`. Used in PRD-67's route (9b-2) with `f = f₀`, `P = Ψ_{j,t,0}`, `Q = Φ_t⁻¹`: the
density gap `μ_{j,t} - f_t` is Lipschitz with a constant linear in the backward `C¹` gap `λ`, plus the `C⁰` gap `g`.
Generic; constants are the displayed ones only (P-2).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.LemEstLipGap

/-- **Composition gap.** Pointwise form for one pair `y, y'`. -/
theorem comp_gap_le {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {Df : X → X →L[ℝ] F}
    (hf : ∀ x, HasFDerivAt f (Df x) x) {A₁ A₂ : ℝ} (hA₂0 : 0 ≤ A₂) (hA₁ : ∀ x, ‖Df x‖ ≤ A₁)
    (hA₂ : ∀ x x', ‖Df x - Df x'‖ ≤ A₂ * ‖x - x'‖) {P Q : Y → X} {lam g ℓ : ℝ} (hlam0 : 0 ≤ lam) (hℓ0 : 0 ≤ ℓ)
    (y y' : Y) (hlam : ‖(P y - Q y) - (P y' - Q y')‖ ≤ lam * ‖y - y'‖) (hg : ‖P y' - Q y'‖ ≤ g)
    (hℓ : ‖Q y - Q y'‖ ≤ ℓ * ‖y - y'‖) :
    ‖(f (P y) - f (Q y)) - (f (P y') - f (Q y'))‖ ≤ (A₁ * lam + A₂ * g * (ℓ + lam)) * ‖y - y'‖ := by
  set e := P y - Q y with he
  set e' := P y' - Q y' with he'
  set ψ : ℝ → F := fun s => f (Q y + s • e) - f (Q y' + s • e') with hψ
  have hline : ∀ (q v : X) (s : ℝ), HasDerivAt (fun s : ℝ => q + s • v) v s := fun q v s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add q
  have hder : ∀ s : ℝ, HasDerivAt ψ (Df (Q y + s • e) e - Df (Q y' + s • e') e') s := fun s =>
    (HasFDerivAt.comp_hasDerivAt s (hf _) (hline (Q y) e s)).sub
      (HasFDerivAt.comp_hasDerivAt s (hf _) (hline (Q y') e' s))
  have hd0 : 0 ≤ ‖y - y'‖ := norm_nonneg _
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖Df (Q y + s • e) e - Df (Q y' + s • e') e'‖ ≤ (A₁ * lam + A₂ * g * (ℓ + lam)) * ‖y - y'‖ := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2.le
    have hsplit : Df (Q y + s • e) e - Df (Q y' + s • e') e' =
        Df (Q y + s • e) (e - e') + (Df (Q y + s • e) - Df (Q y' + s • e')) e' := by
      simp only [map_sub, sub_apply]; abel
    rw [hsplit]
    have h1 : ‖Df (Q y + s • e) (e - e')‖ ≤ A₁ * (lam * ‖y - y'‖) :=
      ((Df _).le_opNorm _).trans (mul_le_mul (hA₁ _) hlam (norm_nonneg _)
        ((norm_nonneg _).trans (hA₁ (Q y))))
    have hpt : ‖(Q y + s • e) - (Q y' + s • e')‖ ≤ (ℓ + lam) * ‖y - y'‖ := by
      have : (Q y + s • e) - (Q y' + s • e') = (Q y - Q y') + s • (e - e') := by
        simp only [smul_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hs0]
      have : s * ‖e - e'‖ ≤ lam * ‖y - y'‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hlam
      nlinarith
    have h2 : ‖(Df (Q y + s • e) - Df (Q y' + s • e')) e'‖ ≤ A₂ * ((ℓ + lam) * ‖y - y'‖) * g :=
      ((ContinuousLinearMap.le_opNorm _ _)).trans (mul_le_mul ((hA₂ _ _).trans
        (mul_le_mul_of_nonneg_left hpt hA₂0)) hg (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hder s).hasDerivWithinAt) hbound
  have hψ1 : ψ 1 - ψ 0 = (f (P y) - f (Q y)) - (f (P y') - f (Q y')) := by
    simp only [hψ, one_smul, zero_smul, add_zero, he, he', add_sub_cancel]
    abel
  rw [← hψ1]
  exact hmv

end KineticRiesz.Impl.LaneA.LemEstLipGap
