module

public import KineticRiesz.Impl.LaneB.LemStatsA
public import Mathlib.Probability.Independence.Integration

/-!
# lem:fieldder node 13 (A2), piece (b): disjoint colour classes are independent (l.2306-2310)

"By conditional independence of the colors given `z_i` ..." (l.2306). Under the product law
`Measure.pi (fun _ => μ)`, functions of disjoint coordinate groups are independent, so the
expectation of their product factorizes (B's staged `iIndepFun_coord`, Mathlib's
`iIndepFun.indepFun_finset` and `lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun`).
Consumer: the A2 first-term bound `E‖(Σ_{I₁} D₁)(Σ_{I₂} L)‖ ≤ E‖Σ_{I₁} D₁‖ · E‖Σ_{I₂} L‖`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

section indep

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

/-- Extension of a coordinate tuple on `I` by a fixed point outside `I`. -/
@[expose] def extOn (I : Finset (Fin N)) (z₀ : E) (y : I → E) : Fin N → E :=
  fun l => if h : l ∈ I then y ⟨l, h⟩ else z₀

theorem measurable_extOn (I : Finset (Fin N)) (z₀ : E) : Measurable (extOn I z₀) := by
  refine measurable_pi_iff.mpr fun l => ?_
  by_cases h : l ∈ I
  · simp only [extOn, h, dite_true]; exact measurable_pi_apply _
  · simp only [extOn, h, dite_false]; exact measurable_const

omit [MeasurableSpace E] in
theorem extOn_restrict_eq (I : Finset (Fin N)) (z₀ : E) (z : Fin N → E) :
    ∀ k ∈ I, extOn I z₀ (fun i : I => z i) k = z k := by
  intro k hk; simp [extOn, hk]

/-- **Independence of disjoint coordinate groups**: if `F` depends only on the coordinates in
`I₁`, `G` only on those in `I₂`, and `I₁ ∩ I₂ = ∅`, then `E[F G] = E[F] E[G]`. -/
theorem lintegral_mul_disjoint {I₁ I₂ : Finset (Fin N)} (hI : Disjoint I₁ I₂) (z₀ : E)
    {F G : (Fin N → E) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hFd : ∀ z z' : Fin N → E, (∀ k ∈ I₁, z k = z' k) → F z = F z')
    (hGd : ∀ z z' : Fin N → E, (∀ k ∈ I₂, z k = z' k) → G z = G z') :
    ∫⁻ z, F z * G z ∂(Measure.pi fun _ : Fin N => μ) =
      (∫⁻ z, F z ∂(Measure.pi fun _ : Fin N => μ)) *
        ∫⁻ z, G z ∂(Measure.pi fun _ : Fin N => μ) := by
  have hind := (KineticRiesz.Impl.LaneB.LemStats.iIndepFun_coord (N := N) μ).indepFun_finset
    I₁ I₂ hI (fun i => measurable_pi_apply i)
  have hc := hind.comp (hF.comp (measurable_extOn I₁ z₀)) (hG.comp (measurable_extOn I₂ z₀))
  have eF : (F ∘ extOn I₁ z₀) ∘ (fun z (i : I₁) => z i) = F := by
    funext z; exact hFd _ _ (extOn_restrict_eq I₁ z₀ z)
  have eG : (G ∘ extOn I₂ z₀) ∘ (fun z (i : I₂) => z i) = G := by
    funext z; exact hGd _ _ (extOn_restrict_eq I₂ z₀ z)
  rw [eF, eG] at hc
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF hG hc

end indep

end KineticRiesz.Impl.LaneC.LemFieldderAux
