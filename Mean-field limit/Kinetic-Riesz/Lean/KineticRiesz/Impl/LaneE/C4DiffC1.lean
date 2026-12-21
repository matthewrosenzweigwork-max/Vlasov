module

public import KineticRiesz.LaneE.FlowC1

/-!
# th:main approximation chain, C4.2 node H2.diffC1: differentiated difference transport (source l.5374-5376)

"Differentiating the difference transport in eq:cutU gives `‖U_t − F_t‖_{C¹} ≤ C_T ∫_0^t ‖E^B_u − E_u‖_{C¹}` under the bootstrap
bound." Route (no variational equation, as in `LaneE.FlowC1`): the first difference `D = (z_{w'} − z_w) − (y_{w'} − y_w)` of two
flows (fields `V₁`, `V₂`) satisfies `‖D'‖ ≤ L‖D‖ + Λ‖w' − w‖(ω + Mζ)`, with `ω` the Lipschitz constant of `V₁ − V₂` (the
`C¹` norm of `E^B − E`), `L`, `M` the reference bounds on `DV₂` and its Lipschitz constant, `Λ` the Lipschitz constant of
the cut flow (bootstrap) and `ζ ≥ ‖z_w − y_w‖` (eq:cutU). Gronwall makes `z_· − y_·` Lipschitz at the final time, which
bounds the difference of the derivatives.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gronwall for the first difference of two flows from common initial points at time `a`. -/
theorem diff_flow_lip {a b : ℝ} (hab : a ≤ b) {V₁ V₂ : ℝ → E → E} {L M Λ ω ζ : ℝ} {z y : E → ℝ → E}
    (hz : ∀ w, ∀ r ∈ Icc a b, HasDerivWithinAt (z w) (V₁ r (z w r)) (Icc a b) r)
    (hy : ∀ w, ∀ r ∈ Icc a b, HasDerivWithinAt (y w) (V₂ r (y w r)) (Icc a b) r)
    (hz0 : ∀ w, z w a = w) (hy0 : ∀ w, y w a = w)
    (hW : ∀ r ∈ Icc a b, ∀ p p', ‖(V₁ r p - V₂ r p) - (V₁ r p' - V₂ r p')‖ ≤ ω * ‖p - p'‖)
    (hL : ∀ r ∈ Icc a b, ∀ p p', ‖V₂ r p - V₂ r p'‖ ≤ L * ‖p - p'‖)
    (hM : ∀ r ∈ Icc a b, ∀ p x x', ‖V₂ r (p + x + x') - V₂ r (p + x) - V₂ r (p + x') + V₂ r p‖ ≤ M * ‖x‖ * ‖x'‖)
    (hΛ : ∀ r ∈ Icc a b, ∀ w w', ‖z w r - z w' r‖ ≤ Λ * ‖w - w'‖)
    (hζ : ∀ r ∈ Icc a b, ∀ w, ‖z w r - y w r‖ ≤ ζ)
    (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hω0 : 0 ≤ ω) (hζ0 : 0 ≤ ζ) (w w' : E) :
    ‖(z w' b - z w b) - (y w' b - y w b)‖ ≤
      Λ * (ω + M * ζ) * (b - a) * Real.exp (L * (b - a)) * ‖w' - w‖ := by
  set ε := Λ * ‖w' - w‖ * (ω + M * ζ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have key := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun r => (z w' r - z w r) - (y w' r - y w r))
    (f' := fun r => (V₁ r (z w' r) - V₁ r (z w r)) - (V₂ r (y w' r) - V₂ r (y w r)))
    (δ := 0) (K := L) (ε := ε)
    (fun x hx => (((hz w' x hx).sub (hz w x hx)).sub ((hy w' x hx).sub (hy w x hx))).continuousWithinAt)
    (fun x hx => (((hz w' x (Ico_subset_Icc_self hx)).sub (hz w x (Ico_subset_Icc_self hx))).sub
      ((hy w' x (Ico_subset_Icc_self hx)).sub (hy w x (Ico_subset_Icc_self hx)))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (by simp [hz0, hy0])
    (fun x hx => by
      have hx' := Ico_subset_Icc_self hx
      set Z := z w x
      set Z' := z w' x
      set Y := y w x
      set Y' := y w' x
      have hX : ‖Z' - Z‖ ≤ Λ * ‖w' - w‖ := hΛ x hx' w' w
      have hzy : ‖Z - Y‖ ≤ ζ := hζ x hx' w
      have e : (V₁ x Z' - V₁ x Z) - (V₂ x Y' - V₂ x Y) =
          ((V₁ x Z' - V₂ x Z') - (V₁ x Z - V₂ x Z)) +
          (V₂ x (Y + (Z - Y) + (Z' - Z)) - V₂ x (Y + (Z - Y)) - V₂ x (Y + (Z' - Z)) + V₂ x Y) +
          (V₂ x (Y + (Z' - Z)) - V₂ x Y') := by
        have h1 : Y + (Z - Y) + (Z' - Z) = Z' := by abel
        have h2 : Y + (Z - Y) = Z := by abel
        rw [h1, h2]; abel
      show ‖(V₁ x Z' - V₁ x Z) - (V₂ x Y' - V₂ x Y)‖ ≤ L * ‖(Z' - Z) - (Y' - Y)‖ + ε
      rw [e]
      have t1 : ‖(V₁ x Z' - V₂ x Z') - (V₁ x Z - V₂ x Z)‖ ≤ ω * (Λ * ‖w' - w‖) :=
        (hW x hx' Z' Z).trans (mul_le_mul_of_nonneg_left hX hω0)
      have t2 : ‖V₂ x (Y + (Z - Y) + (Z' - Z)) - V₂ x (Y + (Z - Y)) - V₂ x (Y + (Z' - Z)) + V₂ x Y‖ ≤
          M * ζ * (Λ * ‖w' - w‖) := by
        refine (hM x hx' Y (Z - Y) (Z' - Z)).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hzy hM0) hX (norm_nonneg _) (by positivity)
      have t3 : ‖V₂ x (Y + (Z' - Z)) - V₂ x Y'‖ ≤ L * ‖(Z' - Z) - (Y' - Y)‖ := by
        refine (hL x hx' _ _).trans_eq ?_
        congr 2; abel
      calc ‖((V₁ x Z' - V₂ x Z') - (V₁ x Z - V₂ x Z)) +
            (V₂ x (Y + (Z - Y) + (Z' - Z)) - V₂ x (Y + (Z - Y)) - V₂ x (Y + (Z' - Z)) + V₂ x Y) +
            (V₂ x (Y + (Z' - Z)) - V₂ x Y')‖
          ≤ ω * (Λ * ‖w' - w‖) + M * ζ * (Λ * ‖w' - w‖) + L * ‖(Z' - Z) - (Y' - Y)‖ :=
            (norm_add₃_le).trans (add_le_add (add_le_add t1 t2) t3)
        _ = L * ‖(Z' - Z) - (Y' - Y)‖ + ε := by rw [hε]; ring)
    b (right_mem_Icc.2 hab)
  refine key.trans ((KineticRiesz.LaneE.FlowC1.gronwallBound_zero_le hL0 hε0).trans_eq ?_)
  rw [hε]; ring

/-- Backward version (final time `t`, as for the backward characteristics of eq:cutU): curves `γ_w` (field `V₁`) and `η_w`
(field `V₂`) on `[0,t]` ending at `w`; their initial points `Zi w = γ_w 0`, `Yi w = η_w 0`. -/
theorem diff_flow_lip_bwd {t : ℝ} (ht : 0 ≤ t) {V₁ V₂ : ℝ → E → E} {L M Λ ω ζ : ℝ} {γ η : E → ℝ → E}
    (hγ : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (γ w) (V₁ r (γ w r)) (Icc 0 t) r)
    (hη : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (η w) (V₂ r (η w r)) (Icc 0 t) r)
    (hγt : ∀ w, γ w t = w) (hηt : ∀ w, η w t = w)
    (hW : ∀ r ∈ Icc 0 t, ∀ p p', ‖(V₁ r p - V₂ r p) - (V₁ r p' - V₂ r p')‖ ≤ ω * ‖p - p'‖)
    (hL : ∀ r ∈ Icc 0 t, ∀ p p', ‖V₂ r p - V₂ r p'‖ ≤ L * ‖p - p'‖)
    (hM : ∀ r ∈ Icc 0 t, ∀ p x x', ‖V₂ r (p + x + x') - V₂ r (p + x) - V₂ r (p + x') + V₂ r p‖ ≤ M * ‖x‖ * ‖x'‖)
    (hΛ : ∀ r ∈ Icc 0 t, ∀ w w', ‖γ w r - γ w' r‖ ≤ Λ * ‖w - w'‖)
    (hζ : ∀ r ∈ Icc 0 t, ∀ w, ‖γ w r - η w r‖ ≤ ζ)
    (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hω0 : 0 ≤ ω) (hζ0 : 0 ≤ ζ) (w w' : E) :
    ‖(γ w' 0 - γ w 0) - (η w' 0 - η w 0)‖ ≤ Λ * (ω + M * ζ) * t * Real.exp (L * t) * ‖w' - w‖ := by
  have hmaps : MapsTo (fun r : ℝ => -r) (Icc (-t) 0) (Icc 0 t) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hneg : ∀ r ∈ Icc (-t) 0, -r ∈ Icc 0 t := fun r hr => hmaps hr
  have hrefl : ∀ (c : E → ℝ → E) (V : ℝ → E → E),
      (∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (c w) (V r (c w r)) (Icc 0 t) r) →
      ∀ w, ∀ r ∈ Icc (-t) 0, HasDerivWithinAt (fun r => c w (-r)) ((fun r p => -V (-r) p) r (c w (-r)))
        (Icc (-t) 0) r := by
    intro c V hc w r hr
    have h := (hc w (-r) (hneg r hr)).scomp r (hasDerivWithinAt_neg r (Icc (-t) 0)) hmaps
    simpa [Function.comp_def] using h
  have := diff_flow_lip (a := -t) (b := 0) (neg_nonpos.2 ht) (V₁ := fun r p => -V₁ (-r) p)
    (V₂ := fun r p => -V₂ (-r) p) (z := fun w r => γ w (-r)) (y := fun w r => η w (-r))
    (L := L) (M := M) (Λ := Λ) (ω := ω) (ζ := ζ)
    (hrefl γ V₁ hγ) (hrefl η V₂ hη) (fun w => by simpa using hγt w) (fun w => by simpa using hηt w)
    (fun r hr p p' => by
      have h := hW (-r) (hneg r hr) p p'
      calc ‖(-V₁ (-r) p - -V₂ (-r) p) - (-V₁ (-r) p' - -V₂ (-r) p')‖
          = ‖(V₁ (-r) p - V₂ (-r) p) - (V₁ (-r) p' - V₂ (-r) p')‖ := by
            rw [← norm_neg]; congr 1; abel
        _ ≤ _ := h)
    (fun r hr p p' => by
      have h := hL (-r) (hneg r hr) p p'
      rw [neg_sub_neg, norm_sub_rev]; exact h)
    (fun r hr p x x' => by
      have h := hM (-r) (hneg r hr) p x x'
      calc ‖-V₂ (-r) (p + x + x') - -V₂ (-r) (p + x) - -V₂ (-r) (p + x') + -V₂ (-r) p‖
          = ‖V₂ (-r) (p + x + x') - V₂ (-r) (p + x) - V₂ (-r) (p + x') + V₂ (-r) p‖ := by
            rw [← norm_neg]; congr 1; abel
        _ ≤ _ := h)
    (fun r hr w w' => hΛ (-r) (hneg r hr) w w') (fun r hr w => hζ (-r) (hneg r hr) w)
    hL0 hM0 hΛ0 hω0 hζ0 w w'
  simpa using this

/-- Difference of derivatives from the Lipschitz bound of the difference. -/
theorem norm_fderiv_sub_le_of_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g₁ g₂ : E → F} {w : E}
    (h₁ : DifferentiableAt ℝ g₁ w) (h₂ : DifferentiableAt ℝ g₂ w) {G : ℝ} (hG : 0 ≤ G)
    (hlip : ∀ w', ‖(g₁ w' - g₁ w) - (g₂ w' - g₂ w)‖ ≤ G * ‖w' - w‖) :
    ‖fderiv ℝ g₁ w - fderiv ℝ g₂ w‖ ≤ G := by
  rw [← fderiv_sub h₁ h₂]
  refine norm_fderiv_le_of_lip' ℝ hG (Filter.Eventually.of_forall fun w' => ?_)
  have e : (g₁ - g₂) w' - (g₁ - g₂) w = (g₁ w' - g₁ w) - (g₂ w' - g₂ w) := by
    simp only [Pi.sub_apply]; abel
  rw [e]; exact hlip w'

/-- `D(F ∘ Zi) − D(F ∘ Yi)` from `‖Zi − Yi‖`, `‖DZi − DYi‖`, `DF` bounded and Lipschitz. -/
theorem norm_fderiv_comp_sub_le {F : E → ℝ} {Zi Yi : E → E} {w : E} (hF : Differentiable ℝ F)
    (hZ : DifferentiableAt ℝ Zi w) (hY : DifferentiableAt ℝ Yi w) {M₁ M₂ Λ : ℝ} (hM₂ : 0 ≤ M₂)
    (hF1 : ∀ p, ‖fderiv ℝ F p‖ ≤ M₁) (hF2 : ∀ p p', ‖fderiv ℝ F p - fderiv ℝ F p'‖ ≤ M₂ * ‖p - p'‖)
    (hZ1 : ‖fderiv ℝ Zi w‖ ≤ Λ) :
    ‖fderiv ℝ (fun w => F (Zi w)) w - fderiv ℝ (fun w => F (Yi w)) w‖ ≤
      M₂ * ‖Zi w - Yi w‖ * Λ + M₁ * ‖fderiv ℝ Zi w - fderiv ℝ Yi w‖ := by
  have hz : HasFDerivAt (fun w => F (Zi w)) ((fderiv ℝ F (Zi w)).comp (fderiv ℝ Zi w)) w :=
    (hF (Zi w)).hasFDerivAt.comp w hZ.hasFDerivAt
  have hy : HasFDerivAt (fun w => F (Yi w)) ((fderiv ℝ F (Yi w)).comp (fderiv ℝ Yi w)) w :=
    (hF (Yi w)).hasFDerivAt.comp w hY.hasFDerivAt
  rw [hz.fderiv, hy.fderiv]
  have e : (fderiv ℝ F (Zi w)).comp (fderiv ℝ Zi w) - (fderiv ℝ F (Yi w)).comp (fderiv ℝ Yi w) =
      (fderiv ℝ F (Zi w) - fderiv ℝ F (Yi w)).comp (fderiv ℝ Zi w) +
        (fderiv ℝ F (Yi w)).comp (fderiv ℝ Zi w - fderiv ℝ Yi w) := by
    ext v; simp
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (hF2 _ _) hZ1 (norm_nonneg _) (mul_nonneg hM₂ (norm_nonneg _))
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hF1 _) (norm_nonneg _)

end Core

end KineticRiesz.Impl.LaneE.C4
