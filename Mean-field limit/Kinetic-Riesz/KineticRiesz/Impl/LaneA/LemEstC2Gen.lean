module

public import KineticRiesz.Impl.LaneA.LemEstC1Gap
public import KineticRiesz.LaneE.FlowC1

/-!
# lem:est LE-9b, part 3 generic tools (author A): uniform `C^{1,1}` of the backward comparison maps

Generic lemmas for 9b-3 (notes/LE9B_ROUTE.txt, UPDATE (R13)):
- `absorb_iter`: absorption without a supremum: if a family of bounds `q_j ≤ X w_j` holds for some `X₀`, and
  `X` implies `α + β X` with `0 ≤ β ≤ 1/2`, then it holds with `2α` (limit of the iterates).
- `comp_deriv_lip`: the derivative of a composition `F ∘ G` is Lipschitz with constant
  `Lip(DF) ℓ_G² + ℓ_F Lip(DG)`.
- `flow_props_bwd`: E's `FlowC1.flow_props_fwd` for a flow run backward from base `b` to `a ≤ b`, with the local
  step bound `τ ≥ b - a` (time reflection, as in E's two-sided `flow_props`, which uses the global `T`).
Constants are the displayed ones only (PRD-67 P-2).
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstC2Gen

/-- **Absorption by iteration.** -/
theorem absorb_iter {ι : Type*} {q w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {α β X₀ : ℝ} (hα : 0 ≤ α)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) (hX₀ : ∀ j, q j ≤ X₀ * w j)
    (hstep : ∀ X, (∀ j, q j ≤ X * w j) → ∀ j, q j ≤ (α + β * X) * w j) :
    ∀ j, q j ≤ 2 * α * w j := by
  have hmono : ∀ X Y, X ≤ Y → (∀ j, q j ≤ X * w j) → ∀ j, q j ≤ Y * w j := fun X Y hXY h j =>
    (h j).trans (mul_le_mul_of_nonneg_right hXY (hw j))
  have key : ∀ n : ℕ, ∀ j, q j ≤ (2 * α + β ^ n * |X₀|) * w j := by
    intro n
    induction n with
    | zero =>
      refine hmono X₀ _ ?_ hX₀
      have := le_abs_self X₀
      simp only [pow_zero, one_mul]
      linarith
    | succ n ih =>
      refine hmono _ _ ?_ (hstep _ ih)
      have h1 : 0 ≤ β ^ n * |X₀| := mul_nonneg (pow_nonneg hβ0 n) (abs_nonneg _)
      have h2 : 2 * α * β ≤ α := by nlinarith
      have e : β ^ (n + 1) * |X₀| = β * (β ^ n * |X₀|) := by ring
      rw [e]
      nlinarith
  intro j
  have hlim : Tendsto (fun n : ℕ => (2 * α + β ^ n * |X₀|) * w j) atTop (𝓝 ((2 * α + 0 * |X₀|) * w j)) :=
    ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 (by linarith)).mul_const _))).mul_const _
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n j

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Derivative of a composition is Lipschitz.** -/
theorem comp_deriv_lip {F G : X → X} {DF DG : X → X →L[ℝ] X} (hF : ∀ x, HasFDerivAt F (DF x) x)
    (hG : ∀ x, HasFDerivAt G (DG x) x) {ℓF MF ℓG MG : ℝ} (hℓF0 : 0 ≤ ℓF) (hMF0 : 0 ≤ MF)
    (hℓF : ∀ x, ‖DF x‖ ≤ ℓF) (hMF : ∀ x x', ‖DF x - DF x'‖ ≤ MF * ‖x - x'‖) (hℓG : ∀ x, ‖DG x‖ ≤ ℓG)
    (hMG : ∀ x x', ‖DG x - DG x'‖ ≤ MG * ‖x - x'‖) (z z' : X) :
    HasFDerivAt (fun x => F (G x)) ((DF (G z)).comp (DG z)) z ∧
      ‖(DF (G z)).comp (DG z) - (DF (G z')).comp (DG z')‖ ≤ (MF * ℓG * ℓG + ℓF * MG) * ‖z - z'‖ := by
  refine ⟨(hF (G z)).comp z (hG z), ?_⟩
  have hℓG0 : 0 ≤ ℓG := (norm_nonneg _).trans (hℓG z)
  have hGz := LemEstC1Gap.lip_of_deriv_bound hG hℓG z z'
  have e : (DF (G z)).comp (DG z) - (DF (G z')).comp (DG z') =
      (DF (G z) - DF (G z')).comp (DG z) + (DF (G z')).comp (DG z - DG z') := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(DF (G z) - DF (G z')).comp (DG z)‖ ≤ MF * ℓG * ℓG * ‖z - z'‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h3 : ‖DF (G z) - DF (G z')‖ ≤ MF * (ℓG * ‖z - z'‖) :=
      (hMF _ _).trans (mul_le_mul_of_nonneg_left hGz hMF0)
    have := mul_le_mul h3 (hℓG z) (norm_nonneg _) (by positivity)
    nlinarith
  have h2 : ‖(DF (G z')).comp (DG z - DG z')‖ ≤ ℓF * MG * ‖z - z'‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul (hℓF (G z')) (hMG z z') (norm_nonneg _) hℓF0
    nlinarith
  nlinarith

end KineticRiesz.Impl.LaneA.LemEstC2Gen

namespace KineticRiesz.Impl.LaneA.LemEstC2Gen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Backward flow properties with a local step bound.** A flow `Z` with base `b` (`Z b = id`) run back to
`a ≤ b`, for a field with `‖DV‖ ≤ L`, `Lip DV ≤ M` on `[a, b]`, and `b - a ≤ τ`. -/
theorem flow_props_bwd {a b τ : ℝ} {V : ℝ → E → E} {DV : ℝ → E → E →L[ℝ] E} {L M B : ℝ}
    {Z : ℝ → E → E} (hab : a ≤ b) (hτ : b - a ≤ τ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hV : ∀ r ∈ Icc a b, ∀ p, HasFDerivAt (V r) (DV r p) p)
    (hDV : ∀ r ∈ Icc a b, ∀ p, ‖DV r p‖ ≤ L)
    (hDVl : ∀ r ∈ Icc a b, ∀ p q, ‖DV r p - DV r q‖ ≤ M * ‖p - q‖)
    (hV0 : ∀ r ∈ Icc a b, ‖V r 0‖ ≤ B)
    (hZ : ∀ z, ∀ r ∈ Icc a b, HasDerivWithinAt (fun r => Z r z) (V r (Z r z)) (Icc a b) r)
    (hZ0 : ∀ z, Z b z = z) :
    ContDiff ℝ 1 (Z a) ∧ (∀ z, ‖fderiv ℝ (Z a) z‖ ≤ Real.exp (L * τ)) ∧
      ∀ z z', ‖fderiv ℝ (Z a) z - fderiv ℝ (Z a) z'‖ ≤
        M * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ)) * ‖z - z'‖ := by
  have hmaps : MapsTo (fun r : ℝ => -r) (Icc (-b) (-a)) (Icc a b) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hneg : ∀ r ∈ Icc (-b) (-a), -r ∈ Icc a b := fun r hr => hmaps hr
  have := KineticRiesz.LaneE.FlowC1.flow_props_fwd (a := -b) (b := -a) (τ := τ)
    (V := fun r p => -V (-r) p) (DV := fun r p => -DV (-r) p) (Z := fun r z => Z (-r) z) (B := B)
    (neg_le_neg hab) (by linarith) hL hM hB
    (fun r hr p => (hV (-r) (hneg r hr) p).neg)
    (fun r hr p => by simpa using hDV (-r) (hneg r hr) p)
    (fun r hr p q => by
      rw [neg_sub_neg, norm_sub_rev]; exact hDVl (-r) (hneg r hr) p q)
    (fun r hr => by simpa using hV0 (-r) (hneg r hr))
    (fun z r hr => by
      have h := (hZ z (-r) (hneg r hr)).scomp r (hasDerivWithinAt_neg r (Icc (-b) (-a))) hmaps
      simpa [Function.comp_def] using h)
    (fun z => by simpa using hZ0 z)
  simp only [neg_neg] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩

end KineticRiesz.Impl.LaneA.LemEstC2Gen
