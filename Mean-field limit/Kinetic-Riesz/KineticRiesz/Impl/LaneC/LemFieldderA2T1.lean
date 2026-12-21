module

public import KineticRiesz.Impl.LaneC.LemFieldderA2Mom
public import KineticRiesz.Impl.LaneC.LemFieldderA2Indep

/-!
# lem:fieldder node 13 (A2), piece (d): term 1 of the coloured sum (l.2300-2316)

For disjoint colour classes `I₁, I₂`, with `D₁ = ∂_{v_i}P_{i·}` centred (`E_k ∂_{v_i}P_{ik} = 0`) and
`ℓ = L_t(z_i, ·)` at the fixed point `z_i`:
`E‖Σ_{k∈I₁} Σ_{n∈I₂} D₁(z_k) ℓ(z_n)‖ ≤ E‖Σ_{I₁} D₁‖ · E‖Σ_{I₂} ℓ‖`
(independence of the colours, `lintegral_mul_disjoint`), then eq:singlemoment at `p₀` for the
matrices (`clm_singlemoment`) and the `L^p` bound for the field (input `λ`).
Consumer: the A2 assembly (`a2_term1` with `ℓ = L_t(a, ·)`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

/-- The constant of `clm_singlemoment`. -/
@[expose] def cClm (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (d : ℝ≥0∞) ^ p * ((d : ℝ≥0∞) ^ p * d * 2 ^ p) * d

/-- The constant of `vec_singlemoment`. -/
@[expose] def cVec (d : ℕ) (p : ℝ) : ℝ≥0∞ := (d : ℝ≥0∞) ^ p * d * 2 ^ p

section t1

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

/-- `E ‖X(z_k)‖^p = ∫ ‖X‖^p dμ` under the product law. -/
theorem lintegral_pi_coord {k : Fin N} {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G (z k) ∂(Measure.pi fun _ : Fin N => μ) = ∫⁻ x, G x ∂μ :=
  (measurePreserving_eval (fun _ : Fin N => μ) k).lintegral_comp hG

/-- Matrix eq:singlemoment in `L¹` form, for an i.i.d. centred family `X(z_k)`. -/
theorem clm_sum_L1 {p₀ : ℝ} (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2) (I : Finset (Fin N))
    {X : E → (Pos d →L[ℝ] Pos d)} (hXm : Measurable X)
    (hXc : Integrable X μ ∧ ∫ x, X x ∂μ = 0) {β : ℝ≥0∞}
    (hXp : ∫⁻ x, ‖X x‖ₑ ^ p₀ ∂μ ≤ β) :
    ∫⁻ z, ‖∑ k ∈ I, X (z k)‖ₑ ∂(Measure.pi fun _ : Fin N => μ) ≤
      (cClm d p₀ * I.card * β) ^ (1 / p₀) := by
  set P := Measure.pi fun _ : Fin N => μ
  have hm : Measurable fun z : Fin N → E => ‖∑ k ∈ I, X (z k)‖ₑ :=
    (Finset.measurable_sum I fun k _ => hXm.comp (measurable_pi_apply k)).enorm
  refine (lintegral_le_rpow_of_moment hm.aemeasurable hp1).trans
    (ENNReal.rpow_le_rpow ?_ (by have : 0 < p₀ := by linarith
                                 positivity))
  have hsm := clm_singlemoment (fun _ : Fin N => μ) I (fun k z => X (z k)) hp1 hp2
    (fun k _ => (hXm.comp (measurable_pi_apply k)).aestronglyMeasurable)
    (fun k _ z z' h1 _ => by simp only [h1])
    (fun k _ => ae_of_all _ fun z => by
      simp only [Function.update_self]; exact hXc)
  refine hsm.trans ?_
  rw [show cClm d p₀ * I.card * β = cClm d p₀ * ∑ _k ∈ I, β by
    rw [Finset.sum_const, nsmul_eq_mul]; ring]
  refine mul_le_mul' (le_of_eq rfl) (Finset.sum_le_sum fun k _ => ?_)
  rw [lintegral_pi_coord μ (G := fun x => ‖X x‖ₑ ^ p₀) (hXm.enorm.pow_const p₀)]
  exact hXp

/-- **A2 term 1** (l.2300-2316): for disjoint colours,
`E‖Σ_{k∈I₁} Σ_{n∈I₂} D₁(z_k) ℓ(z_n)‖ ≤ (cClm·|I₁|·β)^{1/p₀} · λ^{1/p}`. -/
theorem a2_term1 {p₀ p : ℝ} (hp01 : 1 ≤ p₀) (hp02 : p₀ ≤ 2) (hp1 : 1 ≤ p)
    {I₁ I₂ : Finset (Fin N)} (hI : Disjoint I₁ I₂)
    {D₁ : E → (Pos d →L[ℝ] Pos d)} (hDm : Measurable D₁)
    (hDc : Integrable D₁ μ ∧ ∫ x, D₁ x ∂μ = 0) {β : ℝ≥0∞}
    (hDp : ∫⁻ x, ‖D₁ x‖ₑ ^ p₀ ∂μ ≤ β)
    {ℓ : E → Pos d} (hℓm : Measurable ℓ) {lam : ℝ≥0∞}
    (hℓp : ∫⁻ z, ‖∑ n ∈ I₂, ℓ (z n)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤ lam) :
    ∫⁻ z, ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (ℓ (z n))‖ₑ ∂(Measure.pi fun _ : Fin N => μ) ≤
      (cClm d p₀ * I₁.card * β) ^ (1 / p₀) * lam ^ (1 / p) := by
  set P := Measure.pi fun _ : Fin N => μ
  have hne : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨z₀⟩ := hne
  have hF : Measurable fun z : Fin N → E => ‖∑ k ∈ I₁, D₁ (z k)‖ₑ :=
    (Finset.measurable_sum I₁ fun k _ => hDm.comp (measurable_pi_apply k)).enorm
  have hG : Measurable fun z : Fin N → E => ‖∑ n ∈ I₂, ℓ (z n)‖ₑ :=
    (Finset.measurable_sum I₂ fun n _ => hℓm.comp (measurable_pi_apply n)).enorm
  have hpt : ∀ z : Fin N → E, ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (ℓ (z n))‖ₑ ≤
      ‖∑ k ∈ I₁, D₁ (z k)‖ₑ * ‖∑ n ∈ I₂, ℓ (z n)‖ₑ := by
    intro z
    have e : ∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (ℓ (z n)) =
        (∑ k ∈ I₁, D₁ (z k)) (∑ n ∈ I₂, ℓ (z n)) := by
      rw [ContinuousLinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ => (map_sum _ _ _).symm
    rw [e]; exact ContinuousLinearMap.le_opENorm _ _
  have hL1 : ∫⁻ z, ‖∑ n ∈ I₂, ℓ (z n)‖ₑ ∂P ≤ lam ^ (1 / p) :=
    (lintegral_le_rpow_of_moment hG.aemeasurable hp1).trans
      (ENNReal.rpow_le_rpow hℓp (by have : 0 < p := by linarith
                                    positivity))
  calc ∫⁻ z, ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (ℓ (z n))‖ₑ ∂P
      ≤ ∫⁻ z, ‖∑ k ∈ I₁, D₁ (z k)‖ₑ * ‖∑ n ∈ I₂, ℓ (z n)‖ₑ ∂P := lintegral_mono hpt
    _ = (∫⁻ z, ‖∑ k ∈ I₁, D₁ (z k)‖ₑ ∂P) * ∫⁻ z, ‖∑ n ∈ I₂, ℓ (z n)‖ₑ ∂P :=
        lintegral_mul_disjoint μ hI z₀ hF hG
          (fun z z' h => by
            simp only [Finset.sum_congr rfl fun k hk => congrArg D₁ (h k hk)])
          (fun z z' h => by
            simp only [Finset.sum_congr rfl fun n hn => congrArg ℓ (h n hn)])
    _ ≤ (cClm d p₀ * I₁.card * β) ^ (1 / p₀) * lam ^ (1 / p) :=
        mul_le_mul' (clm_sum_L1 μ hp01 hp02 I₁ hDm hDc hDp) hL1

end t1

end KineticRiesz.Impl.LaneC.LemFieldderAux
