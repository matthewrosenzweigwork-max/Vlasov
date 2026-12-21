module

public import KineticRiesz.Impl.LaneB.LemStatsA

/-!
# lem:fieldder, step A1 infrastructure: integrating one label first (l.2262-2272)

"For `n ∈ {i,k}`, integrate in `j` first, using the first hit bound, and then apply eq:repeat.
For `n = j`, use eq:weighted in `j` with `y = x_l`, then integrate in `k`."

Generic Tonelli tools under the product law `Measure.pi μ` (lower Lebesgue integrals):
- `lintegral_pi_update`: integrate the label `m` first (B's staged `measurePreserving_update`).
- `lintegral_pi_le_of_update`: a fiber bound in `m` integrates to a bound.
- `lintegral_pi_pair`: a function of two distinct labels integrates against `μ ⊗ μ`
  (B's staged `measurePreserving_pair`).
- `lintegral_pi_pair_le`: `E[S(z_i) G(z_i,z_k)] ≤ (sup_{z_i} ∫ G(z_i,·) dμ) · E S`.
Consumers: lem:fieldder A1 (above), A2 (integrate `j` first, l.2285-2290).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter
open scoped ENNReal

section upd

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

/-- Integrate the label `m` first. -/
theorem lintegral_pi_update (m : ι) {F : (ι → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂Measure.pi μ = ∫⁻ z, ∫⁻ x, F (Function.update z m x) ∂μ m ∂Measure.pi μ := by
  have hmp := KineticRiesz.Impl.LaneB.LemStats.measurePreserving_update μ m
  rw [← hmp.lintegral_comp hF]
  exact lintegral_prod _ (hF.comp hmp.measurable).aemeasurable

/-- A fiber bound in the label `m` integrates to a bound. -/
theorem lintegral_pi_le_of_update (m : ι) {F G : (ι → E) → ℝ≥0∞} (hF : Measurable F)
    (hG : ∀ z, ∫⁻ x, F (Function.update z m x) ∂μ m ≤ G z) :
    ∫⁻ z, F z ∂Measure.pi μ ≤ ∫⁻ z, G z ∂Measure.pi μ := by
  rw [lintegral_pi_update μ m hF]
  exact lintegral_mono hG

end upd

section pair

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

/-- A function of two distinct labels integrates against `μ ⊗ μ`. -/
theorem lintegral_pi_pair {i k : Fin N} (hik : i ≠ k) {g : E × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Z, g (Z i, Z k) ∂(Measure.pi fun _ : Fin N => μ) = ∫⁻ q, g q ∂(μ.prod μ) :=
  (KineticRiesz.Impl.LaneB.LemStats.measurePreserving_pair μ hik).lintegral_comp hg

/-- `E[S(z_i) G(z_i, z_k)] ≤ B · E[S]` when `∫ G(a, ·) dμ ≤ B` for every `a`. -/
theorem lintegral_pi_pair_le {i k : Fin N} (hik : i ≠ k) {S : E → ℝ≥0∞} {G : E → E → ℝ≥0∞}
    (hS : Measurable S) (hG : Measurable (Function.uncurry G)) {B : ℝ≥0∞}
    (hB : ∀ a, ∫⁻ b, G a b ∂μ ≤ B) :
    ∫⁻ Z, S (Z i) * G (Z i) (Z k) ∂(Measure.pi fun _ : Fin N => μ) ≤ B * ∫⁻ a, S a ∂μ := by
  have hm : Measurable fun q : E × E => S q.1 * G q.1 q.2 :=
    (hS.comp measurable_fst).mul hG
  rw [lintegral_pi_pair μ hik (g := fun q : E × E => S q.1 * G q.1 q.2) hm,
    lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ a, ∫⁻ b, S a * G a b ∂μ ∂μ = ∫⁻ a, S a * ∫⁻ b, G a b ∂μ ∂μ := by
        refine lintegral_congr fun a => ?_
        exact lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))
    _ ≤ ∫⁻ a, S a * B ∂μ := lintegral_mono fun a => by gcongr; exact hB a
    _ = B * ∫⁻ a, S a ∂μ := by
        rw [lintegral_mul_const _ hS, mul_comm]

/-- A function of one label integrates against `μ`. -/
theorem lintegral_pi_single (i : Fin N) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Z, g (Z i) ∂(Measure.pi fun _ : Fin N => μ) = ∫⁻ a, g a ∂μ :=
  (measurePreserving_eval (fun _ : Fin N => μ) i).lintegral_comp hg

/-- A1 core (l.2262-2272), generic form. For distinct labels `i, j, k`, with the hit factor `I`
(which may include the good-event indicator of the other sources), the score factors `S_i, S_j`,
the derivative majorant `G(z_i,z_k)` and the singular weight `W(y,z) = 1 + |y - x|^{-α}`:
the `n ∈ {i,k}` term and the two `n = j` terms together satisfy
`E[I S_i S_j G_{ik} (W_{ik} + W_{ij} + W_{kj})] ≤ (A₁ R + 2 A₂ Q) E[S_i]`, given the first hit bound
`A₁` and eq:weighted `A₂` in `z_j` (at `y = z_i` and `y = z_k`), eq:repeat `R` and `E_k G ≤ Q`. -/
theorem a1_core {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {I : (Fin N → E) → ℝ≥0∞} {Si Sj : E → ℝ≥0∞} {G W : E → E → ℝ≥0∞}
    (hI : Measurable I) (hSi : Measurable Si) (hSj : Measurable Sj)
    (hG : Measurable (Function.uncurry G)) (hW : Measurable (Function.uncurry W))
    {A₁ A₂ R Q : ℝ≥0∞}
    (h1 : ∀ Z : Fin N → E, ∫⁻ x, I (Function.update Z j x) * Sj x ∂μ ≤ A₁)
    (h2 : ∀ (Z : Fin N → E) (y : E), ∫⁻ x, I (Function.update Z j x) * Sj x * W y x ∂μ ≤ A₂)
    (hR : ∀ a, ∫⁻ b, G a b * W a b ∂μ ≤ R) (hQ : ∀ a, ∫⁻ b, G a b ∂μ ≤ Q) :
    ∫⁻ Z, I Z * Si (Z i) * Sj (Z j) * G (Z i) (Z k) *
        (W (Z i) (Z k) + W (Z i) (Z j) + W (Z k) (Z j)) ∂(Measure.pi fun _ : Fin N => μ) ≤
      (A₁ * R + 2 * A₂ * Q) * ∫⁻ a, Si a ∂μ := by
  have hWc : ∀ y, Measurable (W y) := fun y => hW.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable fun Z : Fin N → E => I Z * Si (Z i) * Sj (Z j) * G (Z i) (Z k) *
      (W (Z i) (Z k) + W (Z i) (Z j) + W (Z k) (Z j)) := by
    have hpi := measurable_pi_apply (X := fun _ : Fin N => E)
    refine (((hI.mul (hSi.comp (hpi i))).mul (hSj.comp (hpi j))).mul
      (hG.comp ((hpi i).prodMk (hpi k)))).mul ?_
    exact ((hW.comp ((hpi i).prodMk (hpi k))).add (hW.comp ((hpi i).prodMk (hpi j)))).add
      (hW.comp ((hpi k).prodMk (hpi j)))
  have hfib : ∀ Z : Fin N → E, Measurable fun x => I (Function.update Z j x) :=
    fun Z => hI.comp (measurable_update Z)
  refine (lintegral_pi_le_of_update (fun _ : Fin N => μ) j hF
    (G := fun Z => Si (Z i) * (G (Z i) (Z k) * (A₁ * W (Z i) (Z k) + 2 * A₂))) fun Z => ?_).trans ?_
  · simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hjk.symm]
    set a := Z i
    set b := Z k
    have e : ∀ x, I (Function.update Z j x) * Si a * Sj x * G a b * (W a b + W a x + W b x) =
        Si a * G a b * (W a b * (I (Function.update Z j x) * Sj x) +
          I (Function.update Z j x) * Sj x * W a x + I (Function.update Z j x) * Sj x * W b x) :=
      fun x => by ring
    simp_rw [e]
    have hm0 := hfib Z
    have hWa := hWc a
    have hWb := hWc b
    have hm1 : Measurable fun x => I (Function.update Z j x) * Sj x := by fun_prop
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ (by fun_prop),
      lintegral_add_right _ (by fun_prop), lintegral_const_mul _ hm1]
    have hle : W a b * ∫⁻ x, I (Function.update Z j x) * Sj x ∂μ +
        ∫⁻ x, I (Function.update Z j x) * Sj x * W a x ∂μ +
        ∫⁻ x, I (Function.update Z j x) * Sj x * W b x ∂μ ≤ A₁ * W a b + 2 * A₂ := by
      have := h1 Z; have := h2 Z a; have := h2 Z b
      calc _ ≤ W a b * A₁ + A₂ + A₂ := by gcongr
        _ = A₁ * W a b + 2 * A₂ := by ring
    calc Si a * G a b * _ ≤ Si a * G a b * (A₁ * W a b + 2 * A₂) := by gcongr
      _ = Si a * (G a b * (A₁ * W a b + 2 * A₂)) := by ring
  · have hG' : Measurable (Function.uncurry fun a b => G a b * (A₁ * W a b + 2 * A₂)) :=
      hG.mul ((hW.const_mul _).add measurable_const)
    refine lintegral_pi_pair_le μ hik hSi hG' fun a => ?_
    have hGa : Measurable (G a) := hG.comp (measurable_const.prodMk measurable_id)
    have e : ∀ b, G a b * (A₁ * W a b + 2 * A₂) = A₁ * (G a b * W a b) + 2 * A₂ * G a b :=
      fun b => by ring
    simp_rw [e]
    have hWa := hWc a
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ hGa]
    gcongr
    · exact hR a
    · exact hQ a

end pair

end KineticRiesz.Impl.LaneC.LemFieldderAux
