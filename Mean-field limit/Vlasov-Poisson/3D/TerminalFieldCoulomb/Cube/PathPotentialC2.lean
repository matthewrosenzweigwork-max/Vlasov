import Mathlib
import TerminalFieldCoulomb.Cube.CLMEvalC2
import TerminalFieldCoulomb.Cube.PathWeightDensity

/-!
# `C²` regularity and bounds of the path potential (A57 item 4 / A61 remainder; the corresponding source passage, the corresponding source passage)

For `U = u(σ, ·) ∈ C³(Phase1)` with bounded `DU, D²U, D³U` and clip compensators
`cⱼ(σ, ·) = clipTerm … σ · j ∈ C²(Cfg N)` with bounded `c, Dc, D²c`, the path potential
`V(σ, y) = ∑ⱼ DU(yⱼ)(0, cⱼ(y))` (`pathPotential`) is `C²` in `y ∈ PS N` with the bounds
`N a₀c₀`, `N (a₀c₁ + a₁c₀)`, `N (a₀c₂ + 2a₁c₁ + a₂c₀)` (`pathPotential_C2`), by
`contDiff_two_clm_apply_bounds` applied to `A = DU ∘ πⱼ`, `c = (0, cⱼ ∘ fst)` and summation over `j`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Function Finset
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- The `j`-th particle `(xⱼ, vⱼ)` as a continuous linear map `PS N → Phase1`. -/
noncomputable def psProjL (N : ℕ) (j : Fin N) : PS N →L[ℝ] Phase1 :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) j).comp
      (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N))).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) j).comp
      (ContinuousLinearMap.snd ℝ (Cfg N) (Cfg N)))

theorem psProjL_apply {N : ℕ} (j : Fin N) (y : PS N) : psProjL N j y = (y.1 j, y.2 j) := rfl

theorem norm_psProjL_le (N : ℕ) (j : Fin N) : ‖psProjL N j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul, psProjL_apply]
    calc ‖((y.1 j, y.2 j) : Phase1)‖ = max ‖y.1 j‖ ‖y.2 j‖ := Prod.norm_def _
      _ ≤ ‖y‖ := max_le ((norm_le_pi_norm _ j).trans (norm_fst_le y))
        ((norm_le_pi_norm _ j).trans (norm_snd_le y))

/-- `w ↦ (0, w)` as a continuous linear map `Space → Phase1`. -/
noncomputable def inclSndL : Space →L[ℝ] Phase1 := ContinuousLinearMap.inr ℝ Space Space

theorem inclSndL_apply (w : Space) : inclSndL w = (0, w) := rfl

theorem norm_inclSndL_le : ‖inclSndL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, inclSndL_apply]
    calc ‖((0, w) : Phase1)‖ = max ‖(0 : Space)‖ ‖w‖ := Prod.norm_def _
      _ ≤ ‖w‖ := max_le (by rw [norm_zero]; exact norm_nonneg _) le_rfl

set_option maxSynthPendingDepth 4 in
/-- **`C²` bounds for one summand** `y ↦ DU(yⱼ)(0, c(y.1))` of the path potential. -/
theorem pathSummand_C2 {N : ℕ} (j : Fin N) {U : Phase1 → ℝ} (hU : ContDiff ℝ 3 U)
    {a₀ a₁ a₂ : ℝ} (h₀ : ∀ z, ‖fderiv ℝ U z‖ ≤ a₀)
    (h₁ : ∀ z, ‖fderiv ℝ (fderiv ℝ U) z‖ ≤ a₁)
    (h₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ U)) z‖ ≤ a₂)
    {c : Cfg N → Space} (hc : ContDiff ℝ 2 c) {c₀ c₁ c₂ : ℝ} (hc₀ : ∀ x, ‖c x‖ ≤ c₀)
    (hc₁ : ∀ x, ‖fderiv ℝ c x‖ ≤ c₁) (hc₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ c) x‖ ≤ c₂) :
    ContDiff ℝ 2 (fun y : PS N => fderiv ℝ U (y.1 j, y.2 j) (0, c y.1)) ∧
      (∀ y : PS N, |fderiv ℝ U (y.1 j, y.2 j) (0, c y.1)| ≤ a₀ * c₀) ∧
      (∀ y : PS N, ‖fderiv ℝ (fun y : PS N => fderiv ℝ U (y.1 j, y.2 j) (0, c y.1)) y‖ ≤
        a₀ * c₁ + a₁ * c₀) ∧
      ∀ y : PS N, ‖fderiv ℝ (fderiv ℝ (fun y : PS N => fderiv ℝ U (y.1 j, y.2 j) (0, c y.1))) y‖ ≤
        a₀ * c₂ + 2 * (a₁ * c₁) + a₂ * c₀ := by
  have hU1 : ContDiff ℝ 2 (fderiv ℝ U) := hU.fderiv_right (m := 2) (by norm_num)
  have hπ := norm_psProjL_le N j
  have hA : ContDiff ℝ 2 (fun y : PS N => fderiv ℝ U (psProjL N j y)) :=
    hU1.comp (psProjL N j).contDiff
  have hc' : ContDiff ℝ 2 (fun y : PS N => inclSndL (c y.1)) :=
    inclSndL.contDiff.comp (hc.comp (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)).contDiff)
  have hfst : ‖ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [one_mul]; exact norm_fst_le y
  -- bounds for `A = DU ∘ πⱼ`
  have iA : ∀ (i : ℕ) (y : PS N), i ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun y : PS N => fderiv ℝ U (psProjL N j y)) y‖ ≤
        ‖iteratedFDeriv ℝ (i + 1) U (psProjL N j y)‖ := by
    intro i y hi
    have := norm_iteratedFDeriv_comp_clm_le (g := fderiv ℝ U) hU1 (psProjL N j) hπ y
      (i := i) (by exact_mod_cast hi)
    rw [one_pow, mul_one, norm_iteratedFDeriv_fderiv] at this
    exact this
  -- bounds for `c' = (0, c ∘ fst)`
  have ic : ∀ (i : ℕ) (y : PS N), i ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun y : PS N => inclSndL (c y.1)) y‖ ≤
        ‖iteratedFDeriv ℝ i c y.1‖ := by
    intro i y hi
    have h1 := norm_iteratedFDeriv_comp_clm_le (g := c) hc (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N))
      hfst y (i := i) (by exact_mod_cast hi)
    have h2 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left inclSndL
      (f := fun y : PS N => c y.1) (x := y) (n := i) (N := 2)
      (hc.comp (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)).contDiff).contDiffAt (by exact_mod_cast hi)
    rw [one_pow, mul_one] at h1
    have h3 : (fun y : PS N => inclSndL (c y.1)) = inclSndL ∘ (fun y : PS N => c y.1) := rfl
    rw [h3]
    refine h2.trans ?_
    calc ‖inclSndL‖ * ‖iteratedFDeriv ℝ i (fun y : PS N => c y.1) y‖
        ≤ 1 * ‖iteratedFDeriv ℝ i (c ∘ ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)) y‖ :=
          mul_le_mul norm_inclSndL_le le_rfl (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact h1
  have := contDiff_two_clm_apply_bounds (A := fun y : PS N => fderiv ℝ U (psProjL N j y))
    (c := fun y : PS N => inclSndL (c y.1)) hA hc' (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
    (fun y => h₀ _)
    (fun y => by
      rw [← norm_iteratedFDeriv_one]
      exact (iA 1 y (by norm_num)).trans (by rw [← norm_fderiv_fderiv_eq_iter]; exact h₁ _))
    (fun y => by
      rw [norm_fderiv_fderiv_eq_iter]
      exact (iA 2 y (by norm_num)).trans (by rw [← norm_fderiv_fderiv_fderiv_eq_iter]; exact h₂ _))
    (fun y => by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun y : PS N => inclSndL (c y.1))]
      exact (ic 0 y (by norm_num)).trans (by rw [norm_iteratedFDeriv_zero]; exact hc₀ _))
    (fun y => by
      rw [← norm_iteratedFDeriv_one]
      exact (ic 1 y (by norm_num)).trans (by rw [norm_iteratedFDeriv_one]; exact hc₁ _))
    (fun y => by
      rw [norm_fderiv_fderiv_eq_iter]
      exact (ic 2 y (by norm_num)).trans (by rw [← norm_fderiv_fderiv_eq_iter]; exact hc₂ _))
  exact this

set_option maxSynthPendingDepth 4 in
/-- **`C²` bounds for a finite sum** of `C²` functions with uniform bounds. -/
theorem contDiff_two_sum_bounds {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) {f : ι → X → ℝ} {f₀ f₁ f₂ : ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i))
    (h₀ : ∀ i ∈ s, ∀ z, |f i z| ≤ f₀) (h₁ : ∀ i ∈ s, ∀ z, ‖fderiv ℝ (f i) z‖ ≤ f₁)
    (h₂ : ∀ i ∈ s, ∀ z, ‖fderiv ℝ (fderiv ℝ (f i)) z‖ ≤ f₂) :
    ContDiff ℝ 2 (fun z => ∑ i ∈ s, f i z) ∧ (∀ z, |∑ i ∈ s, f i z| ≤ s.card * f₀) ∧
      (∀ z, ‖fderiv ℝ (fun z => ∑ i ∈ s, f i z) z‖ ≤ s.card * f₁) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) z‖ ≤ s.card * f₂ := by
  have hd : ∀ i ∈ s, Differentiable ℝ (f i) := fun i hi => (hf i hi).differentiable (by norm_num)
  have hd1 : ∀ i ∈ s, Differentiable ℝ (fderiv ℝ (f i)) := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e1 : fderiv ℝ (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, fderiv ℝ (f i) z :=
    funext fun z => fderiv_fun_sum fun i hi => (hd i hi) z
  refine ⟨ContDiff.sum hf, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i hi => h₀ i hi z)).trans (by simp)
  · rw [e1]
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i hi => h₁ i hi z)).trans (by simp)
  · rw [e1, fderiv_fun_sum (A := fun i => fderiv ℝ (f i)) (u := s) fun i hi => (hd1 i hi) z]
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i hi => h₂ i hi z)).trans (by simp)

set_option maxSynthPendingDepth 4 in
/-- **`C²` regularity and bounds of `pathPotential`** (the corresponding source passage, the corresponding source passage): if `u σ ∈ C³` with bounded
`D(u σ), D²(u σ), D³(u σ)` (`a₀, a₁, a₂`) and each clip compensator `cⱼ(σ, ·)` is `C²` with bounds
`c₀, c₁, c₂`, then `y ↦ V(σ, y)` is `C²` with the sum of the Leibniz bounds over `j`. -/
theorem pathPotential_C2 {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ}
    {E : ℝ → Space → Space} {u : ℝ → Phase1 → ℝ} {σ : ℝ} (hU : ContDiff ℝ 3 (u σ))
    {a₀ a₁ a₂ : ℝ} (h₀ : ∀ z, ‖fderiv ℝ (u σ) z‖ ≤ a₀)
    (h₁ : ∀ z, ‖fderiv ℝ (fderiv ℝ (u σ)) z‖ ≤ a₁)
    (h₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u σ))) z‖ ≤ a₂) {c₀ c₁ c₂ : ℝ}
    (hc : ∀ j : Fin N,
      ContDiff ℝ 2 (fun x : Cfg N => clipTerm ψ ξ a b E N σ x j) ∧
        (∀ x, ‖clipTerm ψ ξ a b E N σ x j‖ ≤ c₀) ∧
        (∀ x, ‖fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b E N σ x j) x‖ ≤ c₁) ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b E N σ x j)) x‖ ≤ c₂) :
    ContDiff ℝ 2 (pathPotential ψ ξ a b E N u σ) ∧
      (∀ y, |pathPotential ψ ξ a b E N u σ y| ≤ N * (a₀ * c₀)) ∧
      (∀ y, ‖fderiv ℝ (pathPotential ψ ξ a b E N u σ) y‖ ≤ N * (a₀ * c₁ + a₁ * c₀)) ∧
      ∀ y, ‖fderiv ℝ (fderiv ℝ (pathPotential ψ ξ a b E N u σ)) y‖ ≤
        N * (a₀ * c₂ + 2 * (a₁ * c₁) + a₂ * c₀) := by
  have := contDiff_two_sum_bounds (Finset.univ : Finset (Fin N))
    (f := fun (j : Fin N) (y : PS N) =>
      fderiv ℝ (u σ) (y.1 j, y.2 j) (0, clipTerm ψ ξ a b E N σ y.1 j))
    (f₀ := a₀ * c₀) (f₁ := a₀ * c₁ + a₁ * c₀) (f₂ := a₀ * c₂ + 2 * (a₁ * c₁) + a₂ * c₀)
    (fun j _ => (pathSummand_C2 j hU h₀ h₁ h₂ (hc j).1 (hc j).2.1 (hc j).2.2.1 (hc j).2.2.2).1)
    (fun j _ => (pathSummand_C2 j hU h₀ h₁ h₂ (hc j).1 (hc j).2.1 (hc j).2.2.1 (hc j).2.2.2).2.1)
    (fun j _ => (pathSummand_C2 j hU h₀ h₁ h₂ (hc j).1 (hc j).2.1 (hc j).2.2.1 (hc j).2.2.2).2.2.1)
    (fun j _ => (pathSummand_C2 j hU h₀ h₁ h₂ (hc j).1 (hc j).2.1 (hc j).2.2.1 (hc j).2.2.2).2.2.2)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

end TerminalFieldCoulomb.Cube
