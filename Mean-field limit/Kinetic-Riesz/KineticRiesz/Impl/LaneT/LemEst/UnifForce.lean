module

public import KineticRiesz.Impl.LaneA.LemEstC2Ev
public import KineticRiesz.Impl.LaneA.LemEstCloseEv
public import KineticRiesz.Impl.LaneA.LemEstFlowC1
public import KineticRiesz.Impl.LaneA.LemEstForce
public import KineticRiesz.Impl.LaneF.FieldUnif

/-!
# lem:est helper node UF (helper S2, author T; reviewer QB): the acceleration field of a comparison flow is
bounded and Lipschitz, uniformly in the flow

`compForce_unif`: there are `L`, `Mf`, `N₀`, fixed before `N` and `Ψ`, such that for `N ≥ N₀`, every `Ψ` with
`IsCompFlow`, every species `i` and `u ∈ [0, Tst]`, the field `x ↦ ζ x • selfForce … x + compField … Ψ u x` of
eq:multi is `L`-Lipschitz and bounded by `Mf`.  It is the `O(1)` acceleration input of the characteristic-flow
estimates (T's node 17b-flow, and the 14c-vel node).  It is not a node of A's plan; it is a helper because A's
`compForce_bound_lipschitz` and `compFlow_C1` have `Ψ`-dependent constants.

Provenance (every ingredient reused unchanged):
* A: `LemEstC1Ev.compFlow_C1_ev` (backward flow `2c`-Lipschitz, uniform), `LemEstCloseEv.compFlow_KRM_ev`
  (`Rb`, `Mb`, `N₀`), `LemEstCloseEv.gridWeight_sum_ev` (`∑ ω = 1`), `LemEstC2Field.{bump_C2_bounds, comp_C2_bounds,
  cutoffSelf_iter_bound}`, `LemEstForce.contDiff_cutoffSelf`, `LemEstFlowC1.compFlow_C1`;
* F: `FieldUnif.compField_bound_lipschitz` (Lipschitz constant and bound of the field from `A`, `R`, `Lg`);
* Mathlib: `norm_fderiv_le_of_lipschitz`, `lipschitzWith_of_nnnorm_fderiv_le`.
No new hypothesis: the hypotheses are exactly those of `compFlow_C1_ev` / `compFlow_KRM_ev`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneT.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA

variable {d : ℕ}

/-- **UF: uniform acceleration field.** The acceleration `E_{i,u} = ζ S_i + F_u` of eq:multi is bounded and
Lipschitz with constants fixed before `N` and `Ψ`, for `N ≥ N₀` and every comparison flow. -/
theorem compForce_unif (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ (L : ℝ≥0) (Mf : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N), ∀ u ∈ Icc (0 : ℝ) Tst,
        LipschitzWith L (fun x => ζ x • selfForce s q hq N (side N i) x +
          compField s f₀ (gridWeight N (side N)) Ψ u x) ∧
        ∀ x, ‖ζ x • selfForce s q hq N (side N i) x +
          compField s f₀ (gridWeight N (side N)) Ψ u x‖ ≤ Mf := by
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hf₀ : ∀ z, 0 ≤ f₀ z := Impl.LaneF.bump_nonneg hbump
  have hζ' := hζ
  obtain ⟨-, -, -, -, Φ, hΦ, -⟩ := hζ'
  obtain ⟨c, hc0, hC1⟩ := LemEstC1Ev.compFlow_C1_ev hd hs0 hsd hbump hTst hT hΦ hζ p eo β η lam A A' A''
    R θ nG side hgrid hgrid0
  have hε : (0 : ℝ) < 1 / (2 * (c + 1)) := by positivity
  have hcε : c * (1 / (2 * (c + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨N₁, hN₁⟩ := hC1 _ hε hcε
  obtain ⟨K, δ, Rb, Mb, N₂, -, -, -, hKRM⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hsd hbump hTst hT hζ p eo
    β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨hf2, H₁, H₂, hH₁0, hH₂0, hH₁, hH₂⟩ := LemEstC2Field.bump_C2_bounds hbump
  obtain ⟨Cs0, hCs00, hev0⟩ := LemEstC2Field.cutoffSelf_iter_bound hs0 hζ p eo β η lam A A' A'' R θ nG side
    hgrid 0
  obtain ⟨Cs1, hCs10, hev1⟩ := LemEstC2Field.cutoffSelf_iter_bound hs0 hζ p eo β η lam A A' A'' R θ nG side
    hgrid 1
  have hℓ0 : 0 ≤ 2 * c := by positivity
  have hfc : 0 ≤ fieldConst d s Rb := fieldConst_nonneg hsd1 Rb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((((hev0.and hev1).and
    (LemEstCloseEv.gridWeight_sum_ev (fun hq => (hgrid hq).2) hgrid0)).and (eventually_ge_atTop N₁)).and
    (eventually_ge_atTop N₂))
  set Lg : ℝ≥0 := Real.toNNReal (H₁ * (2 * c)) with hLg
  set Lf : ℝ≥0 := Real.toNNReal (max (1 * ((Lg : ℝ) * fieldConst d s (Rb + 1)))
    (2 * (1 * (Mb * fieldConst d s Rb)))) with hLf
  refine ⟨Real.toNNReal Cs1 + Lf, Cs0 + 1 * (Mb * fieldConst d s Rb), N₀, fun N hN Ψ hΨ i u hu => ?_⟩
  obtain ⟨⟨⟨⟨hS0, hS1⟩, hsum⟩, hN1⟩, hN2⟩ := hN₀ N hN
  have hW : ∑ j, |gridWeight N (side N) j| = 1 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => abs_of_nonneg ?_
    simp only [gridWeight]
    positivity
  obtain ⟨_, Mp, hC1p⟩ := LemEstFlowC1.compFlow_C1 hd1 hs0 hsd1 hf₀ hζ hΨ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hGℓ : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z, ‖fderiv ℝ (Ψ j r 0) z‖ ≤ 2 * c := fun j r hr z => by
    have hl : LipschitzWith (2 * c).toNNReal (Ψ j r 0) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hℓ0]
      exact (hN₁ N hN1 Ψ hΨ j r hr x y).2
    exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_eq (Real.coe_toNNReal _ hℓ0)
  have hGM : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z z',
      ‖fderiv ℝ (Ψ j r 0) z - fderiv ℝ (Ψ j r 0) z'‖ ≤ max Mp 0 * ‖z - z'‖ := fun j r hr z z' =>
    ((hC1p j r hr 0 h0T).2.2 z z').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- Lipschitz bound of the densities, uniform
  have hdensL : ∀ j, LipschitzWith Lg (compDens f₀ Ψ j u) := fun j => by
    refine lipschitzWith_of_nnnorm_fderiv_le (((hreg j u hu).1).differentiable (by norm_num)) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, hLg, Real.coe_toNNReal']
    exact (LemEstC2Field.comp_C2_bounds hf2 hH₁ hH₂ (hC1p j u hu 0 h0T).1 (le_max_right Mp 0) (hGℓ j u hu)
      (hGM j u hu) y).1.trans (le_max_left _ _)
  have hdensA : ∀ j y, |compDens f₀ Ψ j u y| ≤ Mb := fun j y => by
    rw [show compDens f₀ Ψ j u y = f₀ (Ψ j u 0 y) from rfl, abs_of_nonneg (hf₀ _)]
    exact (hKRM N hN2 Ψ hΨ j u hu).2 y
  have hdensR : ∀ j y, compDens f₀ Ψ j u y ≠ 0 → ‖y‖ ≤ Rb := fun j y hy =>
    ((hKRM N hN2 Ψ hΨ j u hu).1 y hy).2
  obtain ⟨hFb, hFL⟩ := compField_bound_lipschitz hd1 hs0 hsd1 f₀ (gridWeight N (side N)) Ψ u hdensA hdensL
    hdensR
  rw [hW] at hFb hFL
  have hsc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ζ y • selfForce s q hq N (side N i) y) :=
    LemEstForce.contDiff_cutoffSelf s q hq hζ N (side N i)
  have hSL : LipschitzWith (Real.toNNReal Cs1) (fun y => ζ y • selfForce s q hq N (side N i) y) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hsc.differentiable (by simp)) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    have := hS1 i y
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (le_max_left _ _)
  refine ⟨hSL.add hFL, fun x => ?_⟩
  have hS0x : ‖ζ x • selfForce s q hq N (side N i) x‖ ≤ Cs0 := by
    have := hS0 i x
    rwa [norm_iteratedFDeriv_zero] at this
  exact (norm_add_le _ _).trans (add_le_add hS0x (by simpa using hFb x))

end KineticRiesz.Impl.LaneT.LemEst
