module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Lane O checked helper: lem:packet S-E1, part A (existence and `C^n` smoothness of the global inverse)
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: C.
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt, item S-E1 (amended sha c81ea916…), source l.7373-7386
("The map is a small Lipschitz perturbation of `w ↦ ξ + τ w`, hence has a global inverse by contraction").
Setting: `Φ(ξ,w) = ξ + τ w + e(ξ,w)` on `Phase d = E × E`, `1/2 ≤ τ`, `e` of class `C^n` (`n ≥ 1`) with `‖D e‖ ≤ ε ≤ 1/4`.
* `exists_unique_root`: for each `ξ, y` there is exactly one `w` with `Φ(ξ,w) = y` (contraction `w ↦ τ⁻¹(y - ξ - e(ξ,w))`);
* `exists_inverse_contDiff`: the inverse `W(ξ,y)` is `C^n` jointly (inverse function theorem for `(ξ,w) ↦ (ξ,Φ(ξ,w))`,
  whose derivative is injective, hence bijective in finite dimension).
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneO.Packet

open Set Filter Topology KineticRiesz

variable {d : ℕ}

/-- The first-derivative bound gives the Lipschitz bound. -/
theorem lip_of_deriv_bound {n : ℕ} (hn : 1 ≤ n) {e : Phase d → Pos d} {ε : ℝ}
    (he : ContDiff ℝ (n : WithTop ℕ∞) e) (hB : ∀ p, ‖iteratedFDeriv ℝ 1 e p‖ ≤ ε) (p q : Phase d) :
    ‖e p - e q‖ ≤ ε * ‖p - q‖ := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hd : Differentiable ℝ e := he.differentiable hn0
  have h := (convex_univ (𝕜 := ℝ) (E := Phase d)).norm_image_sub_le_of_norm_fderiv_le
    (f := e) (fun x _ => hd x) (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hB x)
    (mem_univ q) (mem_univ p)
  exact h

/-- The fibrewise equation has exactly one solution (contraction). -/
theorem exists_unique_root {τ ε : ℝ} (hτ : 1 / 2 ≤ τ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    {e : Phase d → Pos d} (hlip : ∀ p q, ‖e p - e q‖ ≤ ε * ‖p - q‖) (ξ y : Pos d) :
    ∃! w : Pos d, ξ + τ • w + e (ξ, w) = y := by
  have hτ0 : 0 < τ := by linarith
  let T : Pos d → Pos d := fun w => τ⁻¹ • (y - ξ - e (ξ, w))
  have hT : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : T a - T b = τ⁻¹ • (e (ξ, b) - e (ξ, a)) := by
      simp only [T]; rw [← smul_sub]; congr 1; abel
    rw [h1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ0]
    have h2 := hlip (ξ, b) (ξ, a)
    have h3 : ‖((ξ, b) : Phase d) - (ξ, a)‖ = ‖b - a‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
      exact max_eq_right (norm_nonneg _)
    rw [h3, norm_sub_rev b a] at h2
    have h5 : τ⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hτ0 (by norm_num)]; linarith
    have h6 : τ⁻¹ * ε ≤ 1 / 2 := by
      calc τ⁻¹ * ε ≤ 2 * (1 / 4) := mul_le_mul h5 hε hε0 (by norm_num)
        _ = 1 / 2 := by norm_num
    calc τ⁻¹ * ‖e (ξ, b) - e (ξ, a)‖ ≤ τ⁻¹ * (ε * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hτ0.le)
      _ = (τ⁻¹ * ε) * ‖a - b‖ := by ring
      _ ≤ (1 / 2) * ‖a - b‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
      _ = ((1 / 2 : NNReal) : ℝ) * ‖a - b‖ := by simp
  have hequiv : ∀ w, T w = w ↔ ξ + τ • w + e (ξ, w) = y := by
    intro w
    simp only [T]
    rw [inv_smul_eq_iff₀ hτ0.ne']
    constructor
    · intro h
      calc ξ + τ • w + e (ξ, w) = ξ + (y - ξ - e (ξ, w)) + e (ξ, w) := by rw [h]
        _ = y := by abel
    · intro h
      rw [← h]; abel
  refine ⟨ContractingWith.fixedPoint T hT, (hequiv _).1 (ContractingWith.fixedPoint_isFixedPt hT),
    fun w hw => ?_⟩
  exact ContractingWith.fixedPoint_unique' hT ((hequiv w).2 hw) (ContractingWith.fixedPoint_isFixedPt hT)

/-- **Part A.** The global inverse exists, and is `C^n` jointly in `(ξ, y)`. -/
theorem exists_inverse_contDiff {n : ℕ} (hn : 1 ≤ n) {τ ε : ℝ} (hτ : 1 / 2 ≤ τ) (hε : ε ≤ 1 / 4)
    {e : Phase d → Pos d} (he : ContDiff ℝ (n : WithTop ℕ∞) e)
    (hB : ∀ p, ‖iteratedFDeriv ℝ 1 e p‖ ≤ ε) :
    ∃ W : Phase d → Pos d, ContDiff ℝ (n : WithTop ℕ∞) W ∧
      (∀ ξ y : Pos d, ξ + τ • W (ξ, y) + e (ξ, W (ξ, y)) = y) ∧
      (∀ ξ w : Pos d, W (ξ, ξ + τ • w + e (ξ, w)) = w) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hB 0)
  have hlip := lip_of_deriv_bound hn he hB
  have hroot := exists_unique_root hτ hε0 hε hlip
  choose W hW using fun ξ y : Pos d => (hroot ξ y).exists
  have hW1 : ∀ ξ y : Pos d, ξ + τ • W ξ y + e (ξ, W ξ y) = y := hW
  have hW2 : ∀ ξ w : Pos d, W ξ (ξ + τ • w + e (ξ, w)) = w := fun ξ w =>
    ((hroot ξ (ξ + τ • w + e (ξ, w))).unique (hW1 ξ _) rfl)
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hd : Differentiable ℝ e := he.differentiable hn0
  -- the map `Ψ (ξ, w) = (ξ, Φ (ξ, w))` and its candidate inverse `U`
  let Φ' : Phase d → Pos d := fun p => p.1 + τ • p.2 + e p
  let Ψ : Phase d → Phase d := fun p => (p.1, Φ' p)
  let U : Phase d → Phase d := fun q => (q.1, W q.1 q.2)
  have hΨU : ∀ q, Ψ (U q) = q := fun q => by
    simp only [Ψ, U, Φ']
    exact Prod.ext rfl (hW1 q.1 q.2)
  have hUΨ : ∀ p, U (Ψ p) = p := fun p => by
    simp only [Ψ, U, Φ']
    exact Prod.ext rfl (hW2 p.1 p.2)
  have hΨinj : Function.Injective Ψ := Function.LeftInverse.injective hUΨ
  have hΦ'd : ∀ p, HasFDerivAt Φ'
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + τ • ContinuousLinearMap.snd ℝ (Pos d) (Pos d) +
        fderiv ℝ e p) p := fun p =>
    ((hasFDerivAt_fst).add ((hasFDerivAt_snd).const_smul τ)).add (hd p).hasFDerivAt
  have hΨd : ∀ p, HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + τ • ContinuousLinearMap.snd ℝ (Pos d) (Pos d) +
        fderiv ℝ e p)) p := fun p => (hasFDerivAt_fst).prodMk (hΦ'd p)
  -- the derivative is injective, hence a continuous linear equivalence
  have hequiv : ∀ p : Phase d, ∃ f' : Phase d ≃L[ℝ] Phase d, HasFDerivAt Ψ (f' : Phase d →L[ℝ] Phase d) p := by
    intro p
    set L : Phase d →L[ℝ] Phase d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + τ • ContinuousLinearMap.snd ℝ (Pos d) (Pos d) +
        fderiv ℝ e p) with hL
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv1 : v.1 = 0 := congrArg Prod.fst hv
      have hv2 : v.1 + τ • v.2 + fderiv ℝ e p v = 0 := congrArg Prod.snd hv
      rw [hv1, zero_add] at hv2
      have hvn : ‖v‖ = ‖v.2‖ := by
        rw [Prod.norm_def, hv1, norm_zero]; exact max_eq_right (norm_nonneg _)
      have h1 : ‖fderiv ℝ e p v‖ ≤ ε * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (by rw [← norm_iteratedFDeriv_one]; exact hB p) (norm_nonneg _))
      have h2 : ‖τ • v.2‖ = τ * ‖v.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have h3 : τ • v.2 = -fderiv ℝ e p v := eq_neg_of_add_eq_zero_left hv2
      have h4 : τ * ‖v.2‖ ≤ ε * ‖v.2‖ := by
        rw [← h2, h3, norm_neg]; rw [hvn] at h1; exact h1
      have h5 : ‖v.2‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖v.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have := le_of_mul_le_mul_right h4 hpos
        linarith
      have hv2z : v.2 = 0 := norm_eq_zero.1 h5
      exact Prod.ext hv1 hv2z
    have hsurj : Function.Surjective L := by
      have := (LinearMap.injective_iff_surjective (f := (L : Phase d →ₗ[ℝ] Phase d))).1 hinj
      exact this
    refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 hsurj), ?_⟩
    exact hΨd p
  have hΨc : ContDiff ℝ (n : WithTop ℕ∞) Ψ :=
    contDiff_fst.prodMk (((contDiff_fst.add (contDiff_snd.const_smul τ)).add he))
  have hUcd : ∀ q0 : Phase d, ContDiffAt ℝ (n : WithTop ℕ∞) U q0 := by
    intro q0
    obtain ⟨f', hf'⟩ := hequiv (U q0)
    have hcd : ContDiffAt ℝ (n : WithTop ℕ∞) Ψ (U q0) := hΨc.contDiffAt
    have hloc := hcd.to_localInverse hf' hn0
    have hev := (hcd.hasStrictFDerivAt' hf' hn0).eventually_right_inverse
    rw [hΨU q0] at hloc hev
    refine hloc.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    exact hΨinj ((hΨU y).trans hy.symm)
  refine ⟨fun q => W q.1 q.2, ?_, fun ξ y => hW1 ξ y, fun ξ w => hW2 ξ w⟩
  rw [contDiff_iff_contDiffAt]
  intro q
  exact (contDiffAt_snd).comp q (hUcd q)

end KineticRiesz.Impl.LaneO.Packet
