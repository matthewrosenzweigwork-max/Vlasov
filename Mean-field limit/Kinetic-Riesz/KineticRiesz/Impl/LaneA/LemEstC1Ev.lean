module

public import KineticRiesz.Impl.LaneA.LemEstC1Ref
public import KineticRiesz.Impl.LaneA.LemEstCloseEv

/-!
# lem:est LE-9b, part 2e along the grid family (author A): uniform `C¹` closeness for `N ≥ N₀`

- `cutoffSelf_lip_small`: the cutoff self-force `ζ S_i` is `a₁(N)`-Lipschitz with `a₁(N) → 0` (LE-6 = `lemEst_self` at
  `k = 0, 1` on `tsupport ζ`, where all plane radii are `≥ δ`; outside `tsupport ζ` the product vanishes locally).
- `compFlow_C1_ev`: for bump data there is `c ≥ 0` (reference constant, before `N` and `Ψ`) such that for every
  `η > 0` with `c η ≤ 1/2` there is `N₀` with: for `N ≥ N₀` and every comparison flow `Ψ`, the forward `C¹` gap
  `(Ψ_{i,0,t} - Φ_t)` has Lipschitz quotient `≤ η`, and `Lip(Ψ_{i,t,0}) ≤ 2c` (the uniform `L` for TC-2 (H)).
  Inputs: `LemEstC1Ref.compFlow_C1_ref`, `LemEstCloseEv.compFlow_close_ev` (`g₀ = |e_Φ(N)| → 0`),
  `gridWeight_sum_ev`. PRD-67 P-2/P-3: `N₀` is chosen before `Ψ`.
Route: notes/LE9B_ROUTE.txt, UPDATE (15:25).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstC1Ev

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- The cutoff self-force is uniformly Lipschitz with a constant tending to zero along the grid family. -/
theorem cutoffSelf_lip_small {s : ℝ} (hs0 : 0 ≤ s) {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {Tst : ℝ} {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ (∀ N, 0 ≤ a N) ∧ ∀ᶠ N in atTop, ∀ i : Fin (nG N), ∀ x x',
      ‖ζ x • selfForce s q hq N (side N i) x - ζ x' • selfForce s q hq N (side N i) x'‖ ≤
        a N * ‖x - x'‖ := by
  have hζ' := hζ
  obtain ⟨hcd, -, hcs, ⟨δ, hδ, hζ0⟩, -⟩ := hζ'
  have hK : IsCompact (tsupport ζ) := hcs
  have hrad : ∀ x ∈ tsupport ζ, ∀ l, δ ≤ planeRadius q hq l x := by
    intro x hx l
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : Pos d | planeRadius q hq l y < δ} :=
      isOpen_lt (continuous_planeRadius q hq l) continuous_const
    have hev : ζ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact hζ0 y ⟨l, hy⟩
    exact (notMem_tsupport_iff_eventuallyEq.2 hev) hx
  obtain ⟨e0, he0, hev0⟩ := LemEstSelf.lemEst_self q s hs0 hq p eo β η lam A A' A'' R θ nG side hgrid
    (tsupport ζ) hK δ hδ 0
  obtain ⟨e1, he1, hev1⟩ := LemEstSelf.lemEst_self q s hs0 hq p eo β η lam A A' A'' R θ nG side hgrid
    (tsupport ζ) hK δ hδ 1
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcd.continuous
  obtain ⟨M', hM'⟩ := (hcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hcd.continuous_fderiv (by simp))
  refine ⟨fun N => |M| * |e1 N| + |M'| * |e0 N|, ?_, fun N => by positivity, ?_⟩
  · have := ((he1.abs.const_mul |M|).add (he0.abs.const_mul |M'|))
    simpa using this
  filter_upwards [hev0, hev1] with N hN0 hN1
  intro i x x'
  set S := selfForce s q hq N (side N i) with hS
  have hc := LemEstForce.contDiff_cutoffSelf s q hq hζ N (side N i)
  have hdiff := hc.differentiable (by simp)
  have hbd : ∀ y, ‖fderiv ℝ (fun x => ζ x • S x) y‖ ≤ |M| * |e1 N| + |M'| * |e0 N| := by
    intro y
    by_cases hy : y ∈ tsupport ζ
    · have hr := hrad y hy
      have hSd : DifferentiableAt ℝ S y :=
        (LemEstForce.contDiffAt_selfForce s q hq N (side N i)
          (fun l => lt_of_lt_of_le hδ (hr l)) (n := 1)).differentiableAt (by simp)
      have hζd : DifferentiableAt ℝ ζ y := (hcd.differentiable (by simp)) y
      rw [show (fun x => ζ x • S x) = ζ • S from rfl, (hζd.hasFDerivAt.smul hSd.hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        have h1 := hN1 i y hy hr
        rw [norm_iteratedFDeriv_one] at h1
        have hMy : |ζ y| ≤ |M| := by
          have := hM y
          rw [Real.norm_eq_abs] at this
          exact this.trans (le_abs_self M)
        exact mul_le_mul hMy (h1.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        have h0 := hN0 i y hy hr
        rw [norm_iteratedFDeriv_zero] at h0
        exact mul_le_mul ((hM' y).trans (le_abs_self _)) (h0.trans (le_abs_self _)) (norm_nonneg _)
          (abs_nonneg _)
    · have hev : (fun x => ζ x • S x) =ᶠ[𝓝 y] fun _ => (0 : Pos d) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        rw [hz, Pi.zero_apply, zero_smul]
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : Pos d) y).fderiv, norm_zero]
      positivity
  exact LemEstC1Gap.lip_of_deriv_bound (fun y => (hdiff y).hasFDerivAt) hbd x x'

/-- **LE-9b (2e) along the grid family.** Uniform `C¹` closeness and the uniform bound `Lip(Ψ_{i,t,0}) ≤ 2c`
for `N ≥ N₀`, with `c` a reference constant and `N₀` chosen before `Ψ`. -/
theorem compFlow_C1_ev (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → c * ε ≤ 1 / 2 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w',
        ‖(Ψ i 0 t w - Φ t w) - (Ψ i 0 t w' - Φ t w')‖ ≤ ε * ‖w - w'‖ ∧
        ‖Ψ i t 0 w - Ψ i t 0 w'‖ ≤ 2 * c * ‖w - w'‖ := by
  obtain ⟨AE1, AE2, Af1, Af2, Rf, c, -, -, -, -, hc0, hC1⟩ :=
    LemEstC1Ref.compFlow_C1_ref hd hs0 hsd hbump hTst hT hΦ
  refine ⟨c, hc0, fun ε hε hcε => ?_⟩
  obtain ⟨eΦ, N₁, heΦ, hclose⟩ := LemEstCloseEv.compFlow_close_ev hd hs0 hsd hbump hTst hT hΦ hζ p eo
    β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨a, ha, ha0, hlip⟩ := cutoffSelf_lip_small hs0 hζ p eo β η lam A A' A'' R θ nG side hgrid
  set fc1 : ℝ := fieldConst d s (Rf + 1) with hfc1
  set fc2 : ℝ := fieldConst d s (Rf + 1 + 1) with hfc2
  set Kc : ℝ := 1 + 1 * fc2 * (2 * c) * (Af1 + Af2) * ε + (1 + AE1) + AE2 +
    1 * fc2 * (2 * c) * (Af1 + Af2) * c with hKc
  have hg : Tendsto (fun N => |eΦ N|) atTop (𝓝 0) := by simpa using heΦ.abs
  have hb : Tendsto (fun N => a N + 1 * (Af2 * |eΦ N| * fc2 + 2 * (Af1 * |eΦ N|) * fc1)) atTop (𝓝 0) := by
    have := ha.add ((((hg.const_mul Af2).mul_const fc2).add
      (((hg.const_mul Af1).const_mul 2).mul_const fc1)).const_mul 1)
    simpa using this
  have hsm : Tendsto (fun N => (a N + 1 * (Af2 * |eΦ N| * fc2 + 2 * (Af1 * |eΦ N|) * fc1) +
      AE2 * |eΦ N|) * c * Tst * Real.exp (Kc * Tst)) atTop (𝓝 0) := by
    have := (((hb.add (hg.const_mul AE2)).mul_const c).mul_const Tst).mul_const (Real.exp (Kc * Tst))
    simpa using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((((hlip.and
    (LemEstCloseEv.gridWeight_sum_ev (fun hq => (hgrid hq).2) hgrid0)).and
    (hg.eventually (gt_mem_nhds one_pos))).and (hb.eventually (gt_mem_nhds one_pos))).and
    (hsm.eventually (gt_mem_nhds hε))).and (eventually_ge_atTop N₁))
  refine ⟨N₀, fun N hN Ψ hΨ => ?_⟩
  obtain ⟨⟨⟨⟨⟨hlN, hsum⟩, hg1⟩, hb1⟩, hsmN⟩, hN1⟩ := hN₀ N hN
  exact hC1 (nG N) ζ N (side N) Ψ hζ hΨ hsum (a N) |eΦ N| ε (ha0 N) (abs_nonneg _) hε hlN
    (fun i t ht z => (hclose N hN1 Ψ hΨ i t ht z).trans (le_abs_self _)) hg1.le hb1.le hcε hsmN

end KineticRiesz.Impl.LaneA.LemEstC1Ev
