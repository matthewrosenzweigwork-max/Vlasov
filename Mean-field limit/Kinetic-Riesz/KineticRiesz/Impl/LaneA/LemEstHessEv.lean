module

public import KineticRiesz.Impl.LaneA.LemEstC2Ev

/-!
# lem:est LE-9b, part 4 (author A): TC-2 (H) with a UNIFORM constant `B` for `N ≥ N₀`

`compFlow_hess_ev`: for bump data there are `B` and `N₀` (chosen before `N` and `Ψ`) such that for `N ≥ N₀`, every
comparison flow `Ψ`, every species `i` and `t ∈ [0, T_*]`: `h_{i,t} = h ∘ Ψ_{i,t,0}` is `C²` on `{h_{i,t} > 0}` and
`‖D^k h_{i,t}‖ ≤ B` there for `k ≤ 2`. This is the (H) conjunct of TC-2 v2 (d24f7158; PRD-65 scope) in the exact
shape of `LemEstHess.compFlow_hess`, whose constant depended on `Ψ`.

Route (notes/LE9B_ROUTE.txt, UPDATE (R13), 9b-4): `B = max H₀ (max (H₁ ℓ) (H₂ ℓ² + H₁ M))`, with `ℓ, M` the uniform
constants of `LemEstC2Ev.compFlow_C11_ev` and `H_k` the bounds of `D^k h` on a closed ball containing
`closure {h > 0}`; second derivative by `LemEstHess.hess_bound`. `C²` on `{h_{i,t} > 0}` as in `compFlow_hess`
(`h_{i,t} = -1 / log (μ_{i,t} / c)`, with `μ_{i,t}` `C²` from `IsCompFlow.regular`, used only qualitatively).
Constants (PRD-67 P-2): `B` uses only `ℓ, M` (uniform) and `h`.
-/

set_option autoImplicit false

public section

open Set Filter Topology Metric
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstHessEv

open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

noncomputable local instance instNACG₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instNS₁ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNACG₂ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNS₂ : NormedSpace ℝ (Phase d →L[ℝ] ℝ) := inferInstance

/-- **LE-9b (4) = TC-2 (H) with a uniform constant.** -/
theorem compFlow_hess_ev (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hb : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ (B : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
        ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)} ∧
        ∀ z : Phase d, 0 < h (Ψ i t 0 z) → ∀ k : ℕ, k ≤ 2 →
          ‖iteratedFDeriv ℝ k (fun z' => h (Ψ i t 0 z')) z‖ ≤ B := by
  have hcpos : 0 < c := Impl.LaneF.bump_c_pos hb
  obtain ⟨ℓ, M, hℓ, hM, N₀, hC11⟩ := LemEstC2Ev.compFlow_C11_ev hd hs0 hsd hb hTst hT hζ p eo β η lam A A'
    A'' R θ nG side hgrid hgrid0
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := hb.1
  have hh2 : ContDiff ℝ 2 h := hh.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨R₀, hR₀⟩ := hb.2.2.2.2.1.isBounded.subset_closedBall (0 : Phase d)
  have hKc : IsCompact (closedBall (0 : Phase d) R₀) := isCompact_closedBall _ _
  have hcont0 : Continuous h := hh2.continuous
  have hcont1 : Continuous (fderiv ℝ h) := hh2.continuous_fderiv (by norm_num)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ h)) :=
    (hh2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨H₀, hH₀⟩ := hKc.exists_bound_of_continuousOn hcont0.continuousOn
  obtain ⟨H₁, hH₁⟩ := hKc.exists_bound_of_continuousOn hcont1.continuousOn
  obtain ⟨H₂, hH₂⟩ := hKc.exists_bound_of_continuousOn hcont2.continuousOn
  refine ⟨max H₀ (max (H₁ * ℓ) (H₂ * ℓ * ℓ + H₁ * M)), N₀, fun N hN Ψ hΨ i t ht => ?_⟩
  obtain ⟨hGc, hGL, hGM⟩ := hC11 N hN Ψ hΨ i t ht
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  set G : Phase d → Phase d := Ψ i t 0 with hGdef
  have hGd : Differentiable ℝ G := hGc.differentiable one_ne_zero
  have hU : IsOpen {z | 0 < h (G z)} := isOpen_lt continuous_const (hcont0.comp hGc.continuous)
  have hUK : ∀ z ∈ {z | 0 < h (G z)}, G z ∈ closedBall (0 : Phase d) R₀ := fun z hz =>
    hR₀ (subset_closure hz)
  refine ⟨?_, fun z hz k hk => ?_⟩
  · have hμ : ContDiff ℝ 2 (compDens f₀ Ψ i t) := (hreg i t ht).1
    have hμeq : ∀ z ∈ {z | 0 < h (G z)}, compDens f₀ Ψ i t z / c = Real.exp (-1 / h (G z)) := by
      intro z hz
      have hz' : 0 < h (Ψ i t 0 z) := hz
      show f₀ (Ψ i t 0 z) / c = _
      rw [hb.2.2.1]
      simp only [hz', ↓reduceIte]
      field_simp
      rfl
    have hlog : ContDiffOn ℝ 2 (fun z => Real.log (compDens f₀ Ψ i t z / c)) {z | 0 < h (G z)} :=
      ((hμ.div_const c).contDiffOn).log fun z hz => by
        rw [hμeq z hz]; exact (Real.exp_pos _).ne'
    have hdiv : ContDiffOn ℝ 2 (fun z => -1 / Real.log (compDens f₀ Ψ i t z / c))
        {z | 0 < h (G z)} :=
      contDiffOn_const.div hlog fun z hz => by
        rw [hμeq z hz, Real.log_exp]
        have hz' : 0 < h (G z) := hz
        exact div_ne_zero (by norm_num) hz'.ne'
    refine hdiv.congr fun z hz => ?_
    have hz' : 0 < h (G z) := hz
    show h (G z) = -1 / Real.log (compDens f₀ Ψ i t z / c)
    rw [hμeq z hz, Real.log_exp]
    field_simp
  · have hz' : G z ∈ closedBall (0 : Phase d) R₀ := hUK z hz
    interval_cases k
    · rw [norm_iteratedFDeriv_zero]
      exact (hH₀ _ hz').trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      have e : fderiv ℝ (fun z' => h (G z')) z = (fderiv ℝ h (G z)).comp (fderiv ℝ G z) :=
        fderiv_comp (g := h) (f := G) z ((hh2.differentiable (by norm_num)) _) (hGd z)
      rw [e]
      refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      exact mul_le_mul (hH₁ _ hz') (hGL z) (norm_nonneg _) ((norm_nonneg _).trans (hH₁ _ hz'))
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      refine ((LemEstHess.hess_bound hh2 hGc hℓ hM hGL hGM (convex_closedBall 0 R₀) hH₁ hH₂ hU hUK
        hz).trans ?_)
      exact (le_max_right _ _).trans (le_max_right _ _)

end KineticRiesz.Impl.LaneA.LemEstHessEv
