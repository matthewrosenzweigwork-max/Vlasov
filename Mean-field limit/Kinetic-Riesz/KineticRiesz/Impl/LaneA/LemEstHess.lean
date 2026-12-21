module

public import KineticRiesz.Impl.LaneA.LemEstFlowC1
public import KineticRiesz.Impl.LaneF.EstBasic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# lem:est LE-9a, clause (H) (author A): `C²` of `h_{i,t} = h ∘ Ψ_{i,t,0}` on `{h_{i,t} > 0}` with bounds

TC-2 (H) in the amended scope (PRD-65; F's REVIEW_TC2H_scope.md, condition S-1): for every comparison flow
`Ψ` in `IsCompFlow`, `h_{i,t}` is `C²` on the open set `{h_{i,t} > 0}`, and its derivatives of order `≤ 2` are
bounded there by one constant, for all `i` and `t ∈ [0, T_*]` (source l.4042-4044, "uniformly bounded
derivatives through order two on the supports").

Route.
- `C²` on `{h_{i,t} > 0}`: there `μ_{i,t} = c e^{-1/h_{i,t}}` (definition of `compDens` and `BumpWith`), so
  `h_{i,t} = -1 / log (μ_{i,t} / c)`, and `μ_{i,t}` is `C²` by `IsCompFlow.regular`.
- Bounds without a lower bound on `h`: with `G = Ψ_{i,t,0}` (`C¹`, `‖DG‖ ≤ L`, `DG` `M`-Lipschitz by
  `LemEstFlowC1.compFlow_C1`), `D h_{i,t} = Dh(G) ∘ DG` is Lipschitz on the open set `{h_{i,t} > 0}` with
  constant `H₂ L² + H₁ M` (`H_j` bounds of `D^j h` on a ball containing `closure {h > 0}`), so the second
  derivative there is bounded by that constant (`hess_bound`). No second derivative of the flow is used.
-/

set_option autoImplicit false

public section

open Set Filter Topology Metric
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstHess

open KineticRiesz KineticRiesz.LaneF

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! Shortcut instances for the iterated operator spaces (as in `LemEstFieldC2`). -/
noncomputable local instance instNACGX₁ : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNSX₁ : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNACGX₂ : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNSX₂ : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

/-- Second-derivative bound for `h ∘ G` on an open set `U` mapped by `G` into a convex set where `Dh` and
`D²h` are bounded, for a `C¹` map `G` with bounded, Lipschitz derivative. -/
theorem hess_bound {h : X → ℝ} (hh : ContDiff ℝ 2 h) {G : X → X} (hG : ContDiff ℝ 1 G) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hGL : ∀ z, ‖fderiv ℝ G z‖ ≤ L)
    (hGM : ∀ z z', ‖fderiv ℝ G z - fderiv ℝ G z'‖ ≤ M * ‖z - z'‖)
    {Kc : Set X} (hKc : Convex ℝ Kc) {H₁ H₂ : ℝ} (hH₁ : ∀ x ∈ Kc, ‖fderiv ℝ h x‖ ≤ H₁)
    (hH₂ : ∀ x ∈ Kc, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H₂) {U : Set X} (hU : IsOpen U)
    (hUK : ∀ z ∈ U, G z ∈ Kc) {z : X} (hz : z ∈ U) :
    ‖fderiv ℝ (fderiv ℝ (fun z => h (G z))) z‖ ≤ H₂ * L * L + H₁ * M := by
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hhd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hDh : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hDf : ∀ y, fderiv ℝ (fun z => h (G z)) y = (fderiv ℝ h (G y)).comp (fderiv ℝ G y) := fun y =>
    fderiv_comp (g := h) (f := G) y (hhd _) (hGd _)
  have hGlip : ∀ a b, ‖G a - G b‖ ≤ L * ‖a - b‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => (hGd x)) (fun x _ => hGL x)
      (mem_univ b) (mem_univ a)
  have hH₁0 : 0 ≤ H₁ := (norm_nonneg _).trans (hH₁ _ (hUK z hz))
  have hH₂0 : 0 ≤ H₂ := (norm_nonneg _).trans (hH₂ _ (hUK z hz))
  have hlip : ∀ a ∈ U, ∀ b ∈ U, ‖fderiv ℝ (fun z => h (G z)) a - fderiv ℝ (fun z => h (G z)) b‖ ≤
      (H₂ * L * L + H₁ * M) * ‖a - b‖ := by
    intro a ha b hb
    rw [hDf a, hDf b]
    have e : (fderiv ℝ h (G a)).comp (fderiv ℝ G a) - (fderiv ℝ h (G b)).comp (fderiv ℝ G b) =
        (fderiv ℝ h (G a) - fderiv ℝ h (G b)).comp (fderiv ℝ G a) +
          (fderiv ℝ h (G b)).comp (fderiv ℝ G a - fderiv ℝ G b) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    have h1 : ‖fderiv ℝ h (G a) - fderiv ℝ h (G b)‖ ≤ H₂ * ‖G a - G b‖ :=
      hKc.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hDh x) hH₂ (hUK b hb) (hUK a ha)
    have h2 := hGlip a b
    have h3 := hGM a b
    have h4 := hGL a
    have h5 := hH₁ _ (hUK b hb)
    have hn : 0 ≤ ‖a - b‖ := norm_nonneg _
    rw [e]
    calc ‖(fderiv ℝ h (G a) - fderiv ℝ h (G b)).comp (fderiv ℝ G a) +
          (fderiv ℝ h (G b)).comp (fderiv ℝ G a - fderiv ℝ G b)‖
        ≤ ‖fderiv ℝ h (G a) - fderiv ℝ h (G b)‖ * ‖fderiv ℝ G a‖ +
          ‖fderiv ℝ h (G b)‖ * ‖fderiv ℝ G a - fderiv ℝ G b‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ (H₂ * (L * ‖a - b‖)) * L + H₁ * (M * ‖a - b‖) := by
          apply add_le_add
          · exact mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hH₂0)) h4 (norm_nonneg _)
              (mul_nonneg hH₂0 (mul_nonneg hL hn))
          · exact mul_le_mul h5 h3 (norm_nonneg _) hH₁0
      _ = (H₂ * L * L + H₁ * M) * ‖a - b‖ := by ring
  have hC0 : 0 ≤ H₂ * L * L + H₁ * M := by positivity
  have hLip : LipschitzOnWith (H₂ * L * L + H₁ * M).toNNReal (fderiv ℝ (fun z => h (G z))) U := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0]
    exact hlip a ha b hb
  have := norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) (hU.mem_nhds hz) hLip
  rwa [Real.coe_toNNReal _ hC0] at this

end Generic

variable {d : ℕ}

noncomputable local instance instNACG₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instNS₁ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNACG₂ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNS₂ : NormedSpace ℝ (Phase d →L[ℝ] ℝ) := inferInstance

/-- **LE-9a (H), TC-2 (H) (amended scope, PRD-65).** For a comparison flow `Ψ` in `IsCompFlow`, every
`h_{i,t} = h ∘ Ψ_{i,t,0}`, `t ∈ [0, T_*]`, is `C²` on the open set `{h_{i,t} > 0}`, and its derivatives of
order `≤ 2` are bounded there by one constant `B`, uniformly in `i` and `t`. -/
theorem compFlow_hess (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hb : BumpWith q hq c h f₀)
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∃ B : ℝ, ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
      ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)} ∧
      ∀ z : Phase d, 0 < h (Ψ i t 0 z) → ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun z' => h (Ψ i t 0 z')) z‖ ≤ B := by
  have hf₀ : ∀ y, 0 ≤ f₀ y := Impl.LaneF.bump_nonneg hb
  have hc : 0 < c := Impl.LaneF.bump_c_pos hb
  obtain ⟨L, M, hC1⟩ := LemEstFlowC1.compFlow_C1 hd hs0 hsd hf₀ hζ hΨ
  obtain ⟨Bμ, Rμ, hreg⟩ := hΨ.regular
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := hb.1
  have hh2 : ContDiff ℝ 2 h := hh.of_le (WithTop.coe_le_coe.2 le_top)
  -- a closed ball containing `closure {h > 0}` and the bounds of `h, Dh, D²h` on it
  obtain ⟨R₀, hR₀⟩ := hb.2.2.2.2.1.isBounded.subset_closedBall (0 : Phase d)
  have hKc : IsCompact (closedBall (0 : Phase d) R₀) := isCompact_closedBall _ _
  have hcont0 : Continuous h := hh2.continuous
  have hcont1 : Continuous (fderiv ℝ h) := hh2.continuous_fderiv (by norm_num)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ h)) :=
    (hh2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨H₀, hH₀⟩ := hKc.exists_bound_of_continuousOn hcont0.continuousOn
  obtain ⟨H₁, hH₁⟩ := hKc.exists_bound_of_continuousOn hcont1.continuousOn
  obtain ⟨H₂, hH₂⟩ := hKc.exists_bound_of_continuousOn hcont2.continuousOn
  have hT0 : ∀ t ∈ Icc (0 : ℝ) Tst, (0 : ℝ) ∈ Icc (0 : ℝ) Tst := fun t ht => ⟨le_rfl, ht.1.trans ht.2⟩
  refine ⟨max H₀ (max (H₁ * L) (H₂ * L * L + H₁ * max M 0)), fun i t ht => ?_⟩
  have h0 := hT0 t ht
  obtain ⟨hGc, hGL, hGM⟩ := hC1 i t ht 0 h0
  set G : Phase d → Phase d := Ψ i t 0 with hGdef
  have hL : 0 ≤ L := (norm_nonneg _).trans (hGL 0)
  have hGM' : ∀ z z', ‖fderiv ℝ G z - fderiv ℝ G z'‖ ≤ max M 0 * ‖z - z'‖ := fun z z' =>
    (hGM z z').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hGd : Differentiable ℝ G := hGc.differentiable one_ne_zero
  have hU : IsOpen {z | 0 < h (G z)} := isOpen_lt continuous_const (hcont0.comp hGc.continuous)
  have hUK : ∀ z ∈ {z | 0 < h (G z)}, G z ∈ closedBall (0 : Phase d) R₀ := fun z hz =>
    hR₀ (subset_closure hz)
  refine ⟨?_, fun z hz k hk => ?_⟩
  · -- `C²` on `{h_{i,t} > 0}` through `h_{i,t} = -1 / log (μ_{i,t} / c)`
    have hμ : ContDiff ℝ 2 (compDens f₀ Ψ i t) := (hreg i t ht).1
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
      exact mul_le_mul (hH₁ _ hz') (hGL z) (norm_nonneg _)
        ((norm_nonneg _).trans (hH₁ _ hz'))
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      refine ((hess_bound hh2 hGc hL (le_max_right M 0) hGL hGM' (convex_closedBall 0 R₀) hH₁ hH₂ hU hUK hz).trans ?_)
      exact (le_max_right _ _).trans (le_max_right _ _)

end KineticRiesz.Impl.LaneA.LemEstHess
