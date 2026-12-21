module

public import KineticRiesz.Impl.LaneA.LemEstC2Gen
public import KineticRiesz.Impl.LaneA.LemEstHess
public import KineticRiesz.Impl.LaneA.LemEstC1Ev

/-!
# lem:est LE-9b, part 3 field piece (author A): `C^{1,1}` of the force with explicit constants

For 9b-3 (notes/LE9B_ROUTE.txt, UPDATE (R13), step (a)):
- `kTilConv_C11_split`: eq:gridconv in `C^{1,1}` form with the derivative orders separated: `‖D(K̃ ⋆ g)‖ ≤ B₁ c_R`
  and `Lip D(K̃ ⋆ g) ≤ B₂ c_R`, where `B₁, B₂` bound `‖Dg‖, ‖D²g‖` and `c_R = fieldConst d s R`.
- `compField_C11_const`: the mean field `F_u = ∑_j ω_j K_s * ρ_{μ_{j,u}}` with `‖DF_u‖ ≤ W B₁ c_R` and
  `Lip DF_u ≤ W B₂ c_R`, `W = ∑ |ω_j|` (explicit form of `LemEstFlowC1.compField_C11`).
- `comp_C2_bounds`: for `μ = f₀ ∘ G` with `‖Df₀‖ ≤ H₁`, `‖D²f₀‖ ≤ H₂`, `‖DG‖ ≤ ℓ`, `Lip DG ≤ X`:
  `‖Dμ‖ ≤ H₁ ℓ` and `‖D²μ‖ ≤ H₂ ℓ² + H₁ X` (`LemEstHess.hess_bound` with `Kc = U = univ`).
- `cutoffSelf_iter_bound`: for each `k`, the cutoff self-force `ζ S_i` has `‖D^k(ζ S_i)‖ ≤ C` for all large `N`,
  uniformly in `i` and `x` (PRD-67 P-3: LE-6 `lemEst_self` at orders `≤ k` on `tsupport ζ`, Leibniz rule).
- `bump_C2_bounds`: global bounds of `Df₀`, `D²f₀` for bump data.
Constants (PRD-67 P-2): only the displayed ones; no per-`Ψ` constant enters a bound.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Convolution

namespace KineticRiesz.Impl.LaneA.LemEstC2Field

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstFieldC2

variable {d : ℕ}

attribute [local instance] phase_isNegInvariant phase_isAddLeftInvariant

noncomputable local instance instNACG₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  inferInstance
noncomputable local instance instNS₁ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNACG₂ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instNS₂ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNACG₃ : NormedAddCommGroup (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNS₃ : NormedSpace ℝ (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNACG₄ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNS₄ : NormedSpace ℝ (Phase d →L[ℝ] ℝ) := inferInstance

/-- **eq:gridconv, `C^{1,1}` form with separated orders.** -/
theorem kTilConv_C11_split (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {g : Phase d → ℝ}
    (hg : ContDiff ℝ 2 g) {R B₁ B₂ : ℝ} (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R)
    (hB₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ B₁) (hB₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B₂) :
    ∃ DG : Phase d → (Phase d →L[ℝ] Pos d),
      (∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] g) (DG p) p) ∧
      (∀ p, ‖DG p‖ ≤ B₁ * fieldConst d s R) ∧
      ∀ p q, ‖DG p - DG q‖ ≤ (B₂ * fieldConst d s R) * ‖p - q‖ := by
  have hK := locallyIntegrable_kTil hd s hsd
  have hts : tsupport g ⊆ closedBall 0 R :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (hR y hy)) isClosed_closedBall
  have hcg : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hts
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hcg1 : HasCompactSupport (fderiv ℝ g) := hcg.fderiv (𝕜 := ℝ)
  let L1 : Pos d →L[ℝ] (Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Pos d) :=
    ContinuousLinearMap.precompR (Phase d) (smulBil d)
  let L2 : Pos d →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
    ContinuousLinearMap.precompR (Phase d) L1
  have hL1 : ‖L1‖ ≤ 1 :=
    (ContinuousLinearMap.norm_precompR_le (Phase d) (smulBil d)).trans norm_smulBil_le
  have hL2 : ‖L2‖ ≤ 1 := (ContinuousLinearMap.norm_precompR_le (Phase d) L1).trans hL1
  have hR1 : ∀ y, fderiv ℝ g y ≠ 0 → ‖y‖ ≤ R := fun y hy =>
    mem_closedBall_zero_iff.1 (hts (support_fderiv_subset ℝ hy))
  have hR2 : ∀ y, fderiv ℝ (fderiv ℝ g) y ≠ 0 → ‖y‖ ≤ R := fun y hy =>
    mem_closedBall_zero_iff.1 (hts (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ hy)))
  have hF1 : ∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] g)
      ((kTil s ⋆[L1, volume] fderiv ℝ g) p) p := fun p =>
    hcg.hasFDerivAt_convolution_right (smulBil d) hK hg1 p
  have hF2 : ∀ p, HasFDerivAt (kTil s ⋆[L1, volume] fderiv ℝ g)
      ((kTil s ⋆[L2, volume] fderiv ℝ (fderiv ℝ g)) p) p := fun p =>
    hcg1.hasFDerivAt_convolution_right L1 hK hdg p
  have bnd : ∀ {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (L' : Pos d →L[ℝ] E' →L[ℝ] F'), ‖L'‖ ≤ 1 → ∀ (h : Phase d → E') (A : ℝ),
      (∀ y, ‖h y‖ ≤ A) → (∀ y, h y ≠ 0 → ‖y‖ ≤ R) → ∀ p,
      ‖(kTil s ⋆[L', volume] h) p‖ ≤ A * fieldConst d s R := by
    intro E' F' _ _ _ _ L' hL' h A hA hR' p
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    have hc0 := fieldConst_nonneg hsd R
    refine (norm_kTilConv_le hd hs hsd L' hA hR' p).trans ?_
    calc ‖L'‖ * (A * fieldConst d s R) ≤ 1 * (A * fieldConst d s R) := by gcongr
      _ = _ := one_mul _
  refine ⟨kTil s ⋆[L1, volume] fderiv ℝ g, hF1, bnd L1 hL1 _ B₁ hB₁ hR1, fun p q => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hF2 x).hasFDerivWithinAt) (fun x _ => bnd L2 hL2 _ B₂ hB₂ hR2 x)
    (mem_univ q) (mem_univ p)

/-- **`F_u` is `C^{1,1}` with explicit constants** `‖DF_u‖ ≤ W B₁ c_R`, `Lip DF_u ≤ W B₂ c_R`. -/
theorem compField_C11_const (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {u : ℝ}
    (ω : Fin n → ℝ) {R B₁ B₂ : ℝ} (hc : ∀ j, ContDiff ℝ 2 (compDens f₀ Ψ j u))
    (hR : ∀ j y, compDens f₀ Ψ j u y ≠ 0 → ‖y‖ ≤ R)
    (hB₁ : ∀ j y, ‖fderiv ℝ (compDens f₀ Ψ j u) y‖ ≤ B₁)
    (hB₂ : ∀ j y, ‖fderiv ℝ (fderiv ℝ (compDens f₀ Ψ j u)) y‖ ≤ B₂) (x : Pos d) :
    HasFDerivAt (compField s f₀ ω Ψ u) (fderiv ℝ (compField s f₀ ω Ψ u) x) x ∧
      ‖fderiv ℝ (compField s f₀ ω Ψ u) x‖ ≤ (∑ j, |ω j|) * (B₁ * fieldConst d s R) ∧
      ∀ x' : Pos d, ‖fderiv ℝ (compField s f₀ ω Ψ u) x - fderiv ℝ (compField s f₀ ω Ψ u) x'‖ ≤
        (∑ j, |ω j|) * (B₂ * fieldConst d s R) * ‖x - x'‖ := by
  have hc' : ∀ j, ∃ DG : Phase d → (Phase d →L[ℝ] Pos d),
      (∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] compDens f₀ Ψ j u) (DG p) p) ∧
      (∀ p, ‖DG p‖ ≤ B₁ * fieldConst d s R) ∧
      ∀ p p', ‖DG p - DG p'‖ ≤ (B₂ * fieldConst d s R) * ‖p - p'‖ := fun j =>
    kTilConv_C11_split hd hs0 hsd (hc j) (hR j) (hB₁ j) (hB₂ j)
  choose DG hD hDb hDl using hc'
  have hfun : compField s f₀ ω Ψ u = fun y => ∑ j, ω j •
      (kTil s ⋆[smulBil d, volume] compDens f₀ Ψ j u) (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) y) := by
    funext y
    unfold compField
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [densField_eq_conv s ((hc j).continuous.measurable) (fun z => hf₀ _)]
    rfl
  set D : Pos d → (Pos d →L[ℝ] Pos d) := fun y => ∑ j, ω j •
    (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) y)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
    with hDdef
  have hder : ∀ y, HasFDerivAt (compField s f₀ ω Ψ u) (D y) y := fun y => by
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact ((hD j _).comp y (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).hasFDerivAt).const_smul (ω j)
  have hfd : ∀ y, fderiv ℝ (compField s f₀ ω Ψ u) y = D y := fun y => (hder y).fderiv
  refine ⟨by rw [hfd]; exact hder x, ?_, fun x' => ?_⟩
  · rw [hfd, hDdef, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((LemEstFlowC1.norm_comp_inl_le _).trans (hDb j _)) (abs_nonneg _)
  · rw [hfd, hfd, hDdef, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have e : ω j • (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x)).comp
          (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) -
        ω j • (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x')).comp
          (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) =
        ω j • (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x) -
          DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x')).comp
          (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) := by
      ext v
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, smul_sub]
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((LemEstFlowC1.norm_comp_inl_le _).trans ?_) (abs_nonneg _)
    refine (hDl j _ _).trans (le_of_eq ?_)
    rw [← map_sub, LemEstFlowC1.norm_inl_apply]

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable local instance instNACGX₁ : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNSX₁ : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNACGX₂ : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNSX₂ : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

/-- **`C²` bounds of `f₀ ∘ G`** from those of `f₀` and the `C^{1,1}` bounds of `G`. -/
theorem comp_C2_bounds {f : X → ℝ} (hf : ContDiff ℝ 2 f) {H₁ H₂ : ℝ}
    (hH₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ H₁) (hH₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H₂)
    {G : X → X} (hG : ContDiff ℝ 1 G) {ℓ M : ℝ} (hM : 0 ≤ M) (hGℓ : ∀ z, ‖fderiv ℝ G z‖ ≤ ℓ)
    (hGM : ∀ z z', ‖fderiv ℝ G z - fderiv ℝ G z'‖ ≤ M * ‖z - z'‖) (z : X) :
    ‖fderiv ℝ (fun z => f (G z)) z‖ ≤ H₁ * ℓ ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => f (G z))) z‖ ≤ H₂ * ℓ * ℓ + H₁ * M := by
  have hℓ : 0 ≤ ℓ := (norm_nonneg _).trans (hGℓ z)
  have hH₁0 : 0 ≤ H₁ := (norm_nonneg _).trans (hH₁ z)
  refine ⟨?_, LemEstHess.hess_bound hf hG hℓ hM hGℓ hGM convex_univ (fun x _ => hH₁ x)
    (fun x _ => hH₂ x) isOpen_univ (fun z _ => mem_univ _) (mem_univ z)⟩
  have e : fderiv ℝ (fun z => f (G z)) z = (fderiv ℝ f (G z)).comp (fderiv ℝ G z) :=
    fderiv_comp (g := f) (f := G) z ((hf.differentiable (by norm_num)) _)
      ((hG.differentiable one_ne_zero) z)
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hH₁ _) (hGℓ z) (norm_nonneg _) hH₁0)

end Generic

noncomputable local instance instNACG₅ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance

/-- **Global `C²` bounds of bump data.** -/
theorem bump_C2_bounds {q : ℕ} {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ}
    (hbump : BumpWith q hq cb h f₀) :
    ContDiff ℝ 2 f₀ ∧ ∃ H₁ H₂ : ℝ, 0 ≤ H₁ ∧ 0 ≤ H₂ ∧ (∀ x, ‖fderiv ℝ f₀ x‖ ≤ H₁) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ f₀) x‖ ≤ H₂ := by
  have hc : ContDiff ℝ 2 f₀ := LaneA.bumpWith_contDiff hbump (n := 2)
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hc1 : HasCompactSupport (fderiv ℝ f₀) := hcs.fderiv (𝕜 := ℝ)
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f₀)) := hc1.fderiv (𝕜 := ℝ)
  have hk1 : Continuous (fderiv ℝ f₀) := hc.continuous_fderiv (by norm_num)
  have hk2 : Continuous (fderiv ℝ (fderiv ℝ f₀)) :=
    (hc.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨H₁, hH₁⟩ := hc1.exists_bound_of_continuous hk1
  obtain ⟨H₂, hH₂⟩ := hc2.exists_bound_of_continuous hk2
  exact ⟨hc, |H₁|, |H₂|, abs_nonneg _, abs_nonneg _, fun x => (hH₁ x).trans (le_abs_self _),
    fun x => (hH₂ x).trans (le_abs_self _)⟩

/-- **Uniform bounds of `D^k(ζ S_i)`** for all large `N` (PRD-67 P-3). -/
theorem cutoffSelf_iter_bound {s : ℝ} (hs0 : 0 ≤ s) {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {Tst : ℝ} {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ i : Fin (nG N), ∀ y,
      ‖iteratedFDeriv ℝ k (fun x => ζ x • selfForce s q hq N (side N i) x) y‖ ≤ C := by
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
  have hS : ∀ m : Fin (k + 1), ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ i : Fin (nG N),
      ∀ x ∈ tsupport ζ, (∀ l, δ ≤ planeRadius q hq l x) →
        ‖iteratedFDeriv ℝ m (selfForce s q hq N (side N i)) x‖ ≤ e N := fun m =>
    LemEstSelf.lemEst_self q s hs0 hq p eo β η lam A A' A'' R θ nG side hgrid (tsupport ζ) hK δ hδ m
  choose e he hev using hS
  have hZ : ∀ m : ℕ, ∃ Z : ℝ, ∀ x, ‖iteratedFDeriv ℝ m ζ x‖ ≤ Z := fun m =>
    (hcs.iteratedFDeriv m).exists_bound_of_continuous (hcd.continuous_iteratedFDeriv (by simp))
  choose Z hZ using hZ
  refine ⟨∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * |Z m|, Finset.sum_nonneg fun m _ => by positivity, ?_⟩
  have hsmall : ∀ m : Fin (k + 1), ∀ᶠ N in atTop, e m N ≤ 1 := fun m =>
    (he m).eventually (ge_mem_nhds one_pos)
  filter_upwards [eventually_all.2 hev, eventually_all.2 hsmall] with N hN hN1
  intro i y
  set S := selfForce s q hq N (side N i) with hSdef
  by_cases hy : y ∈ tsupport ζ
  · -- Leibniz rule on the open set where all plane radii exceed `δ / 2`
    set U : Set (Pos d) := {x | ∀ l, δ / 2 < planeRadius q hq l x} with hU
    have hUo : IsOpen U := by
      rw [hU, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_planeRadius q hq l)
    have hyU : y ∈ U := fun l => lt_of_lt_of_le (by linarith) (hrad y hy l)
    have hSc : ContDiffOn ℝ k S U := fun x hx =>
      (LemEstForce.contDiffAt_selfForce s q hq N (side N i)
        (fun l => lt_trans (by linarith) (hx l))).contDiffWithinAt
    have hLb := norm_iteratedFDerivWithin_smul_le (hcd.of_le (by exact_mod_cast le_top)).contDiffOn hSc
      hUo.uniqueDiffOn hyU (n := k) le_rfl
    rw [iteratedFDerivWithin_of_isOpen k hUo hyU] at hLb
    refine hLb.trans (Finset.sum_le_sum fun m hm => ?_)
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [iteratedFDerivWithin_of_isOpen m hUo hyU, iteratedFDerivWithin_of_isOpen (k - m) hUo hyU]
    have hkm : k - m < k + 1 := by omega
    have h1 := hN ⟨k - m, hkm⟩ i y hy (hrad y hy)
    have h2 := hN1 ⟨k - m, hkm⟩
    have h3 : ‖iteratedFDeriv ℝ (k - m) S y‖ ≤ 1 := h1.trans h2
    have h4 : ‖iteratedFDeriv ℝ m ζ y‖ ≤ |Z m| := (hZ m y).trans (le_abs_self _)
    have hch : (0 : ℝ) ≤ k.choose m := Nat.cast_nonneg _
    calc (k.choose m : ℝ) * ‖iteratedFDeriv ℝ m ζ y‖ * ‖iteratedFDeriv ℝ (k - m) S y‖
        ≤ (k.choose m : ℝ) * |Z m| * 1 := by gcongr
      _ = (k.choose m : ℝ) * |Z m| := mul_one _
  · have hy' : y ∉ tsupport (fun x => ζ x • S x) := fun h =>
      hy (tsupport_smul_subset_left (fun x => ζ x) (fun x => S x) h)
    have h0 : iteratedFDeriv ℝ k (fun x => ζ x • S x) y = 0 := by
      by_contra hne
      exact hy' (support_iteratedFDeriv_subset k hne)
    rw [h0, norm_zero]
    exact Finset.sum_nonneg fun m _ => by positivity

end KineticRiesz.Impl.LaneA.LemEstC2Field
