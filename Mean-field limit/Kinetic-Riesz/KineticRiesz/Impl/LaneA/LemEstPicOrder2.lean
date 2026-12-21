module

public import KineticRiesz.Impl.LaneA.LemEstC2Field
public import KineticRiesz.Impl.LaneAH.LemEstOrder2
public import KineticRiesz.Impl.LaneAH.LemEstHier
public import KineticRiesz.Impl.Holtsmark.FlowTwoSided

/-!
# lem:est LE-8h-2f (author A): order-2 and order-(2,1) bounds of the Picard field

Plumbing for the invariance step 2g (Workers/A/notes/LE8H_PLAN.txt, UPDATE R17, 2f).
- `compField_C21_const`: the mean field `F_u = ∑_j ω_j K_s * ρ_{μ_{j,u}}` is `C²` with `‖D²F_u‖ ≤ W B₂ c_R` and
  `Lip D²F_u ≤ W (B₃ c_{R+1} + 2 B₂ c_R)`, `W = ∑ |ω_j|`, where `B₂`, `B₃` bound `D²` and `Lip D²` of the densities
  (order-2 analogue of `LemEstC2Field.compField_C11_const`; uses AH's 8e `le8e_conv_holds`).
- `pic_order2`: for flows `Y i` of Holtsmark phase fields (`IsC1FieldM` with bound `L`, `IsC2DerivM`) whose second
  derivatives satisfy the envelopes of 8d, the densities `f₀ ∘ Y i t 0` have `‖D²‖ ≤ H₂ℓ² + H₁M₂` (`comp_C2_bounds`) and
  `Lip D² ≤ H₃ℓ³ + 3H₂ℓM₂ + H₁M₃` (AH's 8e `le8e_comp_holds`), with `ℓ = e^{LT}` (Holtsmark base theory),
  `M₂ = C a₂ e^{bt}/b`, `M₃ = C (a₃ + a₂²) e^{2bt}/b` (AH's 8d `le8d_hier`), and the field bounds follow.
  Constants (C-2): `C` depends only on `L` and `T`; it is chosen before `n, ω, f₀, Y, b, a₂, a₃`.
- `bump_C3_lip`: a global Lipschitz bound of `D²f₀` for bump data.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Convolution

namespace KineticRiesz.Impl.LaneA.LemEstPicOrder2

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstFieldC2
  KineticRiesz.Impl.Holtsmark

variable {d : ℕ}

attribute [local instance] phase_isNegInvariant phase_isAddLeftInvariant

noncomputable local instance instNACGP₂ : NormedAddCommGroup (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNSP₂ : NormedSpace ℝ (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNACGQ₂ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNSQ₂ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) := inferInstance

/-- Precomposition with `inl` does not increase the norm of a bilinear map. -/
theorem norm_pre_inl_le (M : Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :
    ‖((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).comp
      (M.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg M) fun v w => ?_
  have e : (((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).comp
      (M.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))) v w =
      M (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) v) (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) w) := rfl
  rw [e]
  refine (M.le_opNorm₂ _ _).trans (le_of_eq ?_)
  rw [LemEstFlowC1.norm_inl_apply, LemEstFlowC1.norm_inl_apply]

/-- **`F_u` is `C²` with explicit order-2 and order-(2,1) constants.** -/
theorem compField_C21_const (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {u : ℝ}
    (ω : Fin n → ℝ) {R B₂ B₃ : ℝ} (hc : ∀ j, ContDiff ℝ 2 (compDens f₀ Ψ j u))
    (hR : ∀ j y, compDens f₀ Ψ j u y ≠ 0 → ‖y‖ ≤ R)
    (hB₂ : ∀ j y, ‖fderiv ℝ (fderiv ℝ (compDens f₀ Ψ j u)) y‖ ≤ B₂)
    (hB₃ : ∀ j y y', ‖fderiv ℝ (fderiv ℝ (compDens f₀ Ψ j u)) y - fderiv ℝ (fderiv ℝ (compDens f₀ Ψ j u)) y'‖ ≤
      B₃ * ‖y - y'‖) :
    ContDiff ℝ 2 (compField s f₀ ω Ψ u) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (compField s f₀ ω Ψ u)) x‖ ≤ (∑ j, |ω j|) * (B₂ * fieldConst d s R)) ∧
      ∀ x x' : Pos d, ‖fderiv ℝ (fderiv ℝ (compField s f₀ ω Ψ u)) x -
          fderiv ℝ (fderiv ℝ (compField s f₀ ω Ψ u)) x'‖ ≤
        (∑ j, |ω j|) * (B₃ * fieldConst d s (R + 1) + 2 * B₂ * fieldConst d s R) * ‖x - x'‖ := by
  set A : Pos d →L[ℝ] Phase d := ContinuousLinearMap.inl ℝ (Pos d) (Pos d) with hA
  set P : (Phase d →L[ℝ] Pos d) →L[ℝ] (Pos d →L[ℝ] Pos d) :=
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip A with hP
  have hconv := fun j => KineticRiesz.Impl.LaneAH.LemEstOrder2.le8e_conv_core hd hs0 hsd (hc j) (hR j) (hB₂ j) (hB₃ j)
  set h : Fin n → Phase d → Pos d := fun j => kTil s ⋆[smulBil d, volume] compDens f₀ Ψ j u with hh
  have hfun : compField s f₀ ω Ψ u = fun y => ∑ j, ω j • h j (A y) := by
    funext y
    unfold compField
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [densField_eq_conv s ((hc j).continuous.measurable) (fun z => hf₀ _)]
    rfl
  have hh2 : ∀ j, ContDiff ℝ 2 (h j) := fun j => (hconv j).1
  have hd1 : ∀ j, Differentiable ℝ (h j) := fun j => (hh2 j).differentiable (by norm_num)
  have hd2 : ∀ j, Differentiable ℝ (fderiv ℝ (h j)) := fun j =>
    ((hh2 j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set D1 : Pos d → (Pos d →L[ℝ] Pos d) := fun y => ∑ j, ω j • P (fderiv ℝ (h j) (A y)) with hD1
  set D2 : Pos d → (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := fun y =>
    ∑ j, ω j • P.comp ((fderiv ℝ (fderiv ℝ (h j)) (A y)).comp A) with hD2
  have hder1 : ∀ y, HasFDerivAt (compField s f₀ ω Ψ u) (D1 y) y := fun y => by
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact (((hd1 j) (A y)).hasFDerivAt.comp y A.hasFDerivAt).const_smul (ω j)
  have hder2 : ∀ y, HasFDerivAt D1 (D2 y) y := fun y => by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact (P.hasFDerivAt.comp y (((hd2 j) (A y)).hasFDerivAt.comp y A.hasFDerivAt)).const_smul (ω j)
  have hfd1 : fderiv ℝ (compField s f₀ ω Ψ u) = D1 := funext fun y => (hder1 y).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (compField s f₀ ω Ψ u)) = D2 := by
    rw [hfd1]; exact funext fun y => (hder2 y).fderiv
  refine ⟨?_, fun x => ?_, fun x x' => ?_⟩
  · rw [hfun]
    exact ContDiff.sum fun j _ => ((hh2 j).comp A.contDiff).const_smul (ω j)
  · rw [hfd2]
    simp only [hD2]
    rw [Finset.sum_mul]
    refine (norm_sum_le (E := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_pre_inl_le _).trans ((hconv j).2.1 _)) (abs_nonneg _)
  · rw [hfd2]
    simp only [hD2]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le (E := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have e : ω j • P.comp ((fderiv ℝ (fderiv ℝ (h j)) (A x)).comp A) -
        ω j • P.comp ((fderiv ℝ (fderiv ℝ (h j)) (A x')).comp A) =
        ω j • P.comp ((fderiv ℝ (fderiv ℝ (h j)) (A x) - fderiv ℝ (fderiv ℝ (h j)) (A x')).comp A) := by
      rw [← smul_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_pre_inl_le _).trans ?_) (abs_nonneg _)
    refine ((hconv j).2.2 _ _).trans (le_of_eq ?_)
    rw [← map_sub, hA, LemEstFlowC1.norm_inl_apply]

/-- A global bound of `D²` gives a global Lipschitz bound of `D` (mean value theorem). -/
theorem lip_of_d2 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} (hg : ContDiff ℝ 2 g) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M) (z z' : X) :
    ‖fderiv ℝ g z - fderiv ℝ g z'‖ ≤ M * ‖z - z'‖ := by
  have hd : Differentiable ℝ (fderiv ℝ g) := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hd w) (fun w _ => hM w) (mem_univ z')
    (mem_univ z)

/-- **LE-8h-2f.** Order-2 and order-(2,1) bounds of `compField` for flows of Holtsmark phase fields with the
8d envelopes. `C` depends only on `L` and `T`. -/
theorem pic_order2 (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (Y : Fin n → ℝ → ℝ → Phase d → Phase d)
      (H₁ H₂ H₃ R b a₂ a₃ : ℝ), ContDiff ℝ 2 f₀ → (∀ z, 0 ≤ f₀ z) → (∀ z, ‖fderiv ℝ f₀ z‖ ≤ H₁) →
      (∀ z, ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ H₂) →
      (∀ z z', ‖fderiv ℝ (fderiv ℝ f₀) z - fderiv ℝ (fderiv ℝ f₀) z'‖ ≤ H₃ * ‖z - z'‖) →
      1 ≤ b → 0 ≤ a₂ → 0 ≤ a₃ →
      (∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
        (D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)) (L2 : ℝ),
        IsC1FieldM H D L ∧ IsC2DerivM D D2 L2 ∧ IsFlowOf H T (Y i) ∧
        (∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖D2 u y‖ ≤ a₂ * Real.exp (b * u)) ∧
        (∀ u ∈ Icc (0 : ℝ) T, ∀ y y', ‖D2 u y - D2 u y'‖ ≤ a₃ * Real.exp (2 * b * u) * ‖y - y'‖)) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
      ∀ t ∈ Icc (0 : ℝ) T,
        ContDiff ℝ 2 (compField s f₀ ω Y t) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ (compField s f₀ ω Y t)) x‖ ≤
          (∑ j, |ω j|) * ((H₂ * Real.exp (L * T) * Real.exp (L * T) + H₁ * (C * a₂ * Real.exp (b * t) / b)) *
            fieldConst d s R)) ∧
        ∀ x x' : Pos d, ‖fderiv ℝ (fderiv ℝ (compField s f₀ ω Y t)) x -
            fderiv ℝ (fderiv ℝ (compField s f₀ ω Y t)) x'‖ ≤
          (∑ j, |ω j|) * ((H₃ * Real.exp (L * T) ^ 3 + 3 * H₂ * Real.exp (L * T) * (C * a₂ * Real.exp (b * t) / b) +
              H₁ * (C * (a₃ + a₂ ^ 2) * Real.exp (2 * b * t) / b)) * fieldConst d s (R + 1) +
            2 * (H₂ * Real.exp (L * T) * Real.exp (L * T) + H₁ * (C * a₂ * Real.exp (b * t) / b)) *
              fieldConst d s R) * ‖x - x'‖ := by
  obtain ⟨C, hC0, hC⟩ := le8d_hier L T hL hT
  refine ⟨C, hC0, ?_⟩
  intro n f₀ ω Y H₁ H₂ H₃ R b a₂ a₃ hf₀ hf₀0 hH₁ hH₂ hH₃ hb ha₂ ha₃ hfl hR t ht
  set ℓ : ℝ := Real.exp (L * T) with hℓdef
  set M2 : ℝ := C * a₂ * Real.exp (b * t) / b with hM2def
  set M3 : ℝ := C * (a₃ + a₂ ^ 2) * Real.exp (2 * b * t) / b with hM3def
  have hb0 : 0 < b := by linarith
  have hM2 : 0 ≤ M2 := by positivity
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  -- per-species data of the backward maps `Y i t 0`
  have hsp : ∀ i, ContDiff ℝ 2 (Y i t 0) ∧ (∀ z, ‖fderiv ℝ (Y i t 0) z‖ ≤ ℓ) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (Y i t 0)) z‖ ≤ M2) ∧
      ∀ z z', ‖fderiv ℝ (fderiv ℝ (Y i t 0)) z - fderiv ℝ (fderiv ℝ (Y i t 0)) z'‖ ≤ M3 * ‖z - z'‖ := by
    intro i
    obtain ⟨H, D, D2, L2, h1, h2, hY, hd2, hd3⟩ := hfl i
    obtain ⟨hc2, hb2, hb3⟩ := hC H D D2 L2 (Y i) b a₂ a₃ hb ha₂ ha₃ h1 h2 hY hd2 hd3 t ht
    refine ⟨hc2, fun z => ?_, hb2, hb3⟩
    refine ((h1.base_theory hY ht).2.1 0 h0T z).trans (Real.exp_le_exp.2 ?_)
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 hL
  have hc : ∀ j, ContDiff ℝ 2 (compDens f₀ Y j t) := fun j => hf₀.comp (hsp j).1
  have hB₂ : ∀ j y, ‖fderiv ℝ (fderiv ℝ (compDens f₀ Y j t)) y‖ ≤ H₂ * ℓ * ℓ + H₁ * M2 := fun j y =>
    (LemEstC2Field.comp_C2_bounds hf₀ hH₁ hH₂ ((hsp j).1.of_le (by norm_num)) hM2 (hsp j).2.1
      (lip_of_d2 (hsp j).1 (hsp j).2.2.1) y).2
  have hB₃ : ∀ j y y', ‖fderiv ℝ (fderiv ℝ (compDens f₀ Y j t)) y - fderiv ℝ (fderiv ℝ (compDens f₀ Y j t)) y'‖ ≤
      (H₃ * ℓ ^ 3 + 3 * H₂ * ℓ * M2 + H₁ * M3) * ‖y - y'‖ := fun j y y' =>
    KineticRiesz.Impl.LaneAH.LemEstOrder2.le8e_comp_core f₀ (Y j t 0) H₁ H₂ H₃ ℓ M2 M3 hf₀ (hsp j).1 hH₁ hH₂ hH₃ (hsp j).2.1 (hsp j).2.2.1
      (hsp j).2.2.2 y y'
  have hR' : ∀ j y, compDens f₀ Y j t y ≠ 0 → ‖y‖ ≤ R := fun j y hy => hR j t ht y hy
  obtain ⟨h1, h2, h3⟩ := compField_C21_const hd hs0 hsd hf₀0 ω hc hR' hB₂ hB₃
  exact ⟨h1, h2, h3⟩

noncomputable local instance instNACG₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNS₁ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNACG₂ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNS₂ : NormedSpace ℝ (Phase d →L[ℝ] ℝ) := inferInstance

/-- **Global Lipschitz bound of `D²f₀`** for bump data. -/
theorem bump_C3_lip {q : ℕ} {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) :
    ∃ H₃ : ℝ, 0 ≤ H₃ ∧
      ∀ z z', ‖fderiv ℝ (fderiv ℝ f₀) z - fderiv ℝ (fderiv ℝ f₀) z'‖ ≤ H₃ * ‖z - z'‖ := by
  have hc : ContDiff ℝ 3 f₀ := LaneA.bumpWith_contDiff hbump (n := 3)
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f₀)) := (hcs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f₀)) :=
    (hc.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, hK⟩ := hd2.lipschitzWith_of_hasCompactSupport hc2 one_ne_zero
  refine ⟨K, K.2, fun z z' => ?_⟩
  have := hK.dist_le_mul z z'
  rwa [dist_eq_norm, dist_eq_norm] at this

end KineticRiesz.Impl.LaneA.LemEstPicOrder2
