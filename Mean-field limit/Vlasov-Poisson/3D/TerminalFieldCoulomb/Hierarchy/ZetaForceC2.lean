import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaForceC1
import TerminalFieldCoulomb.Hierarchy.MarkedBounded
import TerminalFieldCoulomb.Hierarchy.FlowC2

/-!
# `C²` of the ζ/j-regularized auxiliary force in `x` (`hier_smooth_regularity`; 6a/6b)

Source (the corresponding source passage): "Its derivatives and inverse derivatives of orders one and two are bounded at each
fixed approximation by the variational equations", with `E_j` used throughout (the corresponding source passage; `E_j` is `C²`
at fixed `j`, `spaceMollify_isC2`).

* `exists_bound_fderiv_kernelSmooth`, `norm_fderiv_pairAvg_le`, `norm_fderiv_fderiv_pairAvg_le`,
  `exists_bound_derivs_zeta`: global bounds on the first and second `x`-derivatives of the pair
  force `P_i` and the empirical field `A_i(x) = (K_a * μ^x)(xᵢ)` (from the `C_j c^{-2-j}` kernel
  bounds, through the Lipschitz constant of the derivative);
* `exists_bound_fderiv_clip_one`: the clip profile has bounded first and second derivatives
  (compact support);
* `zetaQ1`, `hasFDerivAt_zetaQ`, `continuous_zetaQ1`, `norm_zetaQ1_le`: the explicit `x`-derivative
  (clip-term chain rule, scaling `c_β(y) = β c_1(β⁻¹ y)`) of the evaluated rows of
  `zetaAuxForceDeriv`, its joint continuity in `(t, x)` and the second-derivative bound for
  `b(t) ≥ β₀ > 0`;
* `exists_zetaAuxForce_C2` (`ZetaForceC2`): for a `C¹` field `E` with `C¹` derivative `DE`
  (`D2E` jointly continuous, `‖DE‖ ≤ BE₁`, `‖D²E‖ ≤ BE₂`) there is a jointly continuous `D2F` with
  `HasFDerivAt (zetaAuxForceDeriv t) (D2F t x) x`, and on `t ∈ [0, T]` bounds `B₁` on the first and
  `B₂` on the second derivative, uniform in `x`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {N : ℕ}

/-- First and second derivative bounds of `K_c`. -/
theorem exists_bound_fderiv_kernelSmooth (hψ : IsRadialMollifier ψ) {c : ℝ} (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, ∀ z, ‖fderiv ℝ (kernelSmooth ψ c) z‖ ≤ C₁ ∧
      ‖fderiv ℝ (fderiv ℝ (kernelSmooth ψ c)) z‖ ≤ C₂ := by
  obtain ⟨M₁, -, h₁⟩ := exists_bound_iteratedFDeriv_kernelSmooth_sup hψ 1
  obtain ⟨M₂, -, h₂⟩ := exists_bound_iteratedFDeriv_kernelSmooth_sup hψ 2
  refine ⟨M₁ * ((c ^ (2 + 1)))⁻¹, M₂ * ((c ^ (2 + 2)))⁻¹, fun z => ⟨?_, ?_⟩⟩
  · have := h₁ c hc z
    rwa [norm_iteratedFDeriv_one] at this
  · have := h₂ c hc z
    rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      at this

/-- The pair average `N⁻¹ ∑_{j ∈ S} g(xᵢ − xⱼ)`. -/
noncomputable def pairAvg (g : Space → Space) (N : ℕ) (i : Fin N) (S : Finset (Fin N))
    (x : Cfg N) : Space :=
  (N : ℝ)⁻¹ • ∑ j ∈ S, g (x i - x j)

/-- The coordinate-difference map `x ↦ xᵢ − xⱼ`. -/
noncomputable def diffL (N : ℕ) (i j : Fin N) : Cfg N →L[ℝ] Space :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) j

theorem diffL_apply (i j : Fin N) (x : Cfg N) : diffL N i j x = x i - x j := rfl

theorem norm_diffL_le (i j : Fin N) : ‖diffL N i j‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun k => ?_
  rw [diffL_apply]
  have := norm_le_pi_norm k i
  have := norm_le_pi_norm k j
  have := norm_sub_le (k i) (k j)
  linarith

theorem contDiff_pairAvg {g : Space → Space} (hg : ContDiff ℝ ∞ g) (N : ℕ) (i : Fin N)
    (S : Finset (Fin N)) : ContDiff ℝ ∞ (pairAvg g N i S) := by
  unfold pairAvg
  refine ContDiff.const_smul _ (ContDiff.sum fun j _ => hg.comp ?_)
  exact (contDiff_apply ℝ Space i).sub (contDiff_apply ℝ Space j)

theorem hasFDerivAt_pairAvg {g : Space → Space} (hg : Differentiable ℝ g) (N : ℕ) (i : Fin N)
    (S : Finset (Fin N)) (x : Cfg N) :
    HasFDerivAt (pairAvg g N i S)
      ((N : ℝ)⁻¹ • ∑ j ∈ S, (fderiv ℝ g (x i - x j)).comp (diffL N i j)) x := by
  unfold pairAvg
  have hs : HasFDerivAt (fun y : Cfg N => ∑ j ∈ S, g (y i - y j))
      (∑ j ∈ S, (fderiv ℝ g (x i - x j)).comp (diffL N i j)) x :=
    HasFDerivAt.fun_sum fun j _ =>
      ((hg (x i - x j)).hasFDerivAt).comp x (diffL N i j).hasFDerivAt
  exact hs.const_smul (N : ℝ)⁻¹

theorem fderiv_pairAvg {g : Space → Space} (hg : Differentiable ℝ g) (N : ℕ) (i : Fin N)
    (S : Finset (Fin N)) :
    fderiv ℝ (pairAvg g N i S) =
      fun x => (N : ℝ)⁻¹ • ∑ j ∈ S, (fderiv ℝ g (x i - x j)).comp (diffL N i j) :=
  funext fun x => (hasFDerivAt_pairAvg hg N i S x).fderiv

theorem card_div_le (N : ℕ) (i : Fin N) (S : Finset (Fin N)) : (N : ℝ)⁻¹ * S.card ≤ 1 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fin.pos i
  have hcard : (S.card : ℝ) ≤ N := by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  rw [inv_mul_le_iff₀ hN]; linarith

/-- First-derivative bound of a pair average. -/
theorem norm_fderiv_pairAvg_le {g : Space → Space} (hg : Differentiable ℝ g) {C₁ : ℝ}
    (hC : ∀ z, ‖fderiv ℝ g z‖ ≤ C₁) (N : ℕ) (i : Fin N) (S : Finset (Fin N)) (x : Cfg N) :
    ‖fderiv ℝ (pairAvg g N i S) x‖ ≤ 2 * C₁ := by
  have hC0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC 0)
  rw [fderiv_pairAvg hg]
  have hN : 0 ≤ (N : ℝ)⁻¹ := by positivity
  rw [norm_smul, Real.norm_of_nonneg hN]
  have hterm : ∀ j, ‖(fderiv ℝ g (x i - x j)).comp (diffL N i j)‖ ≤ 2 * C₁ := fun j =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      nlinarith [norm_diffL_le i j, hC (x i - x j), norm_nonneg (diffL N i j),
        norm_nonneg (fderiv ℝ g (x i - x j))])
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ S, (fderiv ℝ g (x i - x j)).comp (diffL N i j)‖
      ≤ (N : ℝ)⁻¹ * (S.card * (2 * C₁)) := by
        gcongr
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((N : ℝ)⁻¹ * S.card) * (2 * C₁) := by ring
    _ ≤ 1 * (2 * C₁) := by gcongr; exact card_div_le N i S
    _ = 2 * C₁ := one_mul _

/-- Second-derivative bound of a pair average (via the Lipschitz constant of its derivative). -/
theorem norm_fderiv_fderiv_pairAvg_le {g : Space → Space} (hg : ContDiff ℝ 2 g) {C₂ : ℝ}
    (hC : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C₂) (N : ℕ) (i : Fin N) (S : Finset (Fin N))
    (x : Cfg N) : ‖fderiv ℝ (fderiv ℝ (pairAvg g N i S)) x‖ ≤ 4 * C₂ := by
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hC0 : 0 ≤ C₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (hC 0)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv (n := 1)).1 hg |>.2.2
  have hLip : LipschitzWith (Real.toNNReal C₂) (fderiv ℝ g) :=
    lipschitzWith_of_hasFDerivAt_bound (g' := fderiv ℝ (fderiv ℝ g))
      (fun z => ((hg1.differentiable one_ne_zero) z).hasFDerivAt) hC
  have hM : LipschitzWith (Real.toNNReal (4 * C₂)) (fderiv ℝ (pairAvg g N i S)) := by
    rw [fderiv_pairAvg hgd]
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have e : ∀ (a : ℝ) (u v : Cfg N →L[ℝ] Space), a • u - a • v = a • (u - v) :=
      fun a u v => (smul_sub a u v).symm
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    have hterm : ∀ j, ‖(fderiv ℝ g (x i - x j)).comp (diffL N i j) -
        (fderiv ℝ g (x' i - x' j)).comp (diffL N i j)‖ ≤ 4 * C₂ * ‖x - x'‖ := fun j => by
      rw [← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := hLip.dist_le_mul (x i - x j) (x' i - x' j)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0] at h1
      have h2 : ‖(x i - x j) - (x' i - x' j)‖ ≤ 2 * ‖x - x'‖ := by
        have := norm_diffL_le i j
        have h3 := (diffL N i j).le_opNorm (x - x')
        rw [map_sub, diffL_apply, diffL_apply] at h3
        nlinarith [norm_nonneg (x - x')]
      have h4 := norm_diffL_le i j
      have h5 : ‖fderiv ℝ g (x i - x j) - fderiv ℝ g (x' i - x' j)‖ ≤ 2 * C₂ * ‖x - x'‖ := by
        nlinarith
      nlinarith [norm_nonneg (diffL N i j), norm_nonneg (x - x'),
        norm_nonneg (fderiv ℝ g (x i - x j) - fderiv ℝ g (x' i - x' j))]
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ S, ((fderiv ℝ g (x i - x j)).comp (diffL N i j) -
          (fderiv ℝ g (x' i - x' j)).comp (diffL N i j))‖
        ≤ (N : ℝ)⁻¹ * (S.card * (4 * C₂ * ‖x - x'‖)) := by
          gcongr
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N : ℝ)⁻¹ * S.card) * (4 * C₂ * ‖x - x'‖) := by ring
      _ ≤ 1 * (4 * C₂ * ‖x - x'‖) := by gcongr; exact card_div_le N i S
      _ = _ := one_mul _
  have := norm_fderiv_le_of_lipschitz ℝ hM (x₀ := x)
  rwa [Real.coe_toNNReal _ (by positivity)] at this


/-! ### Bounds for `zetaPairForce` and the empirical field along the diagonal -/

theorem zetaPairForce_eq (ψ : Space → ℝ) (ζ a : ℝ) (N : ℕ) (i : Fin N) :
    (fun x : Cfg N => zetaPairForce ψ ζ a N x i) =
      fun x => pairAvg (kernelSmooth ψ ζ) N i (Finset.univ.erase i) x -
        pairAvg (kernelSmooth ψ a) N i (Finset.univ.erase i) x := by
  funext x
  unfold zetaPairForce pairAvg
  rw [← smul_sub, Finset.sum_sub_distrib]

theorem empSmoothField_apply_eq (ψ : Space → ℝ) (a : ℝ) (N : ℕ) (i : Fin N) :
    (fun x : Cfg N => empSmoothField ψ a N x (x i)) =
      pairAvg (kernelSmooth ψ a) N i Finset.univ := rfl

theorem contDiff_zetaPairForce_i (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    (N : ℕ) (i : Fin N) : ContDiff ℝ ∞ fun x : Cfg N => zetaPairForce ψ ζ a N x i :=
  contDiff_zetaPairForce hψ hζ ha N i

/-- Global bounds on the derivatives of the pair force `P_i = zetaPairForce · i` and of the
empirical field `A_i(x) = (K_a * μ^x)(xᵢ)`: `‖DA_i‖ ≤ BA₁`, `‖D²A_i‖ ≤ BA₂`, `‖D²P_i‖ ≤ BP₂`. -/
theorem exists_bound_derivs_zeta (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    (N : ℕ) : ∃ BA₁ BA₂ BP₂ : ℝ, ∀ (i : Fin N) (x : Cfg N),
      ‖fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x‖ ≤ BA₁ ∧
      ‖fderiv ℝ (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i))) x‖ ≤ BA₂ ∧
      ‖fderiv ℝ (fderiv ℝ (fun z : Cfg N => zetaPairForce ψ ζ a N z i)) x‖ ≤ BP₂ := by
  obtain ⟨Cζ₁, Cζ₂, hζb⟩ := exists_bound_fderiv_kernelSmooth hψ hζ
  obtain ⟨Ca₁, Ca₂, hab⟩ := exists_bound_fderiv_kernelSmooth hψ ha
  have hKζ : ContDiff ℝ ∞ (kernelSmooth ψ ζ) := hψ.contDiff_kernelSmooth hζ
  have hKa : ContDiff ℝ ∞ (kernelSmooth ψ a) := hψ.contDiff_kernelSmooth ha
  have hKζ2 : ContDiff ℝ 2 (kernelSmooth ψ ζ) := hKζ.of_le (WithTop.coe_le_coe.2 le_top)
  have hKa2 : ContDiff ℝ 2 (kernelSmooth ψ a) := hKa.of_le (WithTop.coe_le_coe.2 le_top)
  have hC2ζ : 0 ≤ Cζ₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ (kernelSmooth ψ ζ)) 0)).trans (hζb 0).2
  have hC2a : 0 ≤ Ca₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ (kernelSmooth ψ a)) 0)).trans (hab 0).2
  refine ⟨2 * Ca₁, 4 * Ca₂, 4 * Cζ₂ + 4 * Ca₂, fun i x => ⟨?_, ?_, ?_⟩⟩
  · rw [empSmoothField_apply_eq]
    exact norm_fderiv_pairAvg_le (hKa.differentiable (by simp)) (fun z => (hab z).1) N i _ x
  · rw [empSmoothField_apply_eq]
    exact norm_fderiv_fderiv_pairAvg_le hKa2 (fun z => (hab z).2) N i _ x
  · rw [zetaPairForce_eq]
    have hYζ : ContDiff ℝ ∞ (pairAvg (kernelSmooth ψ ζ) N i (Finset.univ.erase i)) :=
      contDiff_pairAvg hKζ N i _
    have hYa : ContDiff ℝ ∞ (pairAvg (kernelSmooth ψ a) N i (Finset.univ.erase i)) :=
      contDiff_pairAvg hKa N i _
    have hd1 : fderiv ℝ (fun x => pairAvg (kernelSmooth ψ ζ) N i (Finset.univ.erase i) x -
        pairAvg (kernelSmooth ψ a) N i (Finset.univ.erase i) x) =
        fun x => fderiv ℝ (pairAvg (kernelSmooth ψ ζ) N i (Finset.univ.erase i)) x -
          fderiv ℝ (pairAvg (kernelSmooth ψ a) N i (Finset.univ.erase i)) x :=
      funext fun x => fderiv_sub ((hYζ.differentiable (by simp)) x) ((hYa.differentiable (by simp)) x)
    rw [hd1]
    have hf1ζ : Differentiable ℝ (fderiv ℝ (pairAvg (kernelSmooth ψ ζ) N i (Finset.univ.erase i))) :=
      (hYζ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    have hf1a : Differentiable ℝ (fderiv ℝ (pairAvg (kernelSmooth ψ a) N i (Finset.univ.erase i))) :=
      (hYa.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    rw [fderiv_fun_sub (hf1ζ x) (hf1a x)]
    have hh := norm_sub_le
      (fderiv ℝ (fderiv ℝ (pairAvg (kernelSmooth ψ ζ) N i (Finset.univ.erase i))) x)
      (fderiv ℝ (fderiv ℝ (pairAvg (kernelSmooth ψ a) N i (Finset.univ.erase i))) x)
    have := norm_fderiv_fderiv_pairAvg_le hKζ2 (fun z => (hζb z).2) N i (Finset.univ.erase i) x
    have := norm_fderiv_fderiv_pairAvg_le hKa2 (fun z => (hab z).2) N i (Finset.univ.erase i) x
    linarith


/-! ### Clip derivative bounds -/

theorem exists_bound_fderiv_clip_one (hξ : IsClipProfile ξ) :
    ∃ C₁ C₂ : ℝ, ∀ y, ‖fderiv ℝ (clip ξ 1) y‖ ≤ C₁ ∧ ‖fderiv ℝ (fderiv ℝ (clip ξ 1)) y‖ ≤ C₂ := by
  have h := contDiff_clip_one hξ
  have hs := hasCompactSupport_clip_one hξ
  obtain ⟨C₁, hC₁⟩ := (h.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hs.fderiv ℝ)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (clip ξ 1)) := h.fderiv_right (m := ∞) (by simp)
  obtain ⟨C₂, hC₂⟩ := (h2.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hs.fderiv ℝ).fderiv ℝ)
  exact ⟨C₁, C₂, fun y => ⟨hC₁ y, hC₂ y⟩⟩

theorem hasFDerivAt_apply_const {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : X → Y →L[ℝ] Z} {c' : X →L[ℝ] (Y →L[ℝ] Z)} {x : X} (h : HasFDerivAt c c' x) (v : Y) :
    HasFDerivAt (fun x => c x v) (c'.flip v) x := by
  have := (ContinuousLinearMap.apply ℝ Z v).hasFDerivAt.comp x h
  refine this.congr_fderiv ?_
  ext w
  rfl

/-! ### The derivative of the `y`-evaluated, `i`-th row of `zetaAuxForceDeriv` -/

/-- The coordinate projection `Cfg N →L Space`. -/
noncomputable def projL (N : ℕ) (i : Fin N) : Cfg N →L[ℝ] Space :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) i

/-- The explicit `x`-derivative of `x ↦ (zetaAuxForceDerivI t x i) y`. -/
noncomputable def zetaQ1 (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space)
    (D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)) (N : ℕ) (i : Fin N) (y : Cfg N)
    (t : ℝ) (x : Cfg N) : Cfg N →L[ℝ] Space :=
  (fderiv ℝ (fderiv ℝ (fun z : Cfg N => zetaPairForce ψ ζ a N z i)) x).flip y +
    ((D2E t (x i)).comp (projL N i)).flip (y i) +
    ((fderiv ℝ (clip ξ 1) ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))).comp
        ((fderiv ℝ (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i))) x).flip y -
          ((D2E t (x i)).comp (projL N i)).flip (y i)) +
      ((fderiv ℝ (fderiv ℝ (clip ξ 1))
          ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))).comp
        ((b t)⁻¹ • (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x -
          (DE t (x i)).comp (projL N i)))).flip
        (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x y - DE t (x i) (y i)))

theorem hasFDerivAt_zetaQ (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : ∀ t x, HasFDerivAt (E t) (DE t x) x) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (N : ℕ) (i : Fin N) (y : Cfg N) (t : ℝ) (x : Cfg N) :
    HasFDerivAt (fun x => zetaAuxForceDerivI ψ ξ ζ a b E DE N t x i y)
      (zetaQ1 ψ ξ ζ a b E DE D2E N i y t x) x := by
  have hP : ContDiff ℝ ∞ fun z : Cfg N => zetaPairForce ψ ζ a N z i :=
    contDiff_zetaPairForce hψ hζ ha N i
  have hA : ContDiff ℝ ∞ fun z : Cfg N => empSmoothField ψ a N z (z i) :=
    contDiff_empSmoothField_apply hψ ha N i
  have hP1 : ContDiff ℝ ∞ (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i) :=
    hP.fderiv_right (m := ∞) (by simp)
  have hA1 : ContDiff ℝ ∞ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) :=
    hA.fderiv_right (m := ∞) (by simp)
  have hc : ContDiff ℝ ∞ (clip ξ 1) := contDiff_clip_one hξ
  have hc1 : ContDiff ℝ ∞ (fderiv ℝ (clip ξ 1)) := hc.fderiv_right (m := ∞) (by simp)
  have hpr : HasFDerivAt (fun z : Cfg N => z i) (projL N i) x := (projL N i).hasFDerivAt
  have hEi : HasFDerivAt (fun z : Cfg N => E t (z i)) ((DE t (x i)).comp (projL N i)) x :=
    (hE t (x i)).comp x hpr
  have hDEi : HasFDerivAt (fun z : Cfg N => DE t (z i)) ((D2E t (x i)).comp (projL N i)) x :=
    (hE2 t (x i)).comp x hpr
  have hAd : HasFDerivAt (fun z : Cfg N => empSmoothField ψ a N z (z i))
      (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x) x :=
    ((hA.differentiable (by simp)) x).hasFDerivAt
  have hP1d : HasFDerivAt (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i)
      (fderiv ℝ (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i) x) x :=
    ((hP1.differentiable (by simp)) x).hasFDerivAt
  have hA1d : HasFDerivAt (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i))
      (fderiv ℝ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) x) x :=
    ((hA1.differentiable (by simp)) x).hasFDerivAt
  have hu : HasFDerivAt (fun z : Cfg N => (b t)⁻¹ • (empSmoothField ψ a N z (z i) - E t (z i)))
      ((b t)⁻¹ • (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x -
        (DE t (x i)).comp (projL N i))) x :=
    (hAd.sub hEi).const_smul (b t)⁻¹
  have hDc : HasFDerivAt (fun z : Cfg N => fderiv ℝ (clip ξ 1)
      ((b t)⁻¹ • (empSmoothField ψ a N z (z i) - E t (z i))))
      ((fderiv ℝ (fderiv ℝ (clip ξ 1))
          ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))).comp
        ((b t)⁻¹ • (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x -
          (DE t (x i)).comp (projL N i)))) x :=
    (((hc1.differentiable (by simp)) _).hasFDerivAt).comp x hu
  have hR : HasFDerivAt (fun z : Cfg N =>
      fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) z y - DE t (z i) (y i))
      ((fderiv ℝ (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i))) x).flip y -
        ((D2E t (x i)).comp (projL N i)).flip (y i)) x :=
    (hasFDerivAt_apply_const hA1d y).sub (hasFDerivAt_apply_const hDEi (y i))
  have hC := hDc.clm_apply hR
  have h1 := hasFDerivAt_apply_const hP1d y
  have h2 := hasFDerivAt_apply_const hDEi (y i)
  have := (h1.add h2).add hC
  convert this using 1
  · funext z
    simp [zetaAuxForceDerivI, add_assoc]
  · simp only [zetaQ1]


theorem continuous_zetaQ1 (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hEc : Continuous (uncurry E))
    (hDEc : Continuous (uncurry DE)) (hD2Ec : Continuous (uncurry D2E))
    (N : ℕ) (i : Fin N) (y : Cfg N) :
    Continuous (uncurry (zetaQ1 ψ ξ ζ a b E DE D2E N i y)) := by
  have hP : ContDiff ℝ ∞ fun z : Cfg N => zetaPairForce ψ ζ a N z i :=
    contDiff_zetaPairForce hψ hζ ha N i
  have hA : ContDiff ℝ ∞ fun z : Cfg N => empSmoothField ψ a N z (z i) :=
    contDiff_empSmoothField_apply hψ ha N i
  have hP1 : ContDiff ℝ ∞ (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i) :=
    hP.fderiv_right (m := ∞) (by simp)
  have hA1 : ContDiff ℝ ∞ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) :=
    hA.fderiv_right (m := ∞) (by simp)
  have hc : ContDiff ℝ ∞ (clip ξ 1) := contDiff_clip_one hξ
  have hc1 : ContDiff ℝ ∞ (fderiv ℝ (clip ξ 1)) := hc.fderiv_right (m := ∞) (by simp)
  have cx : Continuous fun p : ℝ × Cfg N => p.2 := continuous_snd
  have cxi : Continuous fun p : ℝ × Cfg N => p.2 i := (continuous_apply i).comp continuous_snd
  have cpair : Continuous fun p : ℝ × Cfg N => (p.1, p.2 i) := continuous_fst.prodMk cxi
  have cP2 : Continuous fun p : ℝ × Cfg N =>
      fderiv ℝ (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i) p.2 :=
    (hP1.continuous_fderiv (by simp)).comp cx
  have cA2 : Continuous fun p : ℝ × Cfg N =>
      fderiv ℝ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) p.2 :=
    (hA1.continuous_fderiv (by simp)).comp cx
  have cA1 : Continuous fun p : ℝ × Cfg N =>
      fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) p.2 :=
    (hA.continuous_fderiv (by simp)).comp cx
  have cA0 : Continuous fun p : ℝ × Cfg N => empSmoothField ψ a N p.2 (p.2 i) := hA.continuous.comp cx
  have cE : Continuous fun p : ℝ × Cfg N => E p.1 (p.2 i) := hEc.comp cpair
  have cDE : Continuous fun p : ℝ × Cfg N => DE p.1 (p.2 i) := hDEc.comp cpair
  have cD2E : Continuous fun p : ℝ × Cfg N => D2E p.1 (p.2 i) := hD2Ec.comp cpair
  have cb : Continuous fun p : ℝ × Cfg N => (b p.1)⁻¹ :=
    (hb.comp continuous_fst).inv₀ fun p => (hbpos p.1).ne'
  have cu : Continuous fun p : ℝ × Cfg N =>
      (b p.1)⁻¹ • (empSmoothField ψ a N p.2 (p.2 i) - E p.1 (p.2 i)) := cb.smul (cA0.sub cE)
  have cDc : Continuous fun p : ℝ × Cfg N => fderiv ℝ (clip ξ 1)
      ((b p.1)⁻¹ • (empSmoothField ψ a N p.2 (p.2 i) - E p.1 (p.2 i))) :=
    (hc.continuous_fderiv (by simp)).comp cu
  have cD2c : Continuous fun p : ℝ × Cfg N => fderiv ℝ (fderiv ℝ (clip ξ 1))
      ((b p.1)⁻¹ • (empSmoothField ψ a N p.2 (p.2 i) - E p.1 (p.2 i))) :=
    (hc1.continuous_fderiv (by simp)).comp cu
  refine continuous_clm_apply.2 fun k => ?_
  simp only [uncurry, zetaQ1, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_apply,
    projL, ContinuousLinearMap.proj_apply]
  have t1 := (cP2.clm_apply (continuous_const (y := k))).clm_apply (continuous_const (y := y))
  have t2 := (cD2E.clm_apply (continuous_const (y := k i))).clm_apply (continuous_const (y := y i))
  have tR := (cA1.clm_apply (continuous_const (y := y))).sub
    (cDE.clm_apply (continuous_const (y := y i)))
  have tdu := cb.smul ((cA1.clm_apply (continuous_const (y := k))).sub
    (cDE.clm_apply (continuous_const (y := k i))))
  have t3 := cDc.clm_apply (((cA2.clm_apply (continuous_const (y := k))).clm_apply
    (continuous_const (y := y))).sub t2)
  have t4 := (cD2c.clm_apply tdu).clm_apply tR
  exact (t1.add t2).add (t3.add t4)


theorem norm_proj_apply_le (N : ℕ) (i : Fin N) (k : Cfg N) : ‖projL N i k‖ ≤ ‖k‖ :=
  norm_le_pi_norm k i

/-- **Second-derivative bound** for the evaluated rows: with `‖D²P_i‖ ≤ BP₂`, `‖DA_i‖ ≤ BA₁`,
`‖D²A_i‖ ≤ BA₂`, `‖DE‖ ≤ BE₁`, `‖D²E‖ ≤ BE₂`, `|D c₁| ≤ Cc₁`, `|D²c₁| ≤ Cc₂` and `b(t) ≥ β₀`. -/
theorem norm_zetaQ1_le {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} {N : ℕ} (i : Fin N) (y : Cfg N) (t : ℝ)
    (x : Cfg N) {BP₂ BA₁ BA₂ BE₁ BE₂ Cc₁ Cc₂ β₀ : ℝ} (hβ : 0 < β₀) (hbt : β₀ ≤ b t)
    (hP2 : ‖fderiv ℝ (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i) x‖ ≤ BP₂)
    (hA1 : ‖fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x‖ ≤ BA₁)
    (hA2 : ‖fderiv ℝ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) x‖ ≤ BA₂)
    (hDE : ‖DE t (x i)‖ ≤ BE₁) (hD2E : ‖D2E t (x i)‖ ≤ BE₂)
    (hc1 : ‖fderiv ℝ (clip ξ 1) ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))‖ ≤ Cc₁)
    (hc2 : ‖fderiv ℝ (fderiv ℝ (clip ξ 1))
      ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))‖ ≤ Cc₂) :
    ‖zetaQ1 ψ ξ ζ a b E DE D2E N i y t x‖ ≤
      (BP₂ + BE₂ + Cc₁ * (BA₂ + BE₂) + Cc₂ * β₀⁻¹ * (BA₁ + BE₁) * (BA₁ + BE₁)) * ‖y‖ := by
  have hBA₁ : 0 ≤ BA₁ :=
    (norm_nonneg (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x)).trans hA1
  have hBE₁ : 0 ≤ BE₁ := (norm_nonneg (DE t (x i))).trans hDE
  have hBP₂ : 0 ≤ BP₂ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i) x)).trans hP2
  have hBA₂ : 0 ≤ BA₂ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) x)).trans hA2
  have hBE₂ : 0 ≤ BE₂ := (norm_nonneg (D2E t (x i))).trans hD2E
  have hCc₁ : 0 ≤ Cc₁ :=
    (norm_nonneg (fderiv ℝ (clip ξ 1) ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i))))).trans hc1
  have hCc₂ : 0 ≤ Cc₂ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ (clip ξ 1))
      ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i))))).trans hc2
  have hbinv : (b t)⁻¹ ≤ β₀⁻¹ := inv_anti₀ hβ hbt
  have hbinv0 : 0 ≤ (b t)⁻¹ := (inv_pos.2 (hβ.trans_le hbt)).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
  have hky := norm_nonneg k
  have hyy := norm_nonneg y
  have a1 : ‖(fderiv ℝ (fderiv ℝ fun z : Cfg N => zetaPairForce ψ ζ a N z i) x k) y‖ ≤
      BP₂ * ‖k‖ * ‖y‖ := by
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP2 hky) hyy
  have a2 : ‖(D2E t (x i)) (k i) (y i)‖ ≤ BE₂ * ‖k‖ * ‖y‖ := by
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    exact mul_le_mul (mul_le_mul hD2E (norm_le_pi_norm k i) (norm_nonneg _) hBE₂)
      (norm_le_pi_norm y i) (norm_nonneg _) (by positivity)
  have a3 : ‖(fderiv ℝ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) x k) y‖ ≤
      BA₂ * ‖k‖ * ‖y‖ := by
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA2 hky) hyy
  have hDEk : ‖DE t (x i) (k i)‖ ≤ BE₁ * ‖k‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul hDE (norm_le_pi_norm k i) (norm_nonneg _) hBE₁
  have hDEy : ‖DE t (x i) (y i)‖ ≤ BE₁ * ‖y‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul hDE (norm_le_pi_norm y i) (norm_nonneg _) hBE₁
  have hAk : ‖fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x k‖ ≤ BA₁ * ‖k‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA1 hky)
  have hAy : ‖fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x y‖ ≤ BA₁ * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA1 hyy)
  have hdu : ‖(b t)⁻¹ • (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x k -
      DE t (x i) (k i))‖ ≤ β₀⁻¹ * ((BA₁ + BE₁) * ‖k‖) := by
    rw [norm_smul, Real.norm_of_nonneg hbinv0]
    refine mul_le_mul hbinv ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    nlinarith
  have hR : ‖fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x y - DE t (x i) (y i)‖ ≤
      (BA₁ + BE₁) * ‖y‖ := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  simp only [zetaQ1, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply, projL, ContinuousLinearMap.proj_apply]
  have h3 : ‖fderiv ℝ (clip ξ 1) ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))
      ((fderiv ℝ (fderiv ℝ fun z : Cfg N => empSmoothField ψ a N z (z i)) x k) y -
        (D2E t (x i) (k i)) (y i))‖ ≤ Cc₁ * ((BA₂ + BE₂) * ‖k‖ * ‖y‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul hc1 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hCc₁
    nlinarith
  have h4 : ‖fderiv ℝ (fderiv ℝ (clip ξ 1)) ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))
      ((b t)⁻¹ • (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x k -
        DE t (x i) (k i)))
      (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x y - DE t (x i) (y i))‖ ≤
      Cc₂ * (β₀⁻¹ * ((BA₁ + BE₁) * ‖k‖)) * ((BA₁ + BE₁) * ‖y‖) := by
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    exact mul_le_mul (mul_le_mul hc2 hdu (norm_nonneg _) hCc₂) hR (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2))
    ((norm_add_le _ _).trans (add_le_add h3 h4))).trans ?_
  nlinarith [mul_nonneg hky hyy]


/-- **`C²` of the ζ/j-regularized auxiliary force in `x`** (task 6b / `ZetaForceC2`): for a `C¹`
prescribed field `E` (e.g. `E_j`) whose derivative `DE` is itself differentiable with jointly
continuous derivative `D2E` and global bounds `‖DE‖ ≤ BE₁`, `‖D²E‖ ≤ BE₂`, the derivative
`x ↦ zetaAuxForceDeriv t x` of the force is differentiable with jointly continuous derivative
`D2F`, and on `t ∈ [0, T]` the first and second derivatives are bounded uniformly in `x`. -/
theorem exists_zetaAuxForce_C2 (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hE : IsC1SpaceField E DE)
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x) (hD2Ec : Continuous (uncurry D2E))
    {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁) (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) (N : ℕ)
    (T : ℝ) :
    ∃ (D2F : ℝ → Cfg N → Cfg N →L[ℝ] (Cfg N →L[ℝ] Cfg N)) (B₁ B₂ : ℝ),
      (∀ t x, HasFDerivAt (zetaAuxForceDeriv ψ ξ ζ a b E DE N t) (D2F t x) x) ∧
      Continuous (uncurry D2F) ∧
      (∀ t ∈ Icc 0 T, ∀ x, ‖zetaAuxForceDeriv ψ ξ ζ a b E DE N t x‖ ≤ B₁) ∧
      (∀ t ∈ Icc 0 T, ∀ x, ‖D2F t x‖ ≤ B₂) := by
  obtain ⟨BA₁, BA₂, BP₂, hbd⟩ := exists_bound_derivs_zeta hψ hζ ha N
  obtain ⟨Cc₁, Cc₂, hcb⟩ := exists_bound_fderiv_clip_one hξ
  obtain ⟨β₀, hβ₀, hβ₀b⟩ := (isCompact_Icc (a := 0) (b := T)).exists_forall_le' hb.continuousOn
    (a := 0) (fun t _ => hbpos t)
  have hEd : ∀ t x, HasFDerivAt (E t) (DE t x) x := hE.hasFDerivAt
  have hQ : ∀ i y t x, HasFDerivAt (fun x => zetaAuxForceDerivI ψ ξ ζ a b E DE N t x i y)
      (zetaQ1 ψ ξ ζ a b E DE D2E N i y t x) x := fun i y t x =>
    hasFDerivAt_zetaQ hψ hξ hζ ha hEd hE2 N i y t x
  have hQc : ∀ i y, Continuous (uncurry (zetaQ1 ψ ξ ζ a b E DE D2E N i y)) := fun i y =>
    continuous_zetaQ1 hψ hξ hζ ha hb hbpos hE.continuous hE.continuous_deriv hD2Ec N i y
  -- `C¹` of `x ↦ zetaAuxForceDeriv t x`
  have hC1 : ∀ t, ContDiff ℝ 1 (zetaAuxForceDeriv ψ ξ ζ a b E DE N t) := by
    intro t
    rw [contDiff_clm_apply_iff]
    intro y
    refine contDiff_pi.2 fun i => ?_
    show ContDiff ℝ 1 (fun x => zetaAuxForceDerivI ψ ξ ζ a b E DE N t x i y)
    rw [contDiff_one_iff_fderiv]
    have hf : fderiv ℝ (fun x => zetaAuxForceDerivI ψ ξ ζ a b E DE N t x i y) =
        fun x => zetaQ1 ψ ξ ζ a b E DE D2E N i y t x := funext fun x => (hQ i y t x).fderiv
    refine ⟨fun x => (hQ i y t x).differentiableAt, ?_⟩
    rw [hf]
    exact Continuous.uncurry_left t (hQc i y)
  have hD : ∀ t x, HasFDerivAt (zetaAuxForceDeriv ψ ξ ζ a b E DE N t)
      (fderiv ℝ (zetaAuxForceDeriv ψ ξ ζ a b E DE N t) x) x := fun t x =>
    ((hC1 t).differentiable one_ne_zero x).hasFDerivAt
  have hrel : ∀ t x i y k, fderiv ℝ (zetaAuxForceDeriv ψ ξ ζ a b E DE N t) x k y i =
      zetaQ1 ψ ξ ζ a b E DE D2E N i y t x k := by
    intro t x i y k
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) i).comp
      (ContinuousLinearMap.apply ℝ (Cfg N) y)).hasFDerivAt.comp x (hD t x)
    have h2 := (hQ i y t x).unique h1
    have := congrArg (fun L => L k) h2
    simpa using this.symm
  -- first-derivative bound via the Lipschitz constant of the drift
  obtain ⟨CL, hCL⟩ := exists_lipschitzWith_zetaAuxDrift hψ hξ hζ ha N
  have hBE₁0 : 0 ≤ BE₁ := (norm_nonneg (DE 0 0)).trans (hBE₁ 0 0)
  have hEL : ∀ t, LipschitzWith (Real.toNNReal BE₁) (E t) := fun t =>
    lipschitzWith_of_hasFDerivAt_bound (hEd t) (hBE₁ t)
  have hFL : ∀ t, LipschitzWith (CL (Real.toNNReal BE₁))
      (fun x : Cfg N => fun i => zetaAuxForce ψ ξ ζ a b E N t x i) := by
    intro t
    have h := hCL b E t (Real.toNNReal BE₁) (hbpos t) (hEL t)
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have h1 := h.dist_le_mul ((x, 0) : PS N) (x', 0)
    have h2 : dist (zetaAuxForceVec ψ ξ ζ a b E N t x) (zetaAuxForceVec ψ ξ ζ a b E N t x') ≤
        dist (zetaAuxDrift ψ ξ ζ a b E N t (x, 0)) (zetaAuxDrift ψ ξ ζ a b E N t (x', 0)) := by
      unfold zetaAuxDrift zetaAuxForceVec
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have h3 : dist ((x, 0) : PS N) (x', 0) = dist x x' := by simp [Prod.dist_eq]
    rw [h3] at h1
    exact h2.trans h1
  refine ⟨fun t x => fderiv ℝ (zetaAuxForceDeriv ψ ξ ζ a b E DE N t) x,
    CL (Real.toNNReal BE₁),
    max 0 (BP₂ + BE₂ + Cc₁ * (BA₂ + BE₂) + Cc₂ * β₀⁻¹ * (BA₁ + BE₁) * (BA₁ + BE₁)),
    hD, ?_, fun t _ x => ?_, fun t ht x => ?_⟩
  · refine continuous_clm_apply.2 fun k => continuous_clm_apply.2 fun y =>
      continuous_pi fun i => ?_
    have : (fun p : ℝ × Cfg N => fderiv ℝ (zetaAuxForceDeriv ψ ξ ζ a b E DE N p.1) p.2 k y i) =
        fun p => zetaQ1 ψ ξ ζ a b E DE D2E N i y p.1 p.2 k := funext fun p => hrel p.1 p.2 i y k
    simp only [uncurry]
    rw [this]
    exact (hQc i y).clm_apply continuous_const
  · have := norm_fderiv_le_of_lipschitz ℝ (hFL t) (x₀ := x)
    rwa [(hasFDerivAt_zetaAuxForce hψ hξ hζ ha hbpos hE N t x).fderiv] at this
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun k => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have hmax : 0 ≤ max 0 (BP₂ + BE₂ + Cc₁ * (BA₂ + BE₂) + Cc₂ * β₀⁻¹ * (BA₁ + BE₁) * (BA₁ + BE₁)) :=
      le_max_left _ _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hr := hrel t x i y k
    rw [show (fderiv ℝ (zetaAuxForceDeriv ψ ξ ζ a b E DE N t) x k) y i =
      zetaQ1 ψ ξ ζ a b E DE D2E N i y t x k from hr]
    obtain ⟨hA1, hA2, hP2⟩ := hbd i x
    have hq := norm_zetaQ1_le (ψ := ψ) (ξ := ξ) (ζ := ζ) (a := a) (b := b) (E := E) (DE := DE)
      (D2E := D2E) i y t x hβ₀ (hβ₀b t ht) hP2 hA1 hA2 (hBE₁ t (x i)) (hBE₂ t (x i))
      (hcb _).1 (hcb _).2
    have hk := (zetaQ1 ψ ξ ζ a b E DE D2E N i y t x).le_opNorm k
    have hy := norm_nonneg y
    have hk0 := norm_nonneg k
    have hmy : (BP₂ + BE₂ + Cc₁ * (BA₂ + BE₂) + Cc₂ * β₀⁻¹ * (BA₁ + BE₁) * (BA₁ + BE₁)) * ‖y‖ ≤
        max 0 (BP₂ + BE₂ + Cc₁ * (BA₂ + BE₂) + Cc₂ * β₀⁻¹ * (BA₁ + BE₁) * (BA₁ + BE₁)) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hy
    calc ‖zetaQ1 ψ ξ ζ a b E DE D2E N i y t x k‖
        ≤ ‖zetaQ1 ψ ξ ζ a b E DE D2E N i y t x‖ * ‖k‖ := hk
      _ ≤ (max 0 (BP₂ + BE₂ + Cc₁ * (BA₂ + BE₂) + Cc₂ * β₀⁻¹ * (BA₁ + BE₁) * (BA₁ + BE₁)) *
            ‖y‖) * ‖k‖ := mul_le_mul_of_nonneg_right (hq.trans hmy) hk0
      _ = _ := by ring

end TerminalFieldCoulomb.Hierarchy
