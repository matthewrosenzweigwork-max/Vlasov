module

public import KineticRiesz.Impl.LaneA.LocalUniqFlow
public import KineticRiesz.Impl.LaneD.KinFlowQ
public import KineticRiesz.Impl.LaneD.CharWeight
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# A, L8 (lem:local uniqueness): characteristics of a kinetic field

For a flow `Y t w = w + ∫_0^t (V, κ F(X))` of the kinetic field `(x, v) ↦ (v, κ F_t(x))`:
- `two_time`: `Y r w = Y t w - ∫_r^t H(Y)`;
- `pos_formula`: `X_u = X_t - (t - u) V_t + ∫_u^t (σ - u) κ F_σ(X_σ) dσ`;
- `weight_le`: `1 + ‖Y t w‖ ≤ (1 + τ)(1 + |κ| B τ)(1 + ‖Y u w‖)`;
- `w_bounds`: for `w(v) = X_{u,t}(x, v)` (position at time `u` of the characteristic through `(x, v)` at
  time `t`), the hypotheses of eq:regularavg: `‖Dw + τ I‖ ≤ K C³ τ²`, `‖D²w‖ ≤ 2 K C⁴ τ²`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

section Char

variable {κ : ℝ} {F : ℝ → Pos d → Pos d} {Y : ℝ → Phase d → Phase d}

theorem kin_cont (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2)) (w : Phase d) :
    Continuous (fun σ => (((Y σ w).2, κ • F σ (Y σ w).1) : Phase d)) := by
  have hY : Continuous (fun σ => Y σ w) := hYc.comp (continuous_id.prodMk continuous_const)
  exact (continuous_snd.comp hY).prodMk
    ((hFc.comp (continuous_id.prodMk (continuous_fst.comp hY))).const_smul κ)

theorem two_time (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (w : Phase d) (r t : ℝ) :
    Y r w = Y t w - ∫ σ in r..t, (((Y σ w).2, κ • F σ (Y σ w).1) : Phase d) := by
  have hi := fun p q : ℝ => (kin_cont (κ := κ) hFc hYc w).intervalIntegrable (μ := volume) p q
  rw [hYeq r w, hYeq t w, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r t)]
  abel

theorem pos_formula (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (w : Phase d) (u t : ℝ) :
    (Y u w).1 = (Y t w).1 - (t - u) • (Y t w).2 +
      ∫ σ in u..t, (σ - u) • (κ • F σ (Y σ w).1) := by
  have hk := kin_cont (κ := κ) hFc hYc w
  have hi := fun p q : ℝ => hk.intervalIntegrable (μ := volume) p q
  have hY : Continuous (fun σ => Y σ w) := hYc.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous (fun σ => κ • F σ (Y σ w).1) :=
    (hFc.comp (continuous_id.prodMk (continuous_fst.comp hY))).const_smul κ
  have hfst : ∀ r, (Y r w).1 = (Y t w).1 - ∫ σ in r..t, (Y σ w).2 := fun r => by
    have h := congrArg (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (two_time hFc hYc hYeq w r t)
    rw [map_sub, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi r t)] at h
    simpa using h
  have hsnd : ∀ r, (Y r w).2 = (Y t w).2 - ∫ σ in r..t, κ • F σ (Y σ w).1 := fun r => by
    have h := congrArg (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (two_time hFc hYc hYeq w r t)
    rw [map_sub, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi r t)] at h
    simpa using h
  have htail : Continuous (fun r => ∫ σ in r..t, κ • F σ (Y σ w).1) :=
    continuous_iff_continuousAt.2 fun r =>
      (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).continuousAt
  have hV : ∫ σ in u..t, (Y σ w).2 =
      (t - u) • (Y t w).2 - ∫ σ in u..t, (σ - u) • (κ • F σ (Y σ w).1) := by
    rw [intervalIntegral.integral_congr (g := fun σ => (Y t w).2 - ∫ ρ in σ..t, κ • F ρ (Y ρ w).1)
      (fun σ _ => hsnd σ),
      intervalIntegral.integral_sub intervalIntegrable_const (htail.intervalIntegrable _ _),
      intervalIntegral.integral_const, KineticRiesz.Impl.LaneD.KinFlowQ.integral_tail_swap hg]
  rw [hfst u, hV]
  abel

theorem weight_le (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    {B0 : ℝ} (hB0 : ∀ t x, ‖F t x‖ ≤ B0) (w : Phase d) {u t : ℝ} (hut : u ≤ t) :
    1 + ‖Y t w‖ ≤ (1 + (t - u)) * (1 + |κ| * B0 * (t - u)) * (1 + ‖Y u w‖) := by
  have hY : Continuous (fun σ => Y σ w) := hYc.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous (fun σ => κ • F σ (Y σ w).1) :=
    (hFc.comp (continuous_id.prodMk (continuous_fst.comp hY))).const_smul κ
  have h := KineticRiesz.Impl.LaneD.CharWeight.one_add_norm_le (Z := fun σ => Y σ w)
    (w := fun σ => κ • F σ (Y σ w).1) (u := u) (t := t) (a := |κ| * B0) (z := Y t w) hY hg
    (fun σ _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB0 _ _) (abs_nonneg _))
    (fun r _ => two_time hFc hYc hYeq w r t) (r := u) (s := t) ⟨le_rfl, hut⟩ ⟨hut, le_rfl⟩
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - u)] at h

end Char

section WBounds

/-- Derivative bounds of `y ↦ κ • F y.1` from those of `F`. -/
theorem norm_iteratedFDeriv_kinG {F : Pos d → Pos d} (hF : ContDiff ℝ ∞ F) (κ : ℝ) (j : ℕ)
    (y : Phase d) :
    ‖iteratedFDeriv ℝ j (fun y : Phase d => κ • F y.1) y‖ ≤ |κ| * ‖iteratedFDeriv ℝ j F y.1‖ := by
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set π := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have hc : ContDiff ℝ ∞ (fun y : Phase d => F (π y)) := hF.comp π.contDiff
  show ‖iteratedFDeriv ℝ j (fun y : Phase d => κ • F (π y)) y‖ ≤ |κ| * ‖iteratedFDeriv ℝ j F (π y)‖
  rw [iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le hj), norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [show (fun y : Phase d => F (π y)) = F ∘ π from rfl, π.iteratedFDeriv_comp_right hF y hj]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖π‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg π) (ContinuousLinearMap.norm_fst_le ℝ _ _)
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (le_of_eq (mul_one _))

/-- Derivative bounds of `v ↦ g (x, v)` from those of `g`. -/
theorem norm_iteratedFDeriv_slice_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Phase d → E} (hg : ContDiff ℝ ∞ g) (x : Pos d) (j : ℕ) (v : Pos d) :
    ‖iteratedFDeriv ℝ j (fun v : Pos d => g (x, v)) v‖ ≤ ‖iteratedFDeriv ℝ j g (x, v)‖ := by
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set ι := ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  have e : (fun v : Pos d => g (x, v)) = (fun y => g (((x, 0) : Phase d) + y)) ∘ ι := by
    funext v; simp [ι]
  have hg' : ContDiff ℝ ∞ (fun y => g (((x, 0) : Phase d) + y)) :=
    hg.comp (contDiff_const.add contDiff_id)
  rw [e, ι.iteratedFDeriv_comp_right hg' v hj, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖ι‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg ι) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)
  have hxv : ((x, 0) : Phase d) + ι v = (x, v) := by simp [ι]
  rw [hxv]
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (le_of_eq (mul_one _))

/-- The eq:regularavg hypotheses for `w(v) = X_{u,t}(x, v)`. -/
theorem w_bounds {κ : ℝ} {F : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d} (hF : IsJC F)
    (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) {BF C u t : ℝ} (hut : u ≤ t) (hC : 1 ≤ C)
    (hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (F σ) x‖ ≤ BF)
    (hYb : ∀ σ ∈ Icc u t, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C)
    (hYib : ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C) (x : Pos d) :
    ContDiff ℝ 2 (fun v => (Y u (Yi t (x, v))).1) ∧ ∀ v,
      ‖fderiv ℝ (fun v => (Y u (Yi t (x, v))).1) v + (t - u) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤
        |κ| * BF * C ^ 2 * (t - u) ^ 2 * C ∧
      ‖iteratedFDeriv ℝ 2 (fun v => (Y u (Yi t (x, v))).1) v‖ ≤
        2 * (|κ| * BF * C ^ 2 * (t - u) ^ 2) * C ^ 2 := by
  have hBF : 0 ≤ BF := (norm_nonneg _).trans (hFb 0 0 0 (by norm_num))
  set G : ℝ → Phase d → Pos d := fun σ y => κ • F σ y.1 with hGdef
  have hG : IsJC G := isJC_clm_comp (κ • ContinuousLinearMap.id ℝ (Pos d))
    (isJC_comp_clm (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) hF)
  have hGb : ∀ σ ∈ Icc u t, ∀ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (G σ) y‖ ≤ |κ| * BF :=
    fun σ _ y j hj => (norm_iteratedFDeriv_kinG (hF.1 σ) κ j y).trans
      (mul_le_mul_of_nonneg_left (hFb σ y.1 j hj) (abs_nonneg _))
  obtain ⟨hΨc, hΨb⟩ := compInt hG hYJ hut (mul_nonneg (abs_nonneg _) hBF) hC hGb hYb
  set Ψ : Phase d → Pos d := fun z => ∫ σ in u..t, (σ - u) • G σ (Y σ z) with hΨdef
  set ψ : Pos d → Phase d := fun v => Yi t (x, v) with hψdef
  set m := |κ| * BF * C ^ 2 * (t - u) ^ 2 with hm
  have hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2) := hF.continuous
  have hwe : (fun v => (Y u (Yi t (x, v))).1) = fun v => (x - (t - u) • v) + (Ψ ∘ ψ) v := by
    funext v
    rw [pos_formula hFc hYJ.continuous hYeq (Yi t (x, v)) u t, hinv]
    rfl
  have hψc : ContDiff ℝ ∞ ψ := (hYi t).comp (contDiff_const.prodMk contDiff_id)
  have hψb : ∀ v, ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i ψ v‖ ≤ C ^ i := fun v i h1 h2 =>
    (norm_iteratedFDeriv_slice_le (hYi t) x i v).trans ((hYib _ i h1 h2).trans
      (le_self_pow₀ hC (by omega)))
  have hcomp : ∀ n ≤ 2, ∀ v, ‖iteratedFDeriv ℝ n (Ψ ∘ ψ) v‖ ≤ n.factorial * m * C ^ n :=
    fun n hn v => norm_iteratedFDeriv_comp_le hΨc (hψc.of_le (by simp))
      (by exact_mod_cast hn) v (fun i hi => hΨb (ψ v) i (hi.trans hn))
      (fun i h1 h2 => hψb v i h1 (h2.trans hn))
  have hlin : ∀ v, HasFDerivAt (fun v : Pos d => x - (t - u) • v)
      (-((t - u) • ContinuousLinearMap.id ℝ (Pos d))) v := fun v => by
    simpa using ((hasFDerivAt_id v).const_smul (t - u)).const_sub x
  have hPd : Differentiable ℝ (Ψ ∘ ψ) :=
    (hΨc.comp (hψc.of_le (by simp))).differentiable (by norm_num)
  have hfd : fderiv ℝ (fun v => (Y u (Yi t (x, v))).1) =
      fun v => -((t - u) • ContinuousLinearMap.id ℝ (Pos d)) + fderiv ℝ (Ψ ∘ ψ) v := by
    rw [hwe]; funext v; exact ((hlin v).add (hPd v).hasFDerivAt).fderiv
  refine ⟨?_, fun v => ⟨?_, ?_⟩⟩
  · exact (contDiff_fst.comp ((hYJ.1 u).comp hψc)).of_le (by simp)
  · rw [hfd, neg_add_cancel_comm, ← norm_iteratedFDeriv_one]
    have := hcomp 1 (by norm_num) v
    simpa using this
  · rw [norm_iteratedFDeriv_two, hfd]
    have e : fderiv ℝ (fun v => -((t - u) • ContinuousLinearMap.id ℝ (Pos d)) +
        fderiv ℝ (Ψ ∘ ψ) v) v = fderiv ℝ (fderiv ℝ (Ψ ∘ ψ)) v := fderiv_const_add _
    rw [e, ← norm_iteratedFDeriv_two]
    have := hcomp 2 (by norm_num) v
    simpa [mul_comm, mul_assoc, mul_left_comm] using this

end WBounds

end KineticRiesz.LaneA.LocalUniq
