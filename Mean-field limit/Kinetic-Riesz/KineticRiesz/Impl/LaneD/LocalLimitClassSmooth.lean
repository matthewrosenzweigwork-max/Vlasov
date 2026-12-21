module

public import KineticRiesz.Impl.LaneD.LocalLimitClassOps
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# lem:local, node L5 (ε → 0), part F: joint smoothness from the time classes (lane F)

Source: proof of lem:local, l.9802-9804 ("... then differentiating it gives a smooth solution").

* `hasFDerivWithinAt_of_Dt`: a time derivative within `[a, b]` that is jointly continuous, together
  with state differentiability, gives the joint derivative within `[a, b] ×ˢ univ`
  (`(τ, w) ↦ τ ψ + D_z φ w`);
* `contDiffOn_of_TD`: `TD a b ∅ n φ` gives `C^n` on `[a, b] ×ˢ univ` (`a < b`);
* `contDiffOn_infty_of_TD`: all `n` give `C^∞`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology Metric
open KineticRiesz.LaneA.LocalFlow
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] {a b : ℝ}

omit [ProperSpace X] in
/-- Joint derivative from a continuous time derivative and the state derivative. -/
theorem hasFDerivWithinAt_of_Dt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ ψ : ℝ → X → F} (hD : Dt a b φ ψ) (hψ : Continuous (fun p : ℝ × X => ψ p.1 p.2))
    (hφ : ∀ t, Differentiable ℝ (φ t)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (z₀ : X) :
    HasFDerivWithinAt (fun p : ℝ × X => φ p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (ψ t₀ z₀) +
        (_root_.fderiv ℝ (φ t₀) z₀).comp (ContinuousLinearMap.snd ℝ ℝ X))
      (Icc a b ×ˢ univ) (t₀, z₀) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.1 (hψ.continuousAt (x := (t₀, z₀))) (ε / 2) hε2
  have hL := Asymptotics.isLittleO_iff.1 (hφ t₀ z₀).hasFDerivAt.isLittleO hε2
  obtain ⟨δ₂, hδ₂, hd⟩ := Metric.eventually_nhds_iff.1 hL
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₁ δ₂ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hδ₁ hδ₂
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hδ0)) ?_
  rintro ⟨t, z⟩ ⟨hp, hb⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hb
  obtain ⟨hbt, hbz⟩ := hb
  have ht : t ∈ Icc a b := hp.1
  set ψ₀ := ψ t₀ z₀
  -- the state part
  have hB : ‖φ t₀ z - φ t₀ z₀ - _root_.fderiv ℝ (φ t₀) z₀ (z - z₀)‖ ≤ ε / 2 * ‖z - z₀‖ :=
    hd (lt_of_lt_of_le hbz (by rw [hδ]; exact min_le_right _ _))
  -- the time part
  set s' : Set ℝ := Icc a b ∩ Ioo (t₀ - δ) (t₀ + δ)
  have hs' : Convex ℝ s' := (convex_Icc a b).inter (convex_Ioo _ _)
  have hmem : ∀ u, u ∈ Icc a b → dist u t₀ < δ → u ∈ s' := fun u hu hut => by
    rw [Real.dist_eq, abs_lt] at hut
    exact ⟨hu, by constructor <;> linarith⟩
  have hgd : ∀ u ∈ s', HasDerivWithinAt (fun u => φ u z - (u - t₀) • ψ₀)
      (ψ u z - (1 : ℝ) • ψ₀) s' u := fun u hu =>
    ((hD u hu.1 z).mono inter_subset_left).sub
      (((hasDerivAt_id u).sub_const t₀).smul_const ψ₀).hasDerivWithinAt
  have hgb : ∀ u ∈ s', ‖ψ u z - (1 : ℝ) • ψ₀‖ ≤ ε / 2 := fun u hu => by
    rw [one_smul, ← dist_eq_norm]
    refine (hc (x := (u, z)) ?_).le
    rw [Prod.dist_eq, max_lt_iff]
    have hu2 := hu.2
    refine ⟨?_, lt_of_lt_of_le hbz (by rw [hδ]; exact min_le_left _ _)⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left δ₁ δ₂, hu2.1, hu2.2]
  have hA := hs'.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb
    (hmem t₀ ht₀ (by simp [hδ0])) (hmem t ht hbt)
  simp only [sub_self, zero_smul, sub_zero] at hA
  -- combine
  have hnt : ‖t - t₀‖ ≤ ‖(t, z) - (t₀, z₀)‖ := by
    exact norm_fst_le ((t, z) - (t₀, z₀))
  have hnz : ‖z - z₀‖ ≤ ‖(t, z) - (t₀, z₀)‖ := by
    exact norm_snd_le ((t, z) - (t₀, z₀))
  have e : φ t z - φ t₀ z₀ - ((ContinuousLinearMap.fst ℝ ℝ X).smulRight ψ₀ +
      (_root_.fderiv ℝ (φ t₀) z₀).comp (ContinuousLinearMap.snd ℝ ℝ X)) ((t, z) - (t₀, z₀)) =
      (φ t z - (t - t₀) • ψ₀ - φ t₀ z) +
        (φ t₀ z - φ t₀ z₀ - _root_.fderiv ℝ (φ t₀) z₀ (z - z₀)) := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
      Function.comp_apply, Prod.fst_sub, Prod.snd_sub]
    abel
  simp only
  rw [e]
  calc _ ≤ ‖φ t z - (t - t₀) • ψ₀ - φ t₀ z‖ +
        ‖φ t₀ z - φ t₀ z₀ - _root_.fderiv ℝ (φ t₀) z₀ (z - z₀)‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖t - t₀‖ + ε / 2 * ‖z - z₀‖ := add_le_add hA hB
    _ ≤ ε / 2 * ‖(t, z) - (t₀, z₀)‖ + ε / 2 * ‖(t, z) - (t₀, z₀)‖ := by gcongr
    _ = ε * ‖(t, z) - (t₀, z₀)‖ := by ring

/-- `TD a b ∅ n φ` gives `C^n` on `[a, b] ×ˢ univ`. -/
theorem contDiffOn_of_TD (hab : a < b) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {φ : ℝ → X → F},
      TD a b (∅ : Set ℝ) n φ →
        ContDiffOn ℝ n (fun p : ℝ × X => φ p.1 p.2) (Icc a b ×ˢ univ) := by
  have hS : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set X)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  induction n with
  | zero =>
    intro F _ _ _ φ h
    exact contDiffOn_zero.2 h.isJC.continuous.continuousOn
  | succ n ih =>
    intro F _ _ _ φ h
    have hn := TD.of_succ h
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    let L₁ : F →L[ℝ] (ℝ × X →L[ℝ] F) :=
      ContinuousLinearMap.smulRightL ℝ (ℝ × X) F (ContinuousLinearMap.fst ℝ ℝ X)
    let L₂ : (X →L[ℝ] F) →L[ℝ] (ℝ × X →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ (ℝ × X) X F).flip (ContinuousLinearMap.snd ℝ ℝ X)
    have hder : ∀ p ∈ Icc a b ×ˢ (univ : Set X), HasFDerivWithinAt
        (fun p : ℝ × X => φ p.1 p.2)
        (L₁ (ψ p.1 p.2) + L₂ (_root_.fderiv ℝ (φ p.1) p.2)) (Icc a b ×ˢ univ) p := by
      rintro ⟨t₀, z₀⟩ hp
      exact hasFDerivWithinAt_of_Dt hψ hT.isJC.continuous
        (fun t => (h1.1 t).differentiable (by simp)) hp.1 z₀
    have hΛ : TD a b (∅ : Set ℝ) n
        (fun t z => L₁ (ψ t z) + L₂ (_root_.fderiv ℝ (φ t) z)) :=
      TD.add (hT.clm_left L₁) ((TD.fderiv hn).clm_left L₂)
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderivWithin hS).2
      ⟨fun p hp => (hder p hp).differentiableWithinAt, fun h => by simp at h, ?_⟩
    exact (ih hΛ).congr fun p hp => (hder p hp).fderivWithin (hS p hp)

theorem contDiffOn_infty_of_TD (hab : a < b) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {φ : ℝ → X → F} (h : ∀ n, TD a b (∅ : Set ℝ) n φ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X => φ p.1 p.2) (Icc a b ×ˢ univ) :=
  contDiffOn_infty.2 fun n => contDiffOn_of_TD hab n (h n)

end KineticRiesz.Impl.LaneD.LocalLimit
