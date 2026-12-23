module

public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneE.C4FlowLip
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSolExt

/-!
# th:main approximation chain, C4.2 node H2.boot B4 inputs: `C^{1,1}` field and `C¹` inverse flow of a smooth solution

For a smooth solution `f` on `[0,b]` (any `s` in the range of lem:local):
* `sol_field_bdd`: `‖D^j E[f_t]‖ ≤ C_j` uniformly in `t ∈ [0,b]` (LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth);
* `sol_field_c11`: `E[f_t]` is differentiable with `‖E‖, ‖DE‖ ≤ C` and `DE` `C`-Lipschitz, uniformly in `t`;
* `sol_second_diff`: the second difference bound `‖E(y+a+a') - E(y+a) - E(y+a') + E(y)‖ ≤ M‖a‖‖a'‖` (FlowC1.field_second),
  the `hM` input of C4Boot5.gap_slice_flow;
* `invFlow_contDiff`: every right inverse `Yi_a` of the characteristic flow `Φ_a` is `C¹` (FlowC1.flow_props applied to the
  two-sided flow `r ↦ Φ_r ∘ Yi_a`, which is the identity at `r = a` and `Yi_a` at `r = 0`);
* `norm_fderiv_invFlow_le`: `‖D Yi_a‖ ≤ e^{K a}` from the `e^{Ka}`-Lipschitz bound C4FlowLip.invflow_lip.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped NNReal

variable {d : ℕ}

/-- Uniform bounds on every derivative of the field of a smooth solution. -/
theorem sol_field_bdd {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ C := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i.1) z‖ ≤ C := by
    intro k L
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i.1 i.2 z k le_rfl⟩
  obtain ⟨B, hB⟩ := LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth (φ := fun i : Icc (0 : ℝ) b => f i.1) hs
    (fun i => LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth) hdec j
  exact ⟨B, fun t ht x => hB ⟨t, ht⟩ x⟩

/-- Smoothness of the field of a smooth solution at each time. -/
theorem sol_field_contDiff {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszFieldSmooth s (f t)) := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i.1) z‖ ≤ C := by
    intro k L
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i.1 i.2 z k le_rfl⟩
  exact LaneD.FieldPackage.contDiff_rieszFieldSmooth (φ := fun i : Icc (0 : ℝ) b => f i.1) hs
    (fun i => LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth) hdec ⟨t, ht⟩

/-- `C^{1,1}` bounds of the field of a smooth solution, uniformly in time. -/
theorem sol_field_c11 {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) b, Differentiable ℝ (rieszFieldSmooth s (f t)) ∧
      (∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ C) ∧ (∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ C) ∧
      ∀ x y, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x - fderiv ℝ (rieszFieldSmooth s (f t)) y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C0, hC0⟩ := sol_field_bdd hs hf 0
  obtain ⟨C1, hC1⟩ := sol_field_bdd hs hf 1
  obtain ⟨C2, hC2⟩ := sol_field_bdd hs hf 2
  refine ⟨max (max C0 C1) (max C2 0), le_max_of_le_right (le_max_right _ _), fun t ht => ?_⟩
  have hcd := sol_field_contDiff hs hf ht
  refine ⟨hcd.differentiable (by simp), fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · have := hC0 t ht x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_of_le_left (le_max_left _ _))
  · have := hC1 t ht x
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (le_max_of_le_left (le_max_right _ _))
  · have hd2 : Differentiable ℝ (fderiv ℝ (rieszFieldSmooth s (f t))) :=
      (hcd.fderiv_right (m := 1) (by simp)).differentiable (by simp)
    have hb : ∀ z ∈ (univ : Set (Pos d)), ‖fderiv ℝ (fderiv ℝ (rieszFieldSmooth s (f t))) z‖ ≤
        max (max C0 C1) (max C2 0) := fun z _ => by
      have h := hC2 t ht z
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_of_le_right (le_max_left _ _))
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd2 z) hb (mem_univ y) (mem_univ x)

/-- The second-difference bound of the field of a smooth solution (input `hM` of C4Boot5.gap_slice_flow). -/
theorem sol_second_diff {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (0 : ℝ) b, ∀ y a a' : Pos d, ‖rieszFieldSmooth s (f r) (y + a + a') -
      rieszFieldSmooth s (f r) (y + a) - rieszFieldSmooth s (f r) (y + a') + rieszFieldSmooth s (f r) y‖ ≤
        M * ‖a‖ * ‖a'‖ := by
  obtain ⟨C, hC0, hC⟩ := sol_field_c11 hs hf
  refine ⟨C, hC0, fun r hr y a a' => ?_⟩
  exact LaneE.FlowC1.field_second (V := fun r => rieszFieldSmooth s (f r))
    (DV := fun r p => fderiv ℝ (rieszFieldSmooth s (f r)) p)
    (fun r hr p => ((hC r hr).1 p).hasFDerivAt) (fun r hr p q => (hC r hr).2.2.2 p q) hr y a a'

/-- Every right inverse of the characteristic flow of a smooth solution is `C¹` (backward characteristics). -/
theorem invFlow_contDiff {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) b) :
    ContDiff ℝ 1 (Yi a) := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  obtain ⟨C, hC0, hC⟩ := sol_field_c11 hs hf
  set V : ℝ → Phase d → Phase d := fun r p => (p.2, rieszFieldSmooth s (f r) p.1) with hVdef
  set DV : ℝ → Phase d → Phase d →L[ℝ] Phase d := fun r p =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      ((fderiv ℝ (rieszFieldSmooth s (f r)) p.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) with hDVdef
  have hL : 0 ≤ max 1 C := le_max_of_le_left zero_le_one
  have hV : ∀ r ∈ Icc (0 : ℝ) b, ∀ p, HasFDerivAt (V r) (DV r p) p := fun r hr p =>
    LaneE.charField_hasFDerivAt (hC r hr).1 p
  have hDV : ∀ r ∈ Icc (0 : ℝ) b, ∀ p, ‖DV r p‖ ≤ max 1 C := fun r hr p =>
    LaneE.charField_deriv_norm _ ((hC r hr).2.2.1 p.1)
  have hDVl : ∀ r ∈ Icc (0 : ℝ) b, ∀ p q, ‖DV r p - DV r q‖ ≤ C * ‖p - q‖ := by
    intro r hr p q
    refine (LaneE.charField_deriv_sub _ _).trans ?_
    refine ((hC r hr).2.2.2 p.1 q.1).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    simpa using norm_fst_le (p - q)
  have hV0 : ∀ r ∈ Icc (0 : ℝ) b, ‖V r 0‖ ≤ C := fun r hr => by
    simp only [hVdef, Prod.snd_zero, Prod.fst_zero, Prod.norm_def, norm_zero]
    exact max_le hC0 ((hC r hr).2.1 0)
  set Z : ℝ → Phase d → Phase d := fun r z => Φ r (Yi a z) with hZdef
  have hZd : ∀ z, ∀ r ∈ Icc (0 : ℝ) b, HasDerivWithinAt (fun r => Z r z) (V r (Z r z)) (Icc 0 b) r :=
    fun z r hr => by simpa only [hZdef, hVdef, one_smul, add_zero] using hΦ'.2 (Yi a z) r hr
  have hZ0 : ∀ z, Z a z = z := fun z => hYi a ha z
  obtain ⟨h1, -⟩ := LaneE.FlowC1.flow_props ha ⟨le_rfl, ha.1.trans ha.2⟩ hL hC0 hC0 hV hDV hDVl hV0 hZd hZ0
  have hZb : Z 0 = Yi a := funext fun z => hΦ'.1 (Yi a z)
  rwa [hZb] at h1

/-- `‖D Yi_a‖ ≤ e^{K a}` for a right inverse of a flow with a `K`-Lipschitz phase field. -/
theorem norm_fderiv_invFlow_le {s b : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) b, LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {Yi : ℝ → Phase d → Phase d} (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) b) (w : Phase d) : ‖fderiv ℝ (Yi a) w‖ ≤ Real.exp (K * a) := by
  have he : 0 ≤ Real.exp (K * a) := (Real.exp_pos _).le
  have hlip : LipschitzWith (Real.exp (K * a)).toNNReal (Yi a) :=
    LipschitzWith.of_dist_le_mul fun w w' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ he, mul_comm]
      exact invflow_lip hΦ hV hYi a ha w w'
  have := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := w)
  rwa [Real.coe_toNNReal _ he] at this

end KineticRiesz.Impl.LaneE.C4
