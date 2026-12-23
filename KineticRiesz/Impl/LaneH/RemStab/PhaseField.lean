module

public import KineticRiesz.Impl.LaneH.RemStab.FieldTime
public import KineticRiesz.Impl.LaneH.RemStab.GlobalODE
public import KineticRiesz.Impl.LaneH.RemStab.Gronwall
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol

/-! # Lane H checked helper: rem:stability RS9 support (the characteristic field of a perturbed solution)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: RS9 (`rem_stability_cutoff_support`).
* `perturbed_of_smooth`: a solution of lem:local's class is a perturbed solution with zero external field.
* `phaseField_lipschitz`, `perturbed_phaseField`: `z ↦ (v, κ F[f_t](x) + H_t(x))` is Lipschitz uniformly in `t ∈ [a,b]`
  and continuous in `t`, when `H` is (RS3b-i supplies the self-field).
* `cutoff_smul_lipschitz`: for a compactly supported smooth cutoff `χ` with `tsupport χ ⊆ U` (`U` open), `χ • g` is
  Lipschitz with a constant linear in the bounds of `g` and `Dg` on `U` (rem:stability v3, `hχc`).
* `flow_bdd`: a flow of a uniformly Lipschitz field maps bounded sets to bounded sets on `[a,b]`
  (via RS1 `traj_dist_le`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Filter Topology Metric KineticRiesz
open scoped NNReal

variable {d : ℕ}

theorem perturbed_of_smooth {s κ : ℝ} {f₀ : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) : IsPerturbedRieszSol s κ (fun _ _ => 0) f₀ a b f := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  exact
    { smooth_space := fun t ht => by
        have := hf'.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (s := univ) (fun x _ => ⟨ht, mem_univ x⟩)
        exact contDiffOn_univ.1 this
      continuous := hf'.smooth.continuousOn
      initial := hf'.initial
      decay := hf'.decay
      density_integrable := hf'.density_integrable
      force_integrable := hf'.force_integrable
      equation := hf'.equation }

theorem phaseField_lipschitz {R H : Pos d → Pos d} {KR KH : ℝ≥0} (κ : ℝ) (hR : LipschitzWith KR R)
    (hH : LipschitzWith KH H) :
    LipschitzWith (1 + ‖κ‖₊ * KR + KH) (fun z : Phase d => (z.2, κ • R z.1 + H z.1)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hz1 : dist z.1 w.1 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hz2 : dist z.2 w.2 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hd : 0 ≤ dist z w := dist_nonneg
  have hRd := hR.dist_le_mul z.1 w.1
  have hHd := hH.dist_le_mul z.1 w.1
  have e : dist (κ • R z.1 + H z.1) (κ • R w.1 + H w.1) ≤
      ‖κ‖ * (KR * dist z.1 w.1) + KH * dist z.1 w.1 := by
    calc _ ≤ dist (κ • R z.1) (κ • R w.1) + dist (H z.1) (H w.1) := dist_add_add_le _ _ _ _
      _ ≤ _ := by
        rw [dist_smul₀]
        exact add_le_add (mul_le_mul_of_nonneg_left hRd (norm_nonneg _)) hHd
  rw [Prod.dist_eq]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, coe_nnnorm]
  have hK1 : 0 ≤ ‖κ‖ * KR := mul_nonneg (norm_nonneg _) KR.2
  have hK2 : (0 : ℝ) ≤ KH := KH.2
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg hK1 hd, mul_nonneg hK2 hd]
  · have h3 : ‖κ‖ * (KR * dist z.1 w.1) + KH * dist z.1 w.1 ≤ (‖κ‖ * KR + KH) * dist z w := by
      have := mul_le_mul_of_nonneg_left hz1 (add_nonneg hK1 hK2)
      nlinarith
    nlinarith

theorem perturbed_phaseField {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {G' : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ G' f₀ a b F) {H : ℝ → Pos d → Pos d} {KH : ℝ≥0}
    (hHL : ∀ t ∈ Icc a b, LipschitzWith KH (H t)) (hHc : ∀ x, ContinuousOn (H · x) (Icc a b)) :
    ∃ K : ℝ≥0, (∀ t ∈ Icc a b,
        LipschitzWith K (fun z : Phase d => (z.2, κ • rieszFieldSmooth s (F t) z.1 + H t z.1))) ∧
      ∀ z : Phase d,
        ContinuousOn (fun t => (z.2, κ • rieszFieldSmooth s (F t) z.1 + H t z.1)) (Icc a b) := by
  obtain ⟨B, hB⟩ := perturbed_field_bdd hs hF 1
  have hRL : ∀ t ∈ Icc a b, LipschitzWith B.toNNReal (rieszFieldSmooth s (F t)) := by
    intro t ht
    have hsm := KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth
      (φ := fun i : Icc a b => F i.1) hs (fun i => hF.smooth_space i.1 i.2)
      (perturbed_decay_subtype hF) ⟨t, ht⟩
    refine lipschitzWith_of_nnnorm_fderiv_le
      (hsm.differentiable (by simp)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← norm_iteratedFDeriv_one]
    exact (hB t ht x).trans (Real.le_coe_toNNReal B)
  refine ⟨1 + ‖κ‖₊ * B.toNNReal + KH, fun t ht => phaseField_lipschitz κ (hRL t ht) (hHL t ht),
    fun z => ?_⟩
  exact continuousOn_const.prodMk
    (((perturbed_field_continuousOn_time hs hF z.1).const_smul κ).add (hHc z.1))

/-- The cutoff product `χ • g` is Lipschitz (rem:stability v3: `χ` has compact support). -/
theorem cutoff_smul_lipschitz {U : Set (Pos d)} (hU : IsOpen U) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (g : Pos d → Pos d) (C0 C1 : ℝ), 0 ≤ C0 → 0 ≤ C1 →
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U → (∀ x ∈ U, ‖g x‖ ≤ C0) →
      (∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ C1) →
      LipschitzWith (A * C1 + B * C0).toNNReal (fun x => χ x • g x) := by
  have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨A, hA⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨B, hB⟩ := (hχ.continuous_fderiv h1).bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
  refine ⟨max A 0, max B 0, le_max_right _ _, le_max_right _ _,
    fun g C0 C1 hC0 hC1 hg hg0 hg1 => ?_⟩
  have hc : 0 ≤ max A 0 * C1 + max B 0 * C0 := by positivity
  have hD : ∀ x, ∃ D : Pos d →L[ℝ] Pos d, HasFDerivAt (fun x => χ x • g x) D x ∧
      ‖D‖ ≤ max A 0 * C1 + max B 0 * C0 := by
    intro x
    by_cases hx : x ∈ U
    · have hgd : DifferentiableAt ℝ g x :=
        ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt h1
      have hχd : DifferentiableAt ℝ χ x := hχ.differentiable h1 x
      refine ⟨_, hχd.hasFDerivAt.smul hgd.hasFDerivAt, ?_⟩
      calc _ ≤ ‖χ x • fderiv ℝ g x‖ + ‖(fderiv ℝ χ x).smulRight (g x)‖ := norm_add_le _ _
        _ ≤ max A 0 * C1 + max B 0 * C0 := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
          exact add_le_add
            (mul_le_mul ((hA x).trans (le_max_left _ _)) (hg1 x hx) (norm_nonneg _) (le_max_right _ _))
            (mul_le_mul ((hB x).trans (le_max_left _ _)) (hg0 x hx) (norm_nonneg _) (le_max_right _ _))
    · have hx' : x ∉ tsupport χ := fun h => hx (hχU h)
      have hev : (fun x => χ x • g x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
        simp only [Pi.zero_apply] at hy
        simp [hy]
      exact ⟨0, (hasFDerivAt_const 0 x).congr_of_eventuallyEq hev, by simpa using hc⟩
  choose D hD using hD
  refine lipschitzWith_of_nnnorm_fderiv_le (fun x => (hD x).1.differentiableAt) fun x => ?_
  rw [(hD x).1.fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hc]
  exact (hD x).2

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flow of a uniformly Lipschitz field maps bounded sets to bounded sets on `[a,b] ∋ 0`. -/
theorem flow_bdd {V : ℝ → E → E} {K : ℝ≥0} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hV : ∀ t ∈ Icc a b, LipschitzWith K (V t)) {Φ : ℝ → E → E}
    (hΦ : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z) (V t (Φ t z)) (Icc a b) t)
    (h0 : ∀ z, Φ 0 z = z) {S : Set E} (hS : Bornology.IsBounded S) :
    ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ z ∈ S, ‖Φ t z‖ ≤ B := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t => Φ t 0)
    (fun t ht => (hΦ 0 t ht).continuousWithinAt)
  refine ⟨M + R + K * R * (b - a) * Real.exp (K * (b - a)), fun t ht z hz => ?_⟩
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hzR
  have key := traj_dist_le (V := V) (W := fun u y => V u (y - z)) (K := K) (δ := K * R)
    (φ := fun u => Φ u z) (ψ := fun u => Φ u 0 + z) ha hb hV (hΦ z)
    (fun u hu => by simpa using (hΦ 0 u hu).add_const z)
    (fun u hu => by
      simp only [add_sub_cancel_right]
      have := (hV u hu).dist_le_mul (Φ u 0) (Φ u 0 + z)
      rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg] at this
      exact this.trans (mul_le_mul_of_nonneg_left hzR K.2))
    (by simp [h0]) t ht
  have hta : |t| ≤ b - a := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg := gronwallBound_zero_le K.2 (mul_nonneg K.2 hR0) (abs_nonneg t)
  have hba : 0 ≤ b - a := by linarith
  have hg2 : (K : ℝ) * R * |t| * Real.exp (K * |t|) ≤ K * R * (b - a) * Real.exp (K * (b - a)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hta (mul_nonneg K.2 hR0))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hta K.2)) (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg K.2 hR0) hba)
  have hψ : ‖Φ t 0 + z‖ ≤ M + R := (norm_add_le _ _).trans (add_le_add (hM t ht) hzR)
  have htri : ‖Φ t z‖ ≤ ‖Φ t 0 + z‖ + ‖(Φ t 0 + z) - Φ t z‖ := by
    have := norm_sub_le (Φ t 0 + z) ((Φ t 0 + z) - Φ t z)
    rwa [sub_sub_cancel] at this
  calc ‖Φ t z‖ ≤ ‖Φ t 0 + z‖ + ‖(Φ t 0 + z) - Φ t z‖ := htri
    _ ≤ (M + R) + K * R * (b - a) * Real.exp (K * (b - a)) :=
        add_le_add hψ ((key.trans hg).trans hg2)
    _ = _ := by ring

end Flow

end KineticRiesz.Impl.LaneH.RemStab
