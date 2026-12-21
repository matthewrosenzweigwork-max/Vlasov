module

public import KineticRiesz.Impl.LaneH.G4b.FrameExtField
public import KineticRiesz.Impl.LaneH.RemStab.FieldTime

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C3b (the clamped frame external field and the
`hGx`/`hGt`/`hGbd`/`hG` inputs of `hstab`; l.7735-7758)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: C4 (exit-time argument) in `idealMajorant_of_local_stab`
(interface 6a8a5e97), condition C3 of C's REVIEW_PRD42 (the field is defined for all times by clamping to `[0,T]`).
* `clampT`, `frameExt`: `Ext u y = ℓ V(ūℓ, ℓ(y + ℓ⁻¹c + ūp)) − F[frameScale ū](y)`, `ū = max 0 (min u T)`, with
  `V t = F[f t]` the field of the total solution.
* `frameExt_package`: the frame component is `IsPerturbedRieszSol s 1 Ext f₀ 0 T` (via `frameComp_perturbed`); every
  `Ext u` is `C^∞` on all of space (`hGx`); `u ↦ Ext u y` is continuous on `ℝ` (`hGt`); every spatial derivative is
  bounded uniformly in `u ∈ ℝ` and `y` (`hGbd`).
* `frameExt_eq_extField`: on `[0,T]`, `Ext u y = extField s (ℓ⁻¹-dilated components) j (y + ℓ⁻¹c + up)`, given the
  summation `f t = (1/L) Σ comp_k t` (G4b-2/C1).
* `frameExt_small`: a bound on `D^k extField` on the moving-frame ball transfers to `D^k Ext u` on `closedBall 0 R`
  (the form in which the staged `KernelField.extField_small_allk` is consumed). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz
open KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.FieldPackage
  KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneH.RemStab

variable {d : ℕ}

/-- time clamp to `[0,T]` -/
@[expose] noncomputable def clampT (T u : ℝ) : ℝ := max 0 (min u T)

theorem clampT_mem {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : clampT T u ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clampT_of_mem {T u : ℝ} (hu : u ∈ Icc 0 T) : clampT T u = u := by
  simp only [clampT, min_eq_left hu.2, max_eq_right hu.1]

theorem continuous_clampT (T : ℝ) : Continuous (clampT T) := by
  unfold clampT; fun_prop

/-- the frame external field, time clamped to `[0,T]` -/
@[expose] noncomputable def frameExt (s ℓ T : ℝ) (c p : Pos d) (f φ : ℝ → Phase d → ℝ) (u : ℝ)
    (y : Pos d) : Pos d :=
  ℓ • rieszFieldSmooth s (f (clampT T u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clampT T u • p)) -
    rieszFieldSmooth s (frameScale ℓ c p φ (clampT T u)) y

theorem frameExt_hG {s ℓ T : ℝ} (c p : Pos d) (f φ : ℝ → Phase d → ℝ) :
    ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ℓ • rieszFieldSmooth s (f (u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + u • p)) =
      rieszFieldSmooth s (frameScale ℓ c p φ u) y + frameExt s ℓ T c p f φ u y := by
  intro u hu y
  rw [frameExt, clampT_of_mem hu, add_sub_cancel]

/-- `‖D^k (y ↦ ℓ W(ℓ (y + e)))‖ ≤ |ℓ|^{k+1} sup ‖D^k W‖` -/
theorem norm_iteratedFDeriv_smul_affine_le {W : Pos d → Pos d}
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) (ℓ : ℝ) (e : Pos d) (k : ℕ) {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ k W x‖ ≤ B) (y : Pos d) :
    ‖iteratedFDeriv ℝ k (fun y => ℓ • W (ℓ • (y + e))) y‖ ≤ |ℓ| * (B * |ℓ| ^ k) := by
  set Lm : Pos d →L[ℝ] Pos d := ℓ • ContinuousLinearMap.id ℝ (Pos d) with hLm
  have hfun : (fun y => ℓ • W (ℓ • (y + e))) = fun y => ℓ • W (Lm y + ℓ • e) := by
    funext y; simp [hLm, smul_add]
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => W (x + ℓ • e)) :=
    hW.comp (contDiff_id.add contDiff_const)
  have h1 : iteratedFDeriv ℝ k (fun y => ℓ • W (Lm y + ℓ • e)) y =
      ℓ • iteratedFDeriv ℝ k (fun y => W (Lm y + ℓ • e)) y :=
    iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := ℓ) (i := k) (x := y)
      (f := fun y => W (Lm y + ℓ • e)) ((hψ.comp Lm.contDiff).contDiffAt.of_le (by exact_mod_cast le_top))
  have h2 : iteratedFDeriv ℝ k (fun y => W (Lm y + ℓ • e)) y =
      (iteratedFDeriv ℝ k (fun x => W (x + ℓ • e)) (Lm y)).compContinuousLinearMap fun _ => Lm :=
    Lm.iteratedFDeriv_comp_right (f := fun x => W (x + ℓ • e)) hψ y (by exact_mod_cast le_top)
  have hL : ‖Lm‖ ≤ |ℓ| := by
    rw [hLm]
    refine (norm_smul_le ℓ (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  rw [hfun, h1, h2, iteratedFDeriv_comp_add_right, norm_smul, Real.norm_eq_abs]
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k W (Lm y + ℓ • e)) (fun _ : Fin k => Lm)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) (abs_nonneg _)
  exact mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hL k) (by positivity)
    ((norm_nonneg _).trans (hB 0))

/-- C3b: the frame component is a perturbed solution for the clamped frame external field, which satisfies the
regularity hypotheses `hGx`, `hGt`, `hGbd` of `rem_stability_cutoff` (on all of space, for all times). -/
theorem frameExt_package {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (c p : Pos d) {a b κ' : ℝ} {G' : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsPerturbedRieszSol s κ' G' g₀ a b f) {φ : ℝ → Phase d → ℝ}
    (hφs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ t))
    (hφc : Continuous (fun q : ℝ × Phase d => φ q.1 q.2))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ C)
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => φ u z)
      (-(fderiv ℝ (φ t) z (z.2, rieszFieldSmooth s (f t) z.1))) (Icc a b) t)
    {T : ℝ} (hT : 0 ≤ T) (ha : a ≤ 0) (hTb : T * ℓ ≤ b) {f₀ : Phase d → ℝ}
    (h0 : frameScale ℓ c p φ 0 = f₀) :
    IsPerturbedRieszSol s 1 (frameExt s ℓ T c p f φ) f₀ 0 T (frameScale ℓ c p φ) ∧
    (∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (frameExt s ℓ T c p f φ u)) ∧
    (∀ y, Continuous (fun u => frameExt s ℓ T c p f φ u y)) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ u y, ‖iteratedFDeriv ℝ k (frameExt s ℓ T c p f φ u) y‖ ≤ C := by
  have P := frameComp_perturbed (V := fun t x => rieszFieldSmooth s (f t) x) hs hℓ c p hφs hφc hdec
    heq ha hTb h0 (frameExt_hG (s := s) (ℓ := ℓ) (T := T) c p f φ)
  have hmem : ∀ u, clampT T u * ℓ ∈ Icc a b := fun u =>
    ⟨ha.trans (mul_nonneg (clampT_mem hT u).1 hℓ.le),
      (mul_le_mul_of_nonneg_right (clampT_mem hT u).2 hℓ.le).trans hTb⟩
  -- the two fields as families
  have hW : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszFieldSmooth s (f (clampT T u * ℓ))) :=
    fun u => contDiff_rieszFieldSmooth (φ := fun i : Icc a b => f i.1) hs
      (fun i => hf.smooth_space i.1 i.2) (perturbed_decay_subtype hf) ⟨_, hmem u⟩
  have hS : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (rieszFieldSmooth s (frameScale ℓ c p φ (clampT T u))) :=
    fun u => contDiff_rieszFieldSmooth (φ := fun i : Icc (0 : ℝ) T => frameScale ℓ c p φ i.1) hs
      (fun i => P.smooth_space i.1 i.2) (perturbed_decay_subtype P) ⟨_, clampT_mem hT u⟩
  have hA : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Pos d =>
      ℓ • rieszFieldSmooth s (f (clampT T u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clampT T u • p))) := fun u => by
    have hin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Pos d => ℓ • (y + ℓ⁻¹ • c + clampT T u • p)) := by fun_prop
    exact ((hW u).comp hin).const_smul ℓ
  have hfun : ∀ u, frameExt s ℓ T c p f φ u = fun y =>
      ℓ • rieszFieldSmooth s (f (clampT T u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clampT T u • p)) -
        rieszFieldSmooth s (frameScale ℓ c p φ (clampT T u)) y := fun u => rfl
  refine ⟨P, fun u => ?_, fun y => ?_, fun k => ?_⟩
  · rw [hfun u]; exact (hA u).sub (hS u)
  · have hJ := KineticRiesz.Impl.LaneD.LocalLimit.continuous_rieszFieldSmooth_family
      (φ := fun i : Icc a b => f i.1) hs (fun i => hf.smooth_space i.1 i.2)
      (perturbed_decay_subtype hf) (perturbed_iteratedFDeriv_continuous hf)
    have hJ' := KineticRiesz.Impl.LaneD.LocalLimit.continuous_rieszFieldSmooth_family
      (φ := fun i : Icc (0 : ℝ) T => frameScale ℓ c p φ i.1) hs (fun i => P.smooth_space i.1 i.2)
      (perturbed_decay_subtype P) (perturbed_iteratedFDeriv_continuous P)
    have hcl := continuous_clampT T
    have hv : Continuous (fun u => ℓ • (y + ℓ⁻¹ • c + clampT T u • p)) := by
      have h0 : Continuous (fun u => clampT T u • p) := hcl.smul continuous_const
      exact (continuous_const.add h0).const_smul ℓ
    have h1 : Continuous (fun u => ((⟨clampT T u * ℓ, hmem u⟩ : Icc a b),
        ℓ • (y + ℓ⁻¹ • c + clampT T u • p))) :=
      ((hcl.mul continuous_const).subtype_mk _).prodMk hv
    have h2 : Continuous (fun u => ((⟨clampT T u, clampT_mem hT u⟩ : Icc (0 : ℝ) T), y)) :=
      (hcl.subtype_mk _).prodMk continuous_const
    have c1 := hJ.comp h1
    have c2 := hJ'.comp h2
    refine ((c1.const_smul ℓ).sub c2).congr fun u => ?_
    rfl
  · obtain ⟨B1, hB1⟩ := perturbed_field_bdd hs hf k
    obtain ⟨B2, hB2⟩ := perturbed_field_bdd hs P k
    refine ⟨|ℓ| * (B1 * |ℓ| ^ k) + B2, fun u y => ?_⟩
    rw [hfun u]
    have hsub : iteratedFDeriv ℝ k (fun y : Pos d =>
        ℓ • rieszFieldSmooth s (f (clampT T u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clampT T u • p)) -
          rieszFieldSmooth s (frameScale ℓ c p φ (clampT T u)) y) y =
        iteratedFDeriv ℝ k (fun y : Pos d =>
          ℓ • rieszFieldSmooth s (f (clampT T u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clampT T u • p))) y -
        iteratedFDeriv ℝ k (rieszFieldSmooth s (frameScale ℓ c p φ (clampT T u))) y :=
      iteratedFDeriv_sub_apply ((hA u).of_le
          (by exact_mod_cast WithTop.coe_le_coe.2 (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt
        ((hS u).of_le
          (by exact_mod_cast WithTop.coe_le_coe.2 (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt
    rw [hsub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hB2 _ (clampT_mem hT u) y))
    have e : (fun y : Pos d =>
        ℓ • rieszFieldSmooth s (f (clampT T u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clampT T u • p))) =
        fun y => ℓ • rieszFieldSmooth s (f (clampT T u * ℓ)) (ℓ • (y + (ℓ⁻¹ • c + clampT T u • p))) := by
      funext y; rw [add_assoc]
    rw [e]
    exact norm_iteratedFDeriv_smul_affine_le (hW u) ℓ _ k (hB1 _ (hmem u)) y

/-- C3b: on `[0,T]` the frame external field is the field of the other (dilated) components. -/
theorem frameExt_eq_extField {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hs0 : s ≠ 0) {L : ℕ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : (L : ℝ) * ℓ ^ s = 1) {f : ℝ → Phase d → ℝ}
    {comp : Fin L → ℝ → Phase d → ℝ} {T u : ℝ} (hu : u ∈ Icc (0 : ℝ) T)
    (hsum : ∀ z, f (u * ℓ) z = (1 / (L : ℝ)) * ∑ k, comp k (u * ℓ) z)
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp k (u * ℓ)))
    (hdec : ∀ k, ∀ m N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (comp k (u * ℓ)) z‖ ≤ C)
    (j : Fin L) (c p : Pos d) :
    frameExt s ℓ T c p f (comp j) u = fun y =>
      extField s (fun k => scaleX ℓ⁻¹ (comp k (u * ℓ))) j (y + (ℓ⁻¹ • c + u • p)) := by
  funext y
  have hf : f (u * ℓ) = fun z => (1 / (L : ℝ)) * ∑ k, comp k (u * ℓ) z := funext hsum
  rw [frameExt, clampT_of_mem hu, hf]
  exact frameScale_field_split hs hs0 hℓ hLℓ u hφ hdec j c p y

/-- C3b: transfer of the `extField` bound on the moving-frame ball to `D^k Ext u` on `closedBall 0 R`. -/
theorem frameExt_small {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hs0 : s ≠ 0) {L : ℕ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : (L : ℝ) * ℓ ^ s = 1) {f : ℝ → Phase d → ℝ}
    {comp : Fin L → ℝ → Phase d → ℝ} {T u : ℝ} (hu : u ∈ Icc (0 : ℝ) T)
    (hsum : ∀ z, f (u * ℓ) z = (1 / (L : ℝ)) * ∑ k, comp k (u * ℓ) z)
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp k (u * ℓ)))
    (hdec : ∀ k, ∀ m N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (comp k (u * ℓ)) z‖ ≤ C)
    (j : Fin L) (c p : Pos d) (k : ℕ) {R ε : ℝ}
    (hsmall : ∀ x ∈ closedBall (ℓ⁻¹ • c + u • p) R,
      ‖iteratedFDeriv ℝ k (extField s (fun k => scaleX ℓ⁻¹ (comp k (u * ℓ))) j) x‖ ≤ ε) :
    ∀ y ∈ closedBall (0 : Pos d) R, ‖iteratedFDeriv ℝ k (frameExt s ℓ T c p f (comp j) u) y‖ ≤ ε := by
  intro y hy
  rw [frameExt_eq_extField hs hs0 hℓ hLℓ hu hsum hφ hdec j c p, iteratedFDeriv_comp_add_right]
  refine hsmall _ ?_
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
  simpa [mem_closedBall_zero_iff] using hy

end KineticRiesz.Impl.LaneH.G4b
