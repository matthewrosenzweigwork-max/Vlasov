module

public import KineticRiesz.Impl.LaneH.G4b.FrameExt

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C4a (two-sided frame component and clamped frame
external field on `[T₁, T₂] ∋ 0`; l.7726-7758)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: C4 (`Exit*.lean`) in `idealMajorant_of_local_stab`
(G4b interface v2 4a6ea69d), which applies clauses 2/3 of RemStability v5 on sub-intervals `[aj, bj] ∋ 0` in both time
directions (IdealMajorant fields 5, 6 range over `u ∈ [-A, A]`).
Two-sided versions of the staged one-sided `FrameComp.frameComp_perturbed` (`[0,T]`) and `FrameExt.frameExt_package`,
`frameExt_eq_extField`, `frameExt_small`. Proofs are the staged ones with `[0,T]` replaced by `[T₁,T₂]` and the clamp
`clampT T` replaced by `clamp2 T₁ T₂`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz
open KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.FieldPackage
  KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneH.RemStab

variable {d : ℕ}

/-- time clamp to `[T₁,T₂]` -/
@[expose] noncomputable def clamp2 (T₁ T₂ u : ℝ) : ℝ := max T₁ (min u T₂)

theorem clamp2_mem {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (u : ℝ) : clamp2 T₁ T₂ u ∈ Icc T₁ T₂ :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clamp2_of_mem {T₁ T₂ u : ℝ} (hu : u ∈ Icc T₁ T₂) : clamp2 T₁ T₂ u = u := by
  simp only [clamp2, min_eq_left hu.2, max_eq_right hu.1]

theorem continuous_clamp2 (T₁ T₂ : ℝ) : Continuous (clamp2 T₁ T₂) := by
  unfold clamp2; fun_prop

theorem abs_le_of_mem_Icc {T₁ T₂ u : ℝ} (hu : u ∈ Icc T₁ T₂) : |u| ≤ |T₁| + |T₂| :=
  (abs_le_max_abs_abs hu.1 hu.2).trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

/-- C4a: the rescaled moving-frame component is a perturbed solution with coefficient one on `[T₁,T₂]`. -/
theorem frameComp_perturbed2 {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (c p : Pos d) {φ : ℝ → Phase d → ℝ} {a b : ℝ} {V : ℝ → Pos d → Pos d}
    (hφs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ t))
    (hφc : Continuous (fun q : ℝ × Phase d => φ q.1 q.2))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ C)
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => φ u z)
      (-(fderiv ℝ (φ t) z (z.2, V t z.1))) (Icc a b) t)
    {T₁ T₂ : ℝ} (haT : a ≤ T₁ * ℓ) (hTb : T₂ * ℓ ≤ b) {f₀ : Phase d → ℝ}
    (h0 : frameScale ℓ c p φ 0 = f₀) {G : ℝ → Pos d → Pos d}
    (hG : ∀ u ∈ Icc T₁ T₂, ∀ y, ℓ • V (u * ℓ) (ℓ • (y + ℓ⁻¹ • c + u • p)) =
      rieszFieldSmooth s (frameScale ℓ c p φ u) y + G u y) :
    IsPerturbedRieszSol s 1 G f₀ T₁ T₂ (frameScale ℓ c p φ) := by
  have hmemℓ : ∀ u ∈ Icc T₁ T₂, u * ℓ ∈ Icc a b := fun u hu =>
    ⟨haT.trans (mul_le_mul_of_nonneg_right hu.1 hℓ.le),
      (mul_le_mul_of_nonneg_right hu.2 hℓ.le).trans hTb⟩
  have hsub : Icc T₁ T₂ ⊆ Icc (a / ℓ) (b / ℓ) := fun u hu =>
    ⟨(div_le_iff₀ hℓ).2 (hmemℓ u hu).1, (le_div_iff₀ hℓ).2 (hmemℓ u hu).2⟩
  have hsm : ∀ u ∈ Icc T₁ T₂, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (frameScale ℓ c p φ u) :=
    fun u hu => by
      rw [frameScale_eq_affine hℓ]
      exact contDiff_const.mul ((hφs _ (hmemℓ u hu)).comp ((frameLm ℓ).contDiff.add contDiff_const))
  set ψ : Icc T₁ T₂ → Phase d → ℝ := fun i => frameScale ℓ c p φ i with hψ
  have hψs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) := fun i => hsm i i.2
  have hdecψ : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (ψ i) z‖ ≤ C := by
    have hφ' : ∀ i : Icc T₁ T₂, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ ((i : ℝ) * ℓ)) :=
      fun i => hφs _ (hmemℓ i i.2)
    have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc T₁ T₂) z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ ((i : ℝ) * ℓ)) z‖ ≤ C := fun k L => by
      obtain ⟨C, hC⟩ := hdec k L
      exact ⟨C, fun i z => hC _ (hmemℓ i i.2) z k le_rfl⟩
    have hσ : ∀ i : Icc T₁ T₂,
        ‖((c + ((i : ℝ) * ℓ) • p, p) : Phase d)‖ ≤
          ‖c‖ + (|T₁| + |T₂|) * ℓ * ‖p‖ + ‖p‖ := fun i => by
      have h1 : ‖c + ((i : ℝ) * ℓ) • p‖ ≤ ‖c‖ + (|T₁| + |T₂|) * ℓ * ‖p‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hℓ]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_le_of_mem_Icc i.2) hℓ.le) (norm_nonneg _)
      rw [Prod.norm_def]
      refine max_le (h1.trans (le_add_of_nonneg_right (norm_nonneg _))) ?_
      have : 0 ≤ ‖c‖ + (|T₁| + |T₂|) * ℓ * ‖p‖ := (norm_nonneg _).trans h1
      simp only
      linarith
    have h := decay_affine hφ' hdec' (ℓ ^ d) (frameLm ℓ) (lt_min hℓ one_pos) (frameLm_lower hℓ)
      (fun i : Icc T₁ T₂ => ((c + ((i : ℝ) * ℓ) • p, p) : Phase d)) hσ
    intro k L
    obtain ⟨C, hC⟩ := h k L
    refine ⟨C, fun i z => ?_⟩
    have e : ψ i = fun z => ℓ ^ d * φ ((i : ℝ) * ℓ) (frameLm ℓ z + ((c + ((i : ℝ) * ℓ) • p, p) : Phase d)) :=
      frameScale_eq_affine hℓ c p φ i
    rw [e]
    exact hC i z
  have hf2 : ∀ t ∈ Icc a b, ContDiff ℝ 2 (φ t) := fun t ht =>
    (hφs t ht).of_le (by simp)
  obtain ⟨C1, hC1⟩ := hdec 1 0
  obtain ⟨C2, hC2⟩ := hdec 2 0
  have hM1 : ∀ t ∈ Icc a b, ∀ y, ‖fderiv ℝ (φ t) y‖ ≤ C1 := fun t ht y => by
    rw [norm_fderiv_eq_iter1]
    simpa only [pow_zero, one_mul] using hC1 t ht y 1 le_rfl
  have hM2 : ∀ t ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ 2 (φ t) y‖ ≤ C2 := fun t ht y => by
    simpa only [pow_zero, one_mul] using hC2 t ht y 2 le_rfl
  have hcont : ∀ y, ContinuousOn (fun t => φ t y) (Icc a b) := fun y =>
    (hφc.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨β, cc, hβ, hcc, hgk⟩ := abs_rieszPotential_le_kernel hs
  have hGr := decayAll_gradient_spatialDensity hψs hdecψ (d + 2)
  have hN : (d : ℝ) + 1 < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  exact
    { smooth_space := hsm
      continuous := by
        have hg : Continuous (fun q : ℝ × Phase d =>
            ((q.1 * ℓ, ((ℓ • (q.2.1 + ℓ⁻¹ • c + q.1 • p), q.2.2 + p) : Phase d)) : ℝ × Phase d)) := by
          fun_prop
        have hc : Continuous (fun q : ℝ × Phase d =>
            ℓ ^ d * φ (q.1 * ℓ) (ℓ • (q.2.1 + ℓ⁻¹ • c + q.1 • p), q.2.2 + p)) :=
          continuous_const.mul (hφc.comp hg)
        exact hc.continuousOn
      initial := h0
      decay := fun k L => by
        choose Cf hCf using fun j => hdecψ j L
        refine ⟨∑ j ∈ Finset.range (k + 1), Cf j, fun t ht z j hj => ?_⟩
        have hnn : ∀ i ∈ Finset.range (k + 1), 0 ≤ Cf i := fun i _ =>
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans (hCf i ⟨t, ht⟩ z)
        exact (hCf j ⟨t, ht⟩ z).trans
          (Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
      density_integrable := fun t ht x =>
        integrable_section (phaseDecay_of_decay hψs hdecψ 0) ⟨t, ht⟩ x
      force_integrable := fun t ht x => by
        obtain ⟨C, hC⟩ := (hGr.single ⟨t, ht⟩).bound
        exact integrable_conv_integrand (one_le_d hs) (measurable_rieszPotential s) hβ hcc hgk hN
          (hGr.single ⟨t, ht⟩).continuous hC x
      equation := fun t ht z => by
        have h := frameScale_hasDerivWithinAt (V := V) hℓ hf2 hM1 hM2 hcont heq c p (hsub ht) z
        rw [hG t ht z.1] at h
        rw [one_smul]
        exact h.mono hsub }

/-- the frame external field, time clamped to `[T₁,T₂]` -/
@[expose] noncomputable def frameExt2 (s ℓ T₁ T₂ : ℝ) (c p : Pos d) (f φ : ℝ → Phase d → ℝ) (u : ℝ)
    (y : Pos d) : Pos d :=
  ℓ • rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p)) -
    rieszFieldSmooth s (frameScale ℓ c p φ (clamp2 T₁ T₂ u)) y

theorem frameExt2_hG {s ℓ T₁ T₂ : ℝ} (c p : Pos d) (f φ : ℝ → Phase d → ℝ) :
    ∀ u ∈ Icc T₁ T₂, ∀ y, ℓ • rieszFieldSmooth s (f (u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + u • p)) =
      rieszFieldSmooth s (frameScale ℓ c p φ u) y + frameExt2 s ℓ T₁ T₂ c p f φ u y := by
  intro u hu y
  rw [frameExt2, clamp2_of_mem hu, add_sub_cancel]

/-- C4a: the two-sided analogue of `frameExt_package`. -/
theorem frameExt2_package {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (c p : Pos d) {a b κ' : ℝ} {G' : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsPerturbedRieszSol s κ' G' g₀ a b f) {φ : ℝ → Phase d → ℝ}
    (hφs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ t))
    (hφc : Continuous (fun q : ℝ × Phase d => φ q.1 q.2))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ C)
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => φ u z)
      (-(fderiv ℝ (φ t) z (z.2, rieszFieldSmooth s (f t) z.1))) (Icc a b) t)
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (haT : a ≤ T₁ * ℓ) (hTb : T₂ * ℓ ≤ b) {f₀ : Phase d → ℝ}
    (h0 : frameScale ℓ c p φ 0 = f₀) :
    IsPerturbedRieszSol s 1 (frameExt2 s ℓ T₁ T₂ c p f φ) f₀ T₁ T₂ (frameScale ℓ c p φ) ∧
    (∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (frameExt2 s ℓ T₁ T₂ c p f φ u)) ∧
    (∀ y, Continuous (fun u => frameExt2 s ℓ T₁ T₂ c p f φ u y)) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ u y, ‖iteratedFDeriv ℝ k (frameExt2 s ℓ T₁ T₂ c p f φ u) y‖ ≤ C := by
  have P := frameComp_perturbed2 (V := fun t x => rieszFieldSmooth s (f t) x) hs hℓ c p hφs hφc hdec
    heq haT hTb h0 (frameExt2_hG (s := s) (ℓ := ℓ) (T₁ := T₁) (T₂ := T₂) c p f φ)
  have hmem : ∀ u, clamp2 T₁ T₂ u * ℓ ∈ Icc a b := fun u =>
    ⟨haT.trans (mul_le_mul_of_nonneg_right (clamp2_mem hT u).1 hℓ.le),
      (mul_le_mul_of_nonneg_right (clamp2_mem hT u).2 hℓ.le).trans hTb⟩
  have hW : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ))) :=
    fun u => contDiff_rieszFieldSmooth (φ := fun i : Icc a b => f i.1) hs
      (fun i => hf.smooth_space i.1 i.2) (perturbed_decay_subtype hf) ⟨_, hmem u⟩
  have hS : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (rieszFieldSmooth s (frameScale ℓ c p φ (clamp2 T₁ T₂ u))) :=
    fun u => contDiff_rieszFieldSmooth (φ := fun i : Icc T₁ T₂ => frameScale ℓ c p φ i.1) hs
      (fun i => P.smooth_space i.1 i.2) (perturbed_decay_subtype P) ⟨_, clamp2_mem hT u⟩
  have hA : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Pos d =>
      ℓ • rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p))) :=
    fun u => by
      have hin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : Pos d => ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p)) := by fun_prop
      exact ((hW u).comp hin).const_smul ℓ
  have hfun : ∀ u, frameExt2 s ℓ T₁ T₂ c p f φ u = fun y =>
      ℓ • rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p)) -
        rieszFieldSmooth s (frameScale ℓ c p φ (clamp2 T₁ T₂ u)) y := fun u => rfl
  refine ⟨P, fun u => ?_, fun y => ?_, fun k => ?_⟩
  · rw [hfun u]; exact (hA u).sub (hS u)
  · have hJ := KineticRiesz.Impl.LaneD.LocalLimit.continuous_rieszFieldSmooth_family
      (φ := fun i : Icc a b => f i.1) hs (fun i => hf.smooth_space i.1 i.2)
      (perturbed_decay_subtype hf) (perturbed_iteratedFDeriv_continuous hf)
    have hJ' := KineticRiesz.Impl.LaneD.LocalLimit.continuous_rieszFieldSmooth_family
      (φ := fun i : Icc T₁ T₂ => frameScale ℓ c p φ i.1) hs (fun i => P.smooth_space i.1 i.2)
      (perturbed_decay_subtype P) (perturbed_iteratedFDeriv_continuous P)
    have hcl := continuous_clamp2 T₁ T₂
    have hv : Continuous (fun u => ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p)) := by
      have h0 : Continuous (fun u => clamp2 T₁ T₂ u • p) := hcl.smul continuous_const
      exact (continuous_const.add h0).const_smul ℓ
    have h1 : Continuous (fun u => ((⟨clamp2 T₁ T₂ u * ℓ, hmem u⟩ : Icc a b),
        ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p))) :=
      ((hcl.mul continuous_const).subtype_mk _).prodMk hv
    have h2 : Continuous (fun u => ((⟨clamp2 T₁ T₂ u, clamp2_mem hT u⟩ : Icc T₁ T₂), y)) :=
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
        ℓ • rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p)) -
          rieszFieldSmooth s (frameScale ℓ c p φ (clamp2 T₁ T₂ u)) y) y =
        iteratedFDeriv ℝ k (fun y : Pos d =>
          ℓ • rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p))) y -
        iteratedFDeriv ℝ k (rieszFieldSmooth s (frameScale ℓ c p φ (clamp2 T₁ T₂ u))) y :=
      iteratedFDeriv_sub_apply ((hA u).of_le
          (by exact_mod_cast WithTop.coe_le_coe.2 (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt
        ((hS u).of_le
          (by exact_mod_cast WithTop.coe_le_coe.2 (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt
    rw [hsub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hB2 _ (clamp2_mem hT u) y))
    have e : (fun y : Pos d =>
        ℓ • rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ)) (ℓ • (y + ℓ⁻¹ • c + clamp2 T₁ T₂ u • p))) =
        fun y => ℓ • rieszFieldSmooth s (f (clamp2 T₁ T₂ u * ℓ))
          (ℓ • (y + (ℓ⁻¹ • c + clamp2 T₁ T₂ u • p))) := by
      funext y; rw [add_assoc]
    rw [e]
    exact norm_iteratedFDeriv_smul_affine_le (hW u) ℓ _ k (hB1 _ (hmem u)) y

/-- C4a: on `[T₁,T₂]` the two-sided frame external field is the field of the other (dilated) components. -/
theorem frameExt2_eq_extField {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hs0 : s ≠ 0) {L : ℕ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : (L : ℝ) * ℓ ^ s = 1) {f : ℝ → Phase d → ℝ}
    {comp : Fin L → ℝ → Phase d → ℝ} {T₁ T₂ u : ℝ} (hu : u ∈ Icc T₁ T₂)
    (hsum : ∀ z, f (u * ℓ) z = (1 / (L : ℝ)) * ∑ k, comp k (u * ℓ) z)
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp k (u * ℓ)))
    (hdec : ∀ k, ∀ m N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (comp k (u * ℓ)) z‖ ≤ C)
    (j : Fin L) (c p : Pos d) :
    frameExt2 s ℓ T₁ T₂ c p f (comp j) u = fun y =>
      extField s (fun k => scaleX ℓ⁻¹ (comp k (u * ℓ))) j (y + (ℓ⁻¹ • c + u • p)) := by
  funext y
  have hf : f (u * ℓ) = fun z => (1 / (L : ℝ)) * ∑ k, comp k (u * ℓ) z := funext hsum
  rw [frameExt2, clamp2_of_mem hu, hf]
  exact frameScale_field_split hs hs0 hℓ hLℓ u hφ hdec j c p y

/-- C4a: transfer of the `extField` bound on the moving-frame ball to `D^k Ext u` on `closedBall 0 R`. -/
theorem frameExt2_small {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hs0 : s ≠ 0) {L : ℕ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : (L : ℝ) * ℓ ^ s = 1) {f : ℝ → Phase d → ℝ}
    {comp : Fin L → ℝ → Phase d → ℝ} {T₁ T₂ u : ℝ} (hu : u ∈ Icc T₁ T₂)
    (hsum : ∀ z, f (u * ℓ) z = (1 / (L : ℝ)) * ∑ k, comp k (u * ℓ) z)
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp k (u * ℓ)))
    (hdec : ∀ k, ∀ m N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (comp k (u * ℓ)) z‖ ≤ C)
    (j : Fin L) (c p : Pos d) (k : ℕ) {R ε : ℝ}
    (hsmall : ∀ x ∈ closedBall (ℓ⁻¹ • c + u • p) R,
      ‖iteratedFDeriv ℝ k (extField s (fun k => scaleX ℓ⁻¹ (comp k (u * ℓ))) j) x‖ ≤ ε) :
    ∀ y ∈ closedBall (0 : Pos d) R,
      ‖iteratedFDeriv ℝ k (frameExt2 s ℓ T₁ T₂ c p f (comp j) u) y‖ ≤ ε := by
  intro y hy
  rw [frameExt2_eq_extField hs hs0 hℓ hLℓ hu hsum hφ hdec j c p, iteratedFDeriv_comp_add_right]
  refine hsmall _ ?_
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
  simpa [mem_closedBall_zero_iff] using hy

theorem frameExt2_clamp {s ℓ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (c p : Pos d) (f φ : ℝ → Phase d → ℝ) (u : ℝ) :
    frameExt2 s ℓ T₁ T₂ c p f φ u = frameExt2 s ℓ T₁ T₂ c p f φ (clamp2 T₁ T₂ u) := by
  funext y
  unfold frameExt2
  rw [clamp2_of_mem (clamp2_mem hT u)]

end KineticRiesz.Impl.LaneH.G4b
