module

public import KineticRiesz.Impl.LaneH.G4b.Shift
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Frozen.Shared.IsPerturbedRieszSol

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C2 (the frame component is a perturbed solution;
l.7726-7737, condition C5 of C's REVIEW_PRD42)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: G4b-4 (`idealMajorant_of_local_stab`, interface 6a8a5e97), which
feeds the frame components to clause 2 of `hstab` (`rem_stability_cutoff`).
* `decay_affine`: rapid decay of all derivatives survives `φ ↦ c₀ φ(Lm z + sh)` for a linear `Lm` bounded below and
  bounded shifts.
* `frameScale_eq_affine`: `frameScale ℓ c p f u z = ℓ^d f(uℓ)(Lm z + sh u)`, `Lm z = (ℓ z.1, z.2)`.
* `frameComp_perturbed`: if the physical component `φ` is smooth, jointly continuous, rapidly decreasing uniformly on
  `[a,b]` and transported by `(v, V t x)`, then `frameScale ℓ c p φ` is an `IsPerturbedRieszSol s 1 G f₀ 0 T` for every
  `G` with `ℓ V(uℓ, ℓ(y + c/ℓ + up)) = F[frameScale u](y) + G u y` on `[0,T]` (`Tℓ ≤ b`, `a ≤ 0`). The integrability
  fields reuse D's staged decay machinery exactly as in `LaneD.LocalLimit` (LocalLimitCore.lean, provenance).
* `perturbed_cutoff`: an external field may be replaced by `χ • G` when `χ = 1` on the positions of `tsupport (F t)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.FieldPackage
  KineticRiesz.Impl.LaneD.SpatialDecay

theorem norm_fderiv_eq_iter1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (x : E) :
    ‖fderiv ℝ g x‖ = ‖iteratedFDeriv ℝ 1 g x‖ := by
  have h : fderiv ℝ g x = continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 g x) := by
    ext v
    simp [iteratedFDeriv_one_apply]
  rw [h, LinearIsometryEquiv.norm_map]

theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (L : ℕ) :
    (a + b) ^ L ≤ 2 ^ L * (a ^ L + b ^ L) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ L ≤ (2 * b) ^ L := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) L
      _ = 2 ^ L * b ^ L := mul_pow _ _ _
      _ ≤ 2 ^ L * (a ^ L + b ^ L) := by
        have : 0 ≤ a ^ L := pow_nonneg ha L
        nlinarith [pow_nonneg (zero_le_two (α := ℝ)) L]
  · calc (a + b) ^ L ≤ (2 * a) ^ L := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) L
      _ = 2 ^ L * a ^ L := mul_pow _ _ _
      _ ≤ 2 ^ L * (a ^ L + b ^ L) := by
        have : 0 ≤ b ^ L := pow_nonneg hb L
        nlinarith [pow_nonneg (zero_le_two (α := ℝ)) L]

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

theorem norm_iteratedFDeriv_affine_le {φ : E → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (c₀ : ℝ) (Lm : E →L[ℝ] E) (sh : E) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (fun z => c₀ * φ (Lm z + sh)) z‖ ≤
      |c₀| * ‖Lm‖ ^ k * ‖iteratedFDeriv ℝ k φ (Lm z + sh)‖ := by
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => φ (w + sh)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  have h1 : iteratedFDeriv ℝ k (fun z => c₀ * φ (Lm z + sh)) z =
      c₀ • iteratedFDeriv ℝ k (fun z => φ (Lm z + sh)) z := by
    have := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c₀) (i := k) (x := z)
      (f := fun z => φ (Lm z + sh)) ((hψ.comp Lm.contDiff).contDiffAt.of_le (by exact_mod_cast le_top))
    simpa only [smul_eq_mul] using this
  have h2 : iteratedFDeriv ℝ k (fun z => φ (Lm z + sh)) z =
      (iteratedFDeriv ℝ k (fun w => φ (w + sh)) (Lm z)).compContinuousLinearMap fun _ => Lm :=
    Lm.iteratedFDeriv_comp_right (f := fun w => φ (w + sh)) hψ z (by exact_mod_cast le_top)
  rw [h1, h2, iteratedFDeriv_comp_add_right, norm_smul, Real.norm_eq_abs]
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k φ (Lm z + sh)) (fun _ : Fin k => Lm)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  calc |c₀| * ‖(iteratedFDeriv ℝ k φ (Lm z + sh)).compContinuousLinearMap fun _ => Lm‖
      ≤ |c₀| * (‖iteratedFDeriv ℝ k φ (Lm z + sh)‖ * ‖Lm‖ ^ k) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = _ := by ring

/-- Rapid decay of all derivatives is preserved by `φ ↦ c₀ φ(Lm z + sh)`. -/
theorem decay_affine {φ : ι → E → ℝ} (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C)
    (c₀ : ℝ) (Lm : E →L[ℝ] E) {m : ℝ} (hm : 0 < m) (hLm : ∀ z, m * ‖z‖ ≤ ‖Lm z‖)
    (sh : ι → E) {σ : ℝ} (hσ : ∀ i, ‖sh i‖ ≤ σ) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ i z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fun z => c₀ * φ i (Lm z + sh i)) z‖ ≤ C := by
  intro k L
  obtain ⟨CL, hCL⟩ := hdec k L
  obtain ⟨C0, hC0⟩ := hdec k 0
  set σ' := max σ 0 with hσ'
  have hσ'0 : 0 ≤ σ' := le_max_right _ _
  refine ⟨(m⁻¹) ^ L * 2 ^ L * (|c₀| * ‖Lm‖ ^ k) * (CL + σ' ^ L * C0), fun i z => ?_⟩
  set w := Lm z + sh i with hw
  have hD := norm_iteratedFDeriv_affine_le (hφ i) c₀ Lm (sh i) k z
  have hCLw : ‖w‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) w‖ ≤ CL := hCL i w
  have hC0w : ‖iteratedFDeriv ℝ k (φ i) w‖ ≤ C0 := by
    have := hC0 i w
    rwa [pow_zero, one_mul] at this
  have hz : ‖z‖ ≤ m⁻¹ * (‖w‖ + σ') := by
    have h1 : ‖Lm z‖ ≤ ‖w‖ + σ' := by
      have e : Lm z = w - sh i := by rw [hw]; abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add_right ((hσ i).trans (le_max_left _ _)) _)
    rw [le_inv_mul_iff₀ hm]
    exact (hLm z).trans h1
  have hzL : ‖z‖ ^ L ≤ (m⁻¹) ^ L * (2 ^ L * (‖w‖ ^ L + σ' ^ L)) := by
    calc ‖z‖ ^ L ≤ (m⁻¹ * (‖w‖ + σ')) ^ L := pow_le_pow_left₀ (norm_nonneg _) hz L
      _ = (m⁻¹) ^ L * (‖w‖ + σ') ^ L := mul_pow _ _ _
      _ ≤ (m⁻¹) ^ L * (2 ^ L * (‖w‖ ^ L + σ' ^ L)) :=
        mul_le_mul_of_nonneg_left (add_pow_le_two_pow (norm_nonneg _) hσ'0 L)
          (pow_nonneg (inv_nonneg.2 hm.le) L)
  have hA : 0 ≤ |c₀| * ‖Lm‖ ^ k := mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hG0 : 0 ≤ ‖iteratedFDeriv ℝ k (φ i) w‖ := norm_nonneg _
  have hmL : 0 ≤ (m⁻¹) ^ L * 2 ^ L := mul_nonneg (pow_nonneg (inv_nonneg.2 hm.le) L)
    (pow_nonneg zero_le_two L)
  calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fun z => c₀ * φ i (Lm z + sh i)) z‖
      ≤ ((m⁻¹) ^ L * (2 ^ L * (‖w‖ ^ L + σ' ^ L))) *
          (|c₀| * ‖Lm‖ ^ k * ‖iteratedFDeriv ℝ k (φ i) w‖) :=
        mul_le_mul hzL hD (norm_nonneg _) (by positivity)
    _ = (m⁻¹) ^ L * 2 ^ L * (|c₀| * ‖Lm‖ ^ k) *
          (‖w‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) w‖ + σ' ^ L * ‖iteratedFDeriv ℝ k (φ i) w‖) := by
        ring
    _ ≤ (m⁻¹) ^ L * 2 ^ L * (|c₀| * ‖Lm‖ ^ k) * (CL + σ' ^ L * C0) :=
        mul_le_mul_of_nonneg_left (add_le_add hCLw
          (mul_le_mul_of_nonneg_left hC0w (pow_nonneg hσ'0 L))) (mul_nonneg hmL hA)

end Affine

variable {d : ℕ}

/-- the linear part `z ↦ (ℓ z.1, z.2)` of the frame coordinates -/
@[expose] noncomputable def frameLm (ℓ : ℝ) : Phase d →L[ℝ] Phase d :=
  (ℓ • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))

theorem frameLm_apply (ℓ : ℝ) (z : Phase d) : frameLm ℓ z = (ℓ • z.1, z.2) := rfl

theorem frameScale_eq_affine {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) (f : ℝ → Phase d → ℝ) (u : ℝ) :
    frameScale ℓ c p f u =
      fun z => ℓ ^ d * f (u * ℓ) (frameLm ℓ z + ((c + (u * ℓ) • p, p) : Phase d)) := by
  funext z
  simp only [frameScale]
  rw [smul_frame_eq hℓ]
  simp only [frameLm_apply, Prod.mk_add_mk, add_assoc]

theorem frameLm_lower {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Phase d) :
    min ℓ 1 * ‖z‖ ≤ ‖frameLm ℓ z‖ := by
  have hm0 : 0 ≤ min ℓ 1 := le_min hℓ.le zero_le_one
  rw [Prod.norm_def z, mul_max_of_nonneg _ _ hm0]
  refine max_le ?_ ?_
  · calc min ℓ 1 * ‖z.1‖ ≤ ℓ * ‖z.1‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      _ = ‖(frameLm ℓ z).1‖ := by
          rw [frameLm_apply, norm_smul, Real.norm_of_nonneg hℓ.le]
      _ ≤ ‖frameLm ℓ z‖ := norm_fst_le _
  · calc min ℓ 1 * ‖z.2‖ ≤ 1 * ‖z.2‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = ‖(frameLm ℓ z).2‖ := by rw [one_mul, frameLm_apply]
      _ ≤ ‖frameLm ℓ z‖ := norm_snd_le _

/-- C2: the rescaled moving-frame component is a perturbed solution with coefficient one. -/
theorem frameComp_perturbed {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (c p : Pos d) {φ : ℝ → Phase d → ℝ} {a b : ℝ} {V : ℝ → Pos d → Pos d}
    (hφs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ t))
    (hφc : Continuous (fun q : ℝ × Phase d => φ q.1 q.2))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ C)
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => φ u z)
      (-(fderiv ℝ (φ t) z (z.2, V t z.1))) (Icc a b) t)
    {T : ℝ} (ha : a ≤ 0) (hTb : T * ℓ ≤ b) {f₀ : Phase d → ℝ} (h0 : frameScale ℓ c p φ 0 = f₀)
    {G : ℝ → Pos d → Pos d}
    (hG : ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ℓ • V (u * ℓ) (ℓ • (y + ℓ⁻¹ • c + u • p)) =
      rieszFieldSmooth s (frameScale ℓ c p φ u) y + G u y) :
    IsPerturbedRieszSol s 1 G f₀ 0 T (frameScale ℓ c p φ) := by
  have hmemℓ : ∀ u ∈ Icc (0 : ℝ) T, u * ℓ ∈ Icc a b := fun u hu =>
    ⟨ha.trans (mul_nonneg hu.1 hℓ.le), (mul_le_mul_of_nonneg_right hu.2 hℓ.le).trans hTb⟩
  have hsub : Icc (0 : ℝ) T ⊆ Icc (a / ℓ) (b / ℓ) := fun u hu =>
    ⟨(div_nonpos_of_nonpos_of_nonneg ha hℓ.le).trans hu.1, (le_div_iff₀ hℓ).2 (hmemℓ u hu).2⟩
  have hsm : ∀ u ∈ Icc (0 : ℝ) T, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (frameScale ℓ c p φ u) :=
    fun u hu => by
      rw [frameScale_eq_affine hℓ]
      exact contDiff_const.mul ((hφs _ (hmemℓ u hu)).comp ((frameLm ℓ).contDiff.add contDiff_const))
  -- decay, through `decay_affine` on the index type `Icc 0 T`
  set ψ : Icc (0 : ℝ) T → Phase d → ℝ := fun i => frameScale ℓ c p φ i with hψ
  have hψs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) := fun i => hsm i i.2
  have hdecψ : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (ψ i) z‖ ≤ C := by
    have hφ' : ∀ i : Icc (0 : ℝ) T, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ ((i : ℝ) * ℓ)) :=
      fun i => hφs _ (hmemℓ i i.2)
    have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) T) z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ ((i : ℝ) * ℓ)) z‖ ≤ C := fun k L => by
      obtain ⟨C, hC⟩ := hdec k L
      exact ⟨C, fun i z => hC _ (hmemℓ i i.2) z k le_rfl⟩
    have hσ : ∀ i : Icc (0 : ℝ) T,
        ‖((c + ((i : ℝ) * ℓ) • p, p) : Phase d)‖ ≤ ‖c‖ + T * ℓ * ‖p‖ + ‖p‖ := fun i => by
      have h1 : ‖c + ((i : ℝ) * ℓ) • p‖ ≤ ‖c‖ + T * ℓ * ‖p‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg i.2.1 hℓ.le)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i.2.2 hℓ.le) (norm_nonneg _)
      rw [Prod.norm_def]
      refine max_le (h1.trans (le_add_of_nonneg_right (norm_nonneg _))) ?_
      have : 0 ≤ ‖c‖ + T * ℓ * ‖p‖ := (norm_nonneg _).trans h1
      simp only
      linarith
    have h := decay_affine hφ' hdec' (ℓ ^ d) (frameLm ℓ) (lt_min hℓ one_pos) (frameLm_lower hℓ)
      (fun i : Icc (0 : ℝ) T => ((c + ((i : ℝ) * ℓ) • p, p) : Phase d)) hσ
    intro k L
    obtain ⟨C, hC⟩ := h k L
    refine ⟨C, fun i z => ?_⟩
    have e : ψ i = fun z => ℓ ^ d * φ ((i : ℝ) * ℓ) (frameLm ℓ z + ((c + ((i : ℝ) * ℓ) • p, p) : Phase d)) :=
      frameScale_eq_affine hℓ c p φ i
    rw [e]
    exact hC i z
  -- bounds for the transport chain rule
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

/-- Replacing the external field by `χ • G` is harmless where `χ = 1` on the positions of `tsupport (F t)`. -/
theorem perturbed_cutoff {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) {χ : Pos d → ℝ}
    (hχ : ∀ t ∈ Icc a b, ∀ z ∈ tsupport (F t), χ z.1 = 1) :
    IsPerturbedRieszSol s κ (fun t x => χ x • G t x) f₀ a b F :=
  { hF with
    equation := fun t ht z => by
      by_cases hz : z ∈ tsupport (F t)
      · have e : χ z.1 • G t z.1 = G t z.1 := by rw [hχ t ht z hz, one_smul]
        simp only [e]
        exact hF.equation t ht z
      · have h0 : fderiv ℝ (F t) z = 0 := fderiv_of_notMem_tsupport ℝ hz
        have h := hF.equation t ht z
        rw [h0] at h ⊢
        simpa using h }

end KineticRiesz.Impl.LaneH.G4b
