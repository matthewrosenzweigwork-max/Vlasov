module

public import KineticRiesz.Frozen.Shared.rieszPotential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Lane O checked helper: lem:packet S-A2 (`dkernel_bound`)
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: C.
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt, item S-A2 (ae006398…), source l.7332-7340, 7545-7577.
* `contDiffOn_rieszPotential`: `g_s = rieszPotential s` is `C^∞` on `E \ {0}` (`0 < s`).
* `norm_iteratedFDeriv_rieszPotential_le`: `‖D^k g_s z‖ ≤ K_k ‖z‖^(-s-k)` for every order `k`, `z ≠ 0`
  (homogeneity `g_s (c z) = c^(-s) g_s z` and compactness of the unit sphere).
* `dkernel_bound`: the plan's statement (smoothness off the origin together with the bounds for `k ∈ {0,1,2}`).
Here `g_s` is the frozen `rieszPotential s`, i.e. `‖z‖^(-s)/s`; the factor `1/s` is absorbed in `K`.
No frozen statement; no hypothesis beyond `0 < s`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneO.Packet

open Set Metric KineticRiesz

variable {d : ℕ}

/-- `g_s` is `C^∞` away from the origin. -/
theorem contDiffOn_rieszPotential {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszPotential (d := d) s) {(0 : Pos d)}ᶜ := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Pos d => ‖y‖) z :=
    contDiffAt_norm ℝ hz0
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Pos d => ‖y‖ ^ (-s)) z :=
    h1.rpow_const_of_ne (norm_ne_zero_iff.2 hz0)
  have h3 := h2.div_const s
  have hfun : rieszPotential (d := d) s = fun y => ‖y‖ ^ (-s) / s := by
    funext y; unfold rieszPotential; simp only [hs.ne', ↓reduceIte]
  rw [hfun]
  exact h3.contDiffWithinAt

/-- Homogeneity of degree `-s`. -/
theorem rieszPotential_smul {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (z : Pos d) :
    rieszPotential s (c • z) = c ^ (-s) * rieszPotential s z := by
  unfold rieszPotential
  simp only [hs.ne', ↓reduceIte]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _)]
  ring

/-- Scaling of the iterated derivative: reduction to the unit sphere. -/
theorem norm_iteratedFDeriv_rieszPotential_le_unit {s : ℝ} (hs : 0 < s) (k : ℕ) {x : Pos d}
    (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ k (rieszPotential s) x‖ ≤
      ‖x‖ ^ (-s - (k : ℝ)) * ‖iteratedFDeriv ℝ k (rieszPotential s) (‖x‖⁻¹ • x)‖ := by
  set c : ℝ := ‖x‖ with hcdef
  have hc : 0 < c := norm_pos_iff.2 hx
  let g : Pos d ≃L[ℝ] Pos d :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))
  have hg : ∀ y, g y = c⁻¹ • y := fun y => by
    simp [g, ContinuousLinearEquiv.smulLeft_apply_apply]
  have hgnorm : ‖(g : Pos d →L[ℝ] Pos d)‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun y => ?_
    rw [ContinuousLinearEquiv.coe_coe, hg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
  have hfun : (rieszPotential (d := d) s ∘ g) = fun y => c ^ s • rieszPotential (d := d) s y := by
    funext y
    simp only [Function.comp_apply, hg, smul_eq_mul]
    rw [rieszPotential_smul hs (inv_pos.2 hc), Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]
  have hca : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszPotential (d := d) s) x :=
    (contDiffOn_rieszPotential hs).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have hck : ContDiffAt ℝ (k : WithTop ℕ∞) (rieszPotential (d := d) s) x :=
    hca.of_le (by exact_mod_cast le_top)
  have h1 := g.iteratedFDerivWithin_comp_right (rieszPotential (d := d) s) uniqueDiffOn_univ
    (x := x) (mem_univ _) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hfun,
    iteratedFDeriv_const_smul_apply' hck] at h1
  have hgx : g x = c⁻¹ • x := hg x
  rw [hgx] at h1
  have h2 : iteratedFDeriv ℝ k (rieszPotential (d := d) s) x =
      c ^ (-s) • ((iteratedFDeriv ℝ k (rieszPotential (d := d) s) (c⁻¹ • x)).compContinuousLinearMap
        fun _ => (g : Pos d →L[ℝ] Pos d)) := by
    rw [← h1, smul_smul, ← Real.rpow_add hc, show -s + s = 0 by ring, Real.rpow_zero, one_smul]
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hc.le _)]
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (rieszPotential (d := d) s) (c⁻¹ • x)) (fun _ : Fin k => (g : Pos d →L[ℝ] Pos d))
  have h4 : ∏ _i : Fin k, ‖(g : Pos d →L[ℝ] Pos d)‖ ≤ (c⁻¹) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hgnorm k
  have h5 : c ^ (-s - (k : ℝ)) = c ^ (-s) * (c⁻¹) ^ k := by
    rw [Real.rpow_sub hc, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have h6 : ‖(iteratedFDeriv ℝ k (rieszPotential (d := d) s) (c⁻¹ • x)).compContinuousLinearMap
      fun _ => (g : Pos d →L[ℝ] Pos d)‖ ≤
      (c⁻¹) ^ k * ‖iteratedFDeriv ℝ k (rieszPotential (d := d) s) (c⁻¹ • x)‖ := by
    refine h3.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  rw [h5, mul_assoc]
  exact mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hc.le _)

/-- **`‖D^k g_s z‖ ≤ K ‖z‖^(-s-k)`** for every order `k` (`z ≠ 0`, `0 < s`). -/
theorem norm_iteratedFDeriv_rieszPotential_le {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Pos d, z ≠ 0 →
      ‖iteratedFDeriv ℝ k (rieszPotential s) z‖ ≤ K * ‖z‖ ^ (-s - (k : ℝ)) := by
  have hopen : IsOpen ({(0 : Pos d)}ᶜ : Set (Pos d)) := isOpen_compl_singleton
  have hcon : ContinuousOn (iteratedFDeriv ℝ k (rieszPotential (d := d) s)) {(0 : Pos d)}ᶜ := by
    have h := (contDiffOn_rieszPotential (d := d) hs).continuousOn_iteratedFDerivWithin
      (m := k) (by exact_mod_cast le_top) hopen.uniqueDiffOn
    exact h.congr (iteratedFDerivWithin_of_isOpen k hopen).symm
  have hsph : sphere (0 : Pos d) 1 ⊆ {(0 : Pos d)}ᶜ := by
    intro y hy h0
    rw [mem_sphere_zero_iff_norm] at hy
    have : y = 0 := h0
    rw [this, norm_zero] at hy
    exact zero_ne_one hy
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_sphere (0 : Pos d) 1)
    (hcon.mono hsph)
  have hC0 : ∀ z : Pos d, z ≠ 0 → ‖iteratedFDeriv ℝ k (rieszPotential s) (‖z‖⁻¹ • z)‖ ≤ max C 0 := by
    intro z hz
    refine (hC _ ?_).trans (le_max_left _ _)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  calc ‖iteratedFDeriv ℝ k (rieszPotential s) z‖
      ≤ ‖z‖ ^ (-s - (k : ℝ)) * ‖iteratedFDeriv ℝ k (rieszPotential s) (‖z‖⁻¹ • z)‖ :=
        norm_iteratedFDeriv_rieszPotential_le_unit hs k hz
    _ ≤ ‖z‖ ^ (-s - (k : ℝ)) * max C 0 :=
        mul_le_mul_of_nonneg_left (hC0 z hz) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = max C 0 * ‖z‖ ^ (-s - (k : ℝ)) := mul_comm _ _

/-- **S-A2 `dkernel_bound`** (plan statement): `g_s` is `C^∞` on `E \ {0}` and, for `k ∈ {0,1,2}`,
`‖D^k g_s z‖ ≤ K ‖z‖^(-s-k)` for all `z ≠ 0`. -/
theorem dkernel_bound {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszPotential (d := d) s) {(0 : Pos d)}ᶜ ∧
    ∀ k : ℕ, k ≤ 2 → ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Pos d, z ≠ 0 →
      ‖iteratedFDeriv ℝ k (rieszPotential s) z‖ ≤ K * ‖z‖ ^ (-s - (k : ℝ)) :=
  ⟨contDiffOn_rieszPotential hs, fun k _ => norm_iteratedFDeriv_rieszPotential_le hs k⟩

end KineticRiesz.Impl.LaneO.Packet
