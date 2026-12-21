module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Tactic.Module

/-!
# th:failure (iv), node Fiv2 (part d2a): per-pair Lebesgue bound (lane F)

Source: sec:jointentropy, l.6434-6440: "each group has `m-1` relative positions at scale
`N^{-1/s}` and the remaining density and the linear changes of variables cost bounded factors per
group". For a pair with centre phase `u` and relative phase `z` (members `u + z`, `u - z`):

* `map_volume_smulFst`: the position rescaling `S_L (x, v) = (L x, v)` on `Phase d`;
* `le_of_map_smulFst_eq`: if `β.map S_L` has density `ρ₀ ≤ M` vanishing off `K₀`, then
  `β ≤ M L^d · volume` on `S_L⁻¹ K₀` (I1-pos supplies `β.map S_L` with `L = N^{1/s}`);
* `map_volume_pm`: `(u, z) ↦ (u + z, u - z)` multiplies Lebesgue measure by `2^{-2d}`;
* `prod_map_pm_le`: the law of `(u + z, u - z)` for independent `u`, `z` with Lebesgue bounds
  `c₁` on `U`, `c₂` on `K`, is at most `c₁ c₂ 2^{-2d} · volume` on the image of `U × K`.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Module
open scoped ENNReal

variable {d : ℕ}

/-- Position rescaling `(x, v) ↦ (L x, v)` on the phase space. -/
@[expose] def smulFst (L : ℝ) (z : Phase d) : Phase d := (L • z.1, z.2)

theorem measurable_smulFst (L : ℝ) : Measurable (smulFst (d := d) L) :=
  (measurable_const_smul L |>.comp measurable_fst).prodMk measurable_snd

theorem map_volume_smulFst {L : ℝ} (hL : 0 < L) :
    (volume : Measure (Phase d)).map (smulFst L) = ENNReal.ofReal (L ^ d)⁻¹ • volume := by
  have h1 : smulFst (d := d) L = Prod.map (fun x : Pos d => L • x) id := rfl
  rw [h1, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (measurable_const_smul L) measurable_id,
    Measure.map_addHaar_smul _ hL.ne', Measure.map_id, Measure.prod_smul_left, finrank_euclideanSpace_fin,
    abs_inv, abs_of_pos (pow_pos hL d)]

theorem le_of_map_smulFst_eq {β : Measure (Phase d)} {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {ρ₀ : Phase d → ℝ} {K₀ : Set (Phase d)} (hK₀ : MeasurableSet K₀) (hρM : ∀ z, ρ₀ z ≤ M)
    (hρK : ∀ z ∉ K₀, ρ₀ z = 0)
    (hβ : β.map (smulFst L) = volume.withDensity fun z => ENNReal.ofReal (ρ₀ z)) :
    ∀ A, MeasurableSet A →
      β A ≤ ENNReal.ofReal (M * L ^ d) * volume (A ∩ smulFst L ⁻¹' K₀) := by
  intro A hA
  have hinv : ∀ z : Phase d, smulFst L⁻¹ (smulFst L z) = z := fun z => by
    simp [smulFst, smul_smul, inv_mul_cancel₀ hL.ne']
  have hinv' : ∀ z : Phase d, smulFst L (smulFst L⁻¹ z) = z := fun z => by
    simp [smulFst, smul_smul, mul_inv_cancel₀ hL.ne']
  have hβ' : β = (β.map (smulFst L)).map (smulFst L⁻¹) := by
    rw [Measure.map_map (measurable_smulFst _) (measurable_smulFst _)]
    conv_lhs => rw [← Measure.map_id (μ := β)]
    congr 1; funext z; exact (hinv z).symm
  have hpre : MeasurableSet (smulFst L⁻¹ ⁻¹' A) := measurable_smulFst _ hA
  rw [hβ', Measure.map_apply (measurable_smulFst _) hA, hβ, withDensity_apply _ hpre]
  calc ∫⁻ z in smulFst L⁻¹ ⁻¹' A, ENNReal.ofReal (ρ₀ z)
      ≤ ∫⁻ z in smulFst L⁻¹ ⁻¹' A, K₀.indicator (fun _ => ENNReal.ofReal M) z := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ K₀
        · rw [indicator_of_mem hz]; exact ENNReal.ofReal_le_ofReal (hρM z)
        · rw [indicator_of_notMem hz, hρK z hz, ENNReal.ofReal_zero]
    _ = ENNReal.ofReal M * volume (smulFst L⁻¹ ⁻¹' (A ∩ smulFst L ⁻¹' K₀)) := by
        rw [lintegral_indicator_const hK₀, Measure.restrict_apply hK₀]
        congr 2
        ext z; simp only [mem_inter_iff, mem_preimage, hinv']; exact and_comm
    _ = ENNReal.ofReal (M * L ^ d) * volume (A ∩ smulFst L ⁻¹' K₀) := by
        rw [← Measure.map_apply (measurable_smulFst _) (hA.inter (measurable_smulFst _ hK₀)),
          map_volume_smulFst (inv_pos.2 hL), Measure.smul_apply, smul_eq_mul, ← mul_assoc,
          inv_pow, inv_inv, ← ENNReal.ofReal_mul hM]

/-- Members of a pair from centre and relative phase: `(u, z) ↦ (u + z, u - z)`. -/
@[expose] def pmMap (p : Phase d × Phase d) : Phase d × Phase d := (p.1 + p.2, p.1 - p.2)

/-- Inverse of `pmMap`: centre and relative phase of a pair. -/
@[expose] def pmInv (q : Phase d × Phase d) : Phase d × Phase d :=
  ((2 : ℝ)⁻¹ • (q.1 + q.2), (2 : ℝ)⁻¹ • (q.1 - q.2))

theorem measurable_pmMap : Measurable (pmMap (d := d)) :=
  (measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)

theorem measurable_pmInv : Measurable (pmInv (d := d)) :=
  ((measurable_const_smul (2 : ℝ)⁻¹).comp (measurable_fst.add measurable_snd)).prodMk
    ((measurable_const_smul (2 : ℝ)⁻¹).comp (measurable_fst.sub measurable_snd))

theorem pmInv_pmMap (p : Phase d × Phase d) : pmInv (pmMap p) = p := by
  refine Prod.ext ?_ ?_ <;> simp only [pmInv, pmMap] <;> module

theorem map_volume_pm :
    (volume : Measure (Phase d × Phase d)).map pmMap =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d))⁻¹ • volume := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hcomp : pmMap (d := d) = (fun z : Phase d × Phase d => (z.1, z.1 + z.2)) ∘
      Prod.map id (fun z : Phase d => (-2 : ℝ) • z) ∘ (fun z : Phase d × Phase d => (z.1 + z.2, z.2)) := by
    funext p
    refine Prod.ext ?_ ?_ <;> simp only [pmMap, Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
    module
  have hm1 : Measurable (fun z : Phase d × Phase d => (z.1 + z.2, z.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  have hm2 : Measurable (Prod.map id (fun z : Phase d => (-2 : ℝ) • z)) :=
    (measurable_id (α := Phase d)).prodMap (measurable_const_smul (-2 : ℝ))
  have hm3 : Measurable (fun z : Phase d × Phase d => (z.1, z.1 + z.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  rw [hcomp, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, Measure.volume_eq_prod,
    (measurePreserving_add_prod (volume : Measure (Phase d)) volume).map_eq,
    ← Measure.map_prod_map _ _ measurable_id (measurable_const_smul _), Measure.map_id,
    Measure.map_addHaar_smul _ (by norm_num : (-2 : ℝ) ≠ 0), Measure.prod_smul_right,
    Measure.map_smul, (measurePreserving_prod_add (volume : Measure (Phase d)) volume).map_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_two, two_mul]
  exact hm3.aemeasurable

/-- Law of the pair `(u + z, u - z)` for independent `u`, `z` with Lebesgue bounds. -/
theorem prod_map_pm_le (α β : Measure (Phase d)) [SFinite α] [SFinite β] {U K : Set (Phase d)}
    (hU : MeasurableSet U) (hK : MeasurableSet K) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hα : ∀ A, MeasurableSet A → α A ≤ ENNReal.ofReal c₁ * volume (A ∩ U))
    (hβ : ∀ A, MeasurableSet A → β A ≤ ENNReal.ofReal c₂ * volume (A ∩ K)) :
    ∀ A, MeasurableSet A → (α.prod β).map pmMap A ≤
      ENNReal.ofReal (c₁ * c₂ / 2 ^ (2 * d)) * volume (A ∩ pmInv ⁻¹' (U ×ˢ K)) := by
  intro A hA
  have hα' : α ≤ c₁.toNNReal • (volume : Measure (Phase d)).restrict U := Measure.le_iff.2 fun B hB => by
    rw [Measure.smul_apply, Measure.restrict_apply hB, ENNReal.smul_def, smul_eq_mul]; exact hα B hB
  have hβ' : β ≤ c₂.toNNReal • (volume : Measure (Phase d)).restrict K := Measure.le_iff.2 fun B hB => by
    rw [Measure.smul_apply, Measure.restrict_apply hB, ENNReal.smul_def, smul_eq_mul]; exact hβ B hB
  have hUK : MeasurableSet (pmInv ⁻¹' (U ×ˢ K) : Set (Phase d × Phase d)) :=
    measurable_pmInv (hU.prod hK)
  have hpre : pmMap ⁻¹' A ∩ U ×ˢ K = pmMap ⁻¹' (A ∩ pmInv ⁻¹' (U ×ˢ K)) := by
    ext p; simp only [mem_inter_iff, mem_preimage, pmInv_pmMap]
  rw [Measure.map_apply measurable_pmMap hA]
  calc (α.prod β) (pmMap ⁻¹' A)
      ≤ ((c₁.toNNReal • (volume : Measure (Phase d)).restrict U).prod
          (c₂.toNNReal • (volume : Measure (Phase d)).restrict K)) (pmMap ⁻¹' A) :=
        Measure.prod_mono hα' hβ' _
    _ = ENNReal.ofReal c₁ * ENNReal.ofReal c₂ * volume (pmMap ⁻¹' A ∩ U ×ˢ K) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
          Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (measurable_pmMap hA),
          ← Measure.volume_eq_prod, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
          ← mul_assoc]
        rfl
    _ = ENNReal.ofReal (c₁ * c₂ / 2 ^ (2 * d)) * volume (A ∩ pmInv ⁻¹' (U ×ˢ K)) := by
        rw [hpre, ← Measure.map_apply measurable_pmMap (hA.inter hUK), map_volume_pm,
          Measure.smul_apply, smul_eq_mul, ← mul_assoc, div_eq_mul_inv,
          ENNReal.ofReal_mul (mul_nonneg hc₁ hc₂), ENNReal.ofReal_mul hc₁]

end KineticRiesz.Impl.LaneG.FailEnt
