module

public import KineticRiesz.Impl.LaneG.FailEntVol

/-!
# th:failure (iv), node Fiv2 (part d5-1): the triple change of variables (lane F)

Source: sec:jointentropy, l.6434-6447 (triples, `m = 3`): the central phase of a triple is
`(u + Y₀, u + Y₁, u - Y₀ - Y₁)` (centre/boost `u`, internal phase in the mean-zero coordinates
`meanZeroLift`); this linear map has Jacobian `3^{2d}` on phase vectors (`9` for `d = 1`; the
position rescaling by `c = (λ/N)^{1/s}` contributes the remaining `c^{2d}`, see FailEntTriple).

* `triMap (u, (a, b)) = (u + a, (u + b, u - a - b))`, `triInv` its inverse;
* `map_volume_triMap`: `volume.map triMap = 3^{-2d} • volume` (two shears as a skew product, a
  scaling of the first factor by `3`, a shear back, and a permutation of factors);
* `volume_triInv_preimage`: `vol(triInv⁻¹' X) = 3^{2d} vol X`;
* `prod_map_tri_le`: Lebesgue bounds for independent `u` and `(a, b)` give a Lebesgue bound for
  the law of `triMap (u, (a, b))` on `triInv⁻¹' (U ×ˢ K)`;
* `cfg3Equiv`: `Config d 3 ≃ᵐ Phase d × (Phase d × Phase d)`, `Z ↦ (Z 0, (Z 1, Z 2))`, volume
  preserving.

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Module KineticRiesz KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

/-- Shortcut (instance search does not find the nested product unaided); the value is the
standard product instance, so it agrees definitionally with `Measure.prod.measureSpace`. -/
local instance instMeasureSpacePhase3 : MeasureSpace (Phase d × (Phase d × Phase d)) :=
  Measure.prod.measureSpace

/-- Members of a triple from centre/boost `u` and internal phases `a, b`. -/
@[expose] def triMap (p : Phase d × (Phase d × Phase d)) : Phase d × (Phase d × Phase d) :=
  (p.1 + p.2.1, (p.1 + p.2.2, p.1 - p.2.1 - p.2.2))

/-- Inverse of `triMap`. -/
@[expose] def triInv (q : Phase d × (Phase d × Phase d)) : Phase d × (Phase d × Phase d) :=
  ((3 : ℝ)⁻¹ • (q.1 + q.2.1 + q.2.2),
    (q.1 - (3 : ℝ)⁻¹ • (q.1 + q.2.1 + q.2.2), q.2.1 - (3 : ℝ)⁻¹ • (q.1 + q.2.1 + q.2.2)))

theorem measurable_triMap : Measurable (triMap (d := d)) := by
  unfold triMap; fun_prop

theorem measurable_triInv : Measurable (triInv (d := d)) := by
  unfold triInv; fun_prop

theorem triInv_triMap (p : Phase d × (Phase d × Phase d)) : triInv (triMap p) = p := by
  obtain ⟨u, a, b⟩ := p
  simp only [triInv, triMap]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> module

theorem map_volume_triMap :
    (volume : Measure (Phase d × (Phase d × Phase d))).map triMap =
      ENNReal.ofReal ((3 : ℝ) ^ (2 * d))⁻¹ • volume := by
  set μ : Measure (Phase d) := volume with hμ
  have : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hV : (volume : Measure (Phase d × (Phase d × Phase d))) = μ.prod (μ.prod μ) := rfl
  -- G : (u, w) ↦ (u, w + (u, u)), measure preserving (skew product)
  have hG : MeasurePreserving (fun p : Phase d × (Phase d × Phase d) => (p.1, p.2 + (p.1, p.1)))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (MeasurePreserving.id μ).skew_product (g := fun u w => w + (u, u)) (by fun_prop)
      (ae_of_all _ fun u => map_add_right_eq_self _ _)
  -- S : (x, w) ↦ (3 x, w)
  have hSm : Measurable (Prod.map (fun x : Phase d => (3 : ℝ) • x) (id : Phase d × Phase d → _)) :=
    (measurable_const_smul (3 : ℝ)).prodMap measurable_id
  have hS : (μ.prod (μ.prod μ)).map (Prod.map (fun x : Phase d => (3 : ℝ) • x) id) =
      ENNReal.ofReal ((3 : ℝ) ^ (2 * d))⁻¹ • μ.prod (μ.prod μ) := by
    rw [← Measure.map_prod_map _ _ (measurable_const_smul (3 : ℝ)) measurable_id, Measure.map_id,
      hμ, Measure.map_addHaar_smul _ (by norm_num : (3 : ℝ) ≠ 0), Measure.prod_smul_left,
      Module.finrank_prod, finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      two_mul]
  -- F : (x, w) ↦ (x - w.1 - w.2, w), measure preserving
  have hF0 : MeasurePreserving (fun p : (Phase d × Phase d) × Phase d => (p.1, p.2 - p.1.1 - p.1.2))
      ((μ.prod μ).prod μ) ((μ.prod μ).prod μ) :=
    (MeasurePreserving.id (μ.prod μ)).skew_product (g := fun w x => x - w.1 - w.2) (by fun_prop)
      (ae_of_all _ fun w => by
        have : (fun x : Phase d => x - w.1 - w.2) = fun x => x + (-(w.1 + w.2)) := by
          funext x; abel
        rw [this]; exact map_add_right_eq_self _ _)
  have hF : MeasurePreserving (fun p : Phase d × (Phase d × Phase d) => (p.1 - p.2.1 - p.2.2, p.2))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (Measure.measurePreserving_swap.comp hF0).comp Measure.measurePreserving_swap
  -- P : (x, (p, q)) ↦ (p, (q, x)), measure preserving
  have hP : MeasurePreserving (fun p : Phase d × (Phase d × Phase d) => (p.2.1, (p.2.2, p.1)))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap
  have hcomp : triMap (d := d) = ((fun p : Phase d × (Phase d × Phase d) => (p.2.1, (p.2.2, p.1))) ∘
      (fun p : Phase d × (Phase d × Phase d) => (p.1 - p.2.1 - p.2.2, p.2))) ∘
      (Prod.map (fun x : Phase d => (3 : ℝ) • x) id ∘
      (fun p : Phase d × (Phase d × Phase d) => (p.1, p.2 + (p.1, p.1)))) := by
    funext p
    obtain ⟨u, a, b⟩ := p
    simp only [triMap, Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Prod.fst_add,
      Prod.snd_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> module
  rw [hcomp, hV, ← Measure.map_map (hP.measurable.comp hF.measurable) (hSm.comp hG.measurable),
    ← Measure.map_map hSm hG.measurable, hG.map_eq, hS, Measure.map_smul,
    (hP.comp hF).map_eq]
  exact (hP.comp hF).measurable.aemeasurable

theorem volume_triInv_preimage {X : Set (Phase d × (Phase d × Phase d))} (hX : MeasurableSet X) :
    volume (triInv ⁻¹' X) = ENNReal.ofReal ((3 : ℝ) ^ (2 * d)) * volume X := by
  have h := congrArg (fun μ : Measure (Phase d × (Phase d × Phase d)) => μ (triInv ⁻¹' X))
    (map_volume_triMap (d := d))
  rw [Measure.map_apply measurable_triMap (measurable_triInv hX), Measure.smul_apply, smul_eq_mul,
    ← preimage_comp] at h
  have hid : triInv ∘ triMap (d := d) = id := funext triInv_triMap
  rw [hid, preimage_id] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- Law of the triple `triMap (u, w)` for independent `u`, `w` with Lebesgue bounds. -/
theorem prod_map_tri_le (α : Measure (Phase d)) (β : Measure (Phase d × Phase d)) [SFinite α]
    [SFinite β] {U : Set (Phase d)} {K : Set (Phase d × Phase d)} (hU : MeasurableSet U)
    (hK : MeasurableSet K) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hα : ∀ A, MeasurableSet A → α A ≤ ENNReal.ofReal c₁ * volume (A ∩ U))
    (hβ : ∀ A, MeasurableSet A → β A ≤ ENNReal.ofReal c₂ * volume (A ∩ K)) :
    ∀ A, MeasurableSet A → (α.prod β).map triMap A ≤
      ENNReal.ofReal (c₁ * c₂ / 3 ^ (2 * d)) * volume (A ∩ triInv ⁻¹' (U ×ˢ K)) := by
  intro A hA
  have hα' : α ≤ c₁.toNNReal • (volume : Measure (Phase d)).restrict U := Measure.le_iff.2 fun B hB => by
    rw [Measure.smul_apply, Measure.restrict_apply hB, ENNReal.smul_def, smul_eq_mul]; exact hα B hB
  have hβ' : β ≤ c₂.toNNReal • (volume : Measure (Phase d × Phase d)).restrict K :=
    Measure.le_iff.2 fun B hB => by
      rw [Measure.smul_apply, Measure.restrict_apply hB, ENNReal.smul_def, smul_eq_mul]; exact hβ B hB
  have hUK : MeasurableSet (triInv ⁻¹' (U ×ˢ K) : Set (Phase d × (Phase d × Phase d))) :=
    measurable_triInv (hU.prod hK)
  have hpre : triMap ⁻¹' A ∩ U ×ˢ K = triMap ⁻¹' (A ∩ triInv ⁻¹' (U ×ˢ K)) := by
    ext p; simp only [mem_inter_iff, mem_preimage, triInv_triMap]
  rw [Measure.map_apply measurable_triMap hA]
  calc (α.prod β) (triMap ⁻¹' A)
      ≤ ((c₁.toNNReal • (volume : Measure (Phase d)).restrict U).prod
          (c₂.toNNReal • (volume : Measure (Phase d × Phase d)).restrict K)) (triMap ⁻¹' A) :=
        Measure.prod_mono hα' hβ' _
    _ = ENNReal.ofReal c₁ * ENNReal.ofReal c₂ * volume (triMap ⁻¹' A ∩ U ×ˢ K) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
          Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (measurable_triMap hA),
          ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        rfl
    _ = ENNReal.ofReal (c₁ * c₂ / 3 ^ (2 * d)) * volume (A ∩ triInv ⁻¹' (U ×ˢ K)) := by
        rw [hpre, ← Measure.map_apply measurable_triMap (hA.inter hUK), map_volume_triMap,
          Measure.smul_apply, smul_eq_mul, ← mul_assoc, div_eq_mul_inv,
          ENNReal.ofReal_mul (mul_nonneg hc₁ hc₂), ENNReal.ofReal_mul hc₁]

/-- `Config d 3 ≃ᵐ Phase d × (Phase d × Phase d)`, `Z ↦ (Z 0, (Z 1, Z 2))`. -/
@[expose] def cfg3Equiv : Config d 3 ≃ᵐ Phase d × (Phase d × Phase d) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Phase d) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.finTwoArrow)

theorem cfg3Equiv_apply (Z : Config d 3) : cfg3Equiv Z = (Z 0, (Z 1, Z 2)) := rfl

theorem cfg3Equiv_symm_apply (p : Phase d × (Phase d × Phase d)) :
    cfg3Equiv.symm p = ![p.1, p.2.1, p.2.2] := by
  apply cfg3Equiv.injective
  rw [MeasurableEquiv.apply_symm_apply, cfg3Equiv_apply]
  rfl

theorem measurePreserving_cfg3Equiv :
    MeasurePreserving (cfg3Equiv (d := d)) volume volume := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  exact ((MeasurePreserving.id (volume : Measure (Phase d))).prod
    (volume_preserving_finTwoArrow (Phase d))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Phase d) 0)

end KineticRiesz.Impl.LaneG.FailEnt
