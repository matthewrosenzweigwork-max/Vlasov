module

public import KineticRiesz.Impl.LaneD.PairLaw
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# th:failure (i), I1-pos step L5 (Fi3b): no volume compression of the central-phase map

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (session 14, L5); route PRD-55,
binding note N2.

The pair parameter law lives on `ℝ × S × S × ℝ`. Thickening each sphere factor by radii in `(0,1)`
(`toSphere_apply'`) dominates it by a bounded multiple of the image of Lebesgue measure on the
punctured-ball product `W` under the radial projection `nrmX` (T1-T3). A map `Φ` with a Lipschitz left
inverse on a compact set `Q` carrying the law then pushes the law forward to a measure bounded by a
multiple of Lebesgue measure (T4): on the outer measure, `nrmX⁻¹(Φ⁻¹E ∩ Q) ∩ W` lies in a Lipschitz
image of `(Φ '' Q ∩ E) × [0,1]²`, and Hausdorff measure of top dimension is a finite positive multiple
of every add-Haar measure on a finite-dimensional normed space (the sup-norm products used here).

* `toSphere_map_val`, `capLaw_le`, `pairParamLaw_le`;
* `exists_image_le` (Lipschitz images, Hausdorff/Haar comparison);
* `map_le_of_lip_inverse` (the L5 bound `μ.map Φ ≤ C • volume`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairDensity

open MeasureTheory Measure Set Metric Filter KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal Pointwise

variable {d : ℕ}

/-- Radial projection. -/
@[expose] def nrm (x : Pos d) : Pos d := ‖x‖⁻¹ • x

theorem measurable_nrm : Measurable (nrm (d := d)) :=
  (measurable_norm.inv).smul measurable_id

/-- The punctured unit ball. -/
@[expose] def pball (d : ℕ) : Set (Pos d) := ball 0 1 \ {0}

theorem measurableSet_pball : MeasurableSet (pball d) :=
  measurableSet_ball.diff (measurableSet_singleton 0)

theorem smul_nrm {x : Pos d} (hx : x ≠ 0) : ‖x‖ • nrm x = x := by
  rw [nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

theorem smul_sphere_eq (U : Set (Pos d)) :
    Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : Pos d) 1 → Pos d) ''
        (((↑) : sphere (0 : Pos d) 1 → Pos d) ⁻¹' U)) = nrm ⁻¹' U ∩ pball d := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨z, hzU, rfl⟩, rfl⟩
    have hz : ‖(z : Pos d)‖ = 1 := norm_eq_of_mem_sphere z
    have hnx : ‖r • (z : Pos d)‖ = r := by
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg hr.1.le]
    refine ⟨?_, ?_, ?_⟩
    · show nrm (r • (z : Pos d)) ∈ U
      rw [nrm, hnx, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
      exact hzU
    · rw [mem_ball_zero_iff, hnx]
      exact hr.2
    · intro h0
      have h0' : r • (z : Pos d) = 0 := h0
      have := congrArg norm h0'
      rw [hnx, norm_zero] at this
      exact hr.1.ne' this
  · rintro ⟨hU, hb, h0⟩
    have hx0 : x ≠ 0 := h0
    have hn : ‖nrm x‖ = 1 := by
      rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    refine ⟨‖x‖, ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hb⟩, nrm x,
      ⟨⟨nrm x, mem_sphere_zero_iff_norm.2 hn⟩, hU, rfl⟩, smul_nrm hx0⟩

/-- **T1.** Surface measure on the unit sphere is the radial projection of Lebesgue measure on the
punctured unit ball, times the dimension. -/
theorem toSphere_map_val :
    ((volume : Measure (Pos d)).toSphere).map ((↑) : sphere (0 : Pos d) 1 → Pos d) =
      (Module.finrank ℝ (Pos d) : ℝ≥0∞) •
        ((volume : Measure (Pos d)).restrict (pball d)).map nrm := by
  ext U hU
  rw [Measure.map_apply measurable_subtype_coe hU,
    Measure.toSphere_apply' _ (measurable_subtype_coe hU), Measure.smul_apply,
    Measure.map_apply measurable_nrm hU, Measure.restrict_apply (measurable_nrm hU),
    smul_sphere_eq, smul_eq_mul]

/-- **T2.** The cap law with a density bounded by `M` is dominated by the projected ball measure. -/
theorem capLaw_le {g : Pos d → ℝ} {M : ℝ} (hgM : ∀ x, g x ≤ M) :
    (((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val ≤
      (ENNReal.ofReal M * Module.finrank ℝ (Pos d)) •
        ((volume : Measure (Pos d)).restrict (pball d)).map nrm := by
  have h1 : ((volume : Measure (Pos d)).toSphere).withDensity (fun n => ENNReal.ofReal (g n)) ≤
      ENNReal.ofReal M • (volume : Measure (Pos d)).toSphere := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hgM n))
  calc _ ≤ (ENNReal.ofReal M • (volume : Measure (Pos d)).toSphere).map Subtype.val :=
        Measure.map_mono h1 measurable_subtype_coe
    _ = _ := by
      rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable, toSphere_map_val, smul_smul]

theorem srcS_nrm (x : Pos d) : srcS d (nrm x) = nrm (srcS d x) := by
  simp [nrm]

theorem preimage_srcS_pball : (srcS d) ⁻¹' pball d = pball d := by
  ext x
  simp [pball]

/-- The projected ball measure is invariant under the source isometry `S`. -/
theorem map_pball_srcS :
    (((volume : Measure (Pos d)).restrict (pball d)).map nrm).map (srcS d) =
      ((volume : Measure (Pos d)).restrict (pball d)).map nrm := by
  have hS : Measurable (srcS d) := (srcS d).continuous.measurable
  have hA : ((volume : Measure (Pos d)).restrict (pball d)).map (srcS d) =
      (volume : Measure (Pos d)).restrict (pball d) := by
    have := ((srcS d).measurePreserving.restrict_preimage (measurableSet_pball (d := d))).map_eq
    rwa [preimage_srcS_pball] at this
  rw [Measure.map_map hS measurable_nrm]
  have hc : (srcS d) ∘ nrm = nrm ∘ (srcS d) := funext srcS_nrm
  rw [hc, ← Measure.map_map measurable_nrm hS, hA]

theorem capLaw_srcS_le {g : Pos d → ℝ} {M : ℝ} (hgM : ∀ x, g x ≤ M) :
    ((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val).map (srcS d) ≤
      (ENNReal.ofReal M * Module.finrank ℝ (Pos d)) •
        ((volume : Measure (Pos d)).restrict (pball d)).map nrm := by
  calc _ ≤ ((ENNReal.ofReal M * Module.finrank ℝ (Pos d)) •
        ((volume : Measure (Pos d)).restrict (pball d)).map nrm).map (srcS d) :=
        Measure.map_mono (capLaw_le hgM) (srcS d).continuous.measurable
    _ = _ := by
      rw [Measure.map_smul _ (srcS d).continuous.measurable.aemeasurable, map_pball_srcS]

theorem withDensity_le_const {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x, f x ≤ M) :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal M • (volume : Measure ℝ) := by
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hf x))

theorem prod_le_prod' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ μ' : Measure α}
    {ν ν' : Measure β} [SFinite ν] [SFinite ν'] (h1 : μ ≤ μ') (h2 : ν ≤ ν') :
    μ.prod ν ≤ μ'.prod ν' := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.prod_apply hs, Measure.prod_apply hs]
  exact lintegral_mono' h1 fun x => Measure.le_iff'.1 h2 _

/-- Radial projection of both sphere factors of the parameter space. -/
@[expose] def nrmX (x : ℝ × Pos d × Pos d × ℝ) : ℝ × Pos d × Pos d × ℝ :=
  (x.1, nrm x.2.1, nrm x.2.2.1, x.2.2.2)

theorem measurable_nrmX : Measurable (nrmX (d := d)) :=
  measurable_fst.prodMk ((measurable_nrm.comp (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_nrm.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))

/-- The thickened parameter set. -/
@[expose] def wSet (d : ℕ) : Set (ℝ × Pos d × Pos d × ℝ) := univ ×ˢ (pball d ×ˢ (pball d ×ˢ univ))

theorem measurableSet_wSet : MeasurableSet (wSet d) :=
  MeasurableSet.univ.prod (measurableSet_pball.prod (measurableSet_pball.prod MeasurableSet.univ))

/-- **T3.** The pair parameter law is dominated by a bounded multiple of the projected Lebesgue
measure of `W` (bounded `π`, `ϑ`, `g` only). -/
theorem pairParamLaw_le {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {M Mg : ℝ} (hπ : ∀ x, π x ≤ M)
    (hϑ : ∀ x, ϑ x ≤ M) (hg : ∀ x, g x ≤ Mg) :
    pairParamLaw π ϑ g ≤
      (ENNReal.ofReal M * ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) *
        ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) * ENNReal.ofReal M))) •
        ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX := by
  have hW : ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX =
      ((volume : Measure ℝ).map id).prod
        ((((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
          ((((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
            ((volume : Measure ℝ).map id))) := by
    rw [Measure.map_prod_map _ _ measurable_nrm measurable_id,
      Measure.map_prod_map _ _ measurable_nrm (measurable_nrm.prodMap measurable_id),
      Measure.map_prod_map _ _ measurable_id
        (measurable_nrm.prodMap (measurable_nrm.prodMap measurable_id))]
    have hv : (volume : Measure ℝ) = (volume : Measure ℝ).restrict univ := Measure.restrict_univ.symm
    rw [hv, Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
    rfl
  rw [hW, Measure.map_id]
  unfold pairParamLaw
  have : SFinite (((((volume : Measure (Pos d)).toSphere).withDensity fun n =>
      ENNReal.ofReal (g n)).map Subtype.val).map (srcS d) |>.prod
        ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))) := inferInstance
  have : SFinite ((((volume : Measure (Pos d)).toSphere).withDensity fun n =>
      ENNReal.ofReal (g n)).map Subtype.val |>.prod
      (((((volume : Measure (Pos d)).toSphere).withDensity fun n =>
      ENNReal.ofReal (g n)).map Subtype.val).map (srcS d) |>.prod
        ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x)))) := inferInstance
  calc _ ≤ (ENNReal.ofReal M • (volume : Measure ℝ)).prod
        (((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) •
            ((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
          (((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) •
              ((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
            (ENNReal.ofReal M • (volume : Measure ℝ)))) :=
        prod_le_prod' (withDensity_le_const hπ)
          (prod_le_prod' (capLaw_le hg) (prod_le_prod' (capLaw_srcS_le hg) (withDensity_le_const hϑ)))
    _ = _ := by
      simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      congr 1
      ring

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every add-Haar measure is at most a finite multiple of top-dimensional Hausdorff measure. -/
theorem exists_le_hausdorff (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ s, μ s ≤ c * μH[Module.finrank ℝ E] s := by
  refine ⟨Measure.addHaarScalarFactor μ μH[Module.finrank ℝ E], ENNReal.coe_ne_top, fun s => ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ (μH[Module.finrank ℝ E] : Measure E)]
  rw [Measure.smul_apply]
  rfl

/-- Top-dimensional Hausdorff measure is at most a finite multiple of every add-Haar measure. -/
theorem exists_hausdorff_le (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ s, μH[Module.finrank ℝ E] s ≤ c * μ s := by
  refine ⟨Measure.addHaarScalarFactor μH[Module.finrank ℝ E] μ, ENNReal.coe_ne_top, fun s => ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (μH[Module.finrank ℝ E] : Measure E) μ]
  rw [Measure.smul_apply]
  rfl

end Haar

/-- **T4 (N2).** Lipschitz images: `μ (f '' T) ≤ c K^n ν T` for add-Haar `μ`, `ν` on spaces of equal
dimension `n` (outer measure; `T` and `f '' T` need not be measurable). -/
theorem exists_image_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (hXY : Module.finrank ℝ X = Module.finrank ℝ Y) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (K : ℝ≥0) (f : Y → X) (T : Set Y), LipschitzOnWith K f T →
      μ (f '' T) ≤ c * (K : ℝ≥0∞) ^ Module.finrank ℝ X * ν T := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_le_hausdorff μ
  obtain ⟨c₂, hc₂, h₂⟩ := exists_hausdorff_le ν
  refine ⟨c₁ * c₂, ENNReal.mul_ne_top hc₁ hc₂, fun K f T hf => ?_⟩
  have h3 := hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ X : ℝ)) (Nat.cast_nonneg _)
  rw [ENNReal.rpow_natCast] at h3
  have h4 : μH[(Module.finrank ℝ X : ℝ)] T ≤ c₂ * ν T := by
    rw [hXY]
    exact h₂ T
  calc μ (f '' T) ≤ c₁ * μH[(Module.finrank ℝ X : ℝ)] (f '' T) := h₁ _
    _ ≤ c₁ * ((K : ℝ≥0∞) ^ Module.finrank ℝ X * (c₂ * ν T)) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = _ := by ring

theorem finrank_param_eq :
    Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ) = Module.finrank ℝ (Phase d × ℝ × ℝ) := by
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  omega

theorem dist_smul_smul_le {a a' : Pos d} {r ρ R : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ha' : ‖a'‖ ≤ R) :
    dist (r • a) (ρ • a') ≤ dist a a' + R * dist r ρ := by
  rw [dist_eq_norm, dist_eq_norm, Real.dist_eq]
  have he : r • a - ρ • a' = r • (a - a') + (r - ρ) • a' := by
    rw [smul_sub, sub_smul]; abel
  have h1 : |r| * ‖a - a'‖ ≤ 1 * ‖a - a'‖ := by
    gcongr
    rw [abs_of_nonneg hr.1]
    exact hr.2
  have h2 : |r - ρ| * ‖a'‖ ≤ |r - ρ| * R := by gcongr
  calc ‖r • a - ρ • a'‖ ≤ ‖r • (a - a')‖ + ‖(r - ρ) • a'‖ := by rw [he]; exact norm_add_le _ _
    _ = |r| * ‖a - a'‖ + |r - ρ| * ‖a'‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
    _ ≤ ‖a - a'‖ + R * |r - ρ| := by linarith

/-- **L5 (Fi3b), explicit constant.** The constant `c` depends only on `d`: if `Φ` has a
Lipschitz left inverse (constant `L`) on a compact set `Q ⊆ closedBall 0 R` carrying `μ`, and `μ` is
dominated by `C •` the projected Lebesgue measure of `W`, then
`μ.map Φ ≤ (C * (c * (|L| + |R|)₊ ^ n)) • volume`, `n = dim (ℝ × Pos d × Pos d × ℝ)`. -/
theorem exists_map_le_const (d : ℕ) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ (μ : Measure (ℝ × Pos d × Pos d × ℝ)) (Φ : ℝ × Pos d × Pos d × ℝ → Phase d)
      (Q : Set (ℝ × Pos d × Pos d × ℝ)) (L R : ℝ) (C : ℝ≥0∞), IsCompact Q → ContinuousOn Φ Q →
      (∀ q ∈ Q, ∀ q' ∈ Q, dist q q' ≤ L * dist (Φ q) (Φ q')) → (∀ q ∈ Q, ‖q‖ ≤ R) →
      (∀ᵐ q ∂μ, q ∈ Q) →
      μ ≤ C • ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX →
      μ.map Φ ≤ (C * (c * ((Real.toNNReal (|L| + |R|) : ℝ≥0) : ℝ≥0∞) ^
        Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ))) • (volume : Measure (Phase d)) := by
  have iX : (volume : Measure (ℝ × Pos d × Pos d × ℝ)).IsAddHaarMeasure := by
    have i1 : ((volume : Measure (Pos d)).prod (volume : Measure ℝ)).IsAddHaarMeasure :=
      inferInstance
    have i2 : ((volume : Measure (Pos d)).prod
        ((volume : Measure (Pos d)).prod (volume : Measure ℝ))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) _
  have iY : (volume : Measure (Phase d × ℝ × ℝ)).IsAddHaarMeasure := by
    have i1 : ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))).IsAddHaarMeasure :=
      inferInstance
    have i2 : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure := inferInstance
    exact Measure.prod.instIsAddHaarMeasure
      ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))) _
  obtain ⟨c, hc, hcimg⟩ := exists_image_le (volume : Measure (ℝ × Pos d × Pos d × ℝ))
    (volume : Measure (Phase d × ℝ × ℝ)) finrank_param_eq
  refine ⟨c, hc, fun μ Φ Q L R C hQ hΦ hL hR hμQ hμ => ?_⟩
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  have hΦm : AEMeasurable Φ μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμQ]
    exact hΦ.aemeasurable hQm
  have hQ0 : μ Qᶜ = 0 := ae_iff.1 hμQ
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Phase d → ℝ × Pos d × Pos d × ℝ, ψ = Function.invFunOn Φ Q := ⟨_, rfl⟩
  have hψ : ∀ z ∈ Φ '' Q, ψ z ∈ Q ∧ Φ (ψ z) = z := fun z hz => by
    rw [hψdef]
    exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hinj : ∀ q ∈ Q, ∀ q' ∈ Q, Φ q = Φ q' → q = q' := fun q hq q' hq' h => by
    have := hL q hq q' hq'
    rw [h, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  obtain ⟨F, hFdef⟩ : ∃ F : Phase d × ℝ × ℝ → ℝ × Pos d × Pos d × ℝ, F = fun y =>
      ((ψ y.1).1, y.2.1 • (ψ y.1).2.1, y.2.2 • (ψ y.1).2.2.1, (ψ y.1).2.2.2) := ⟨_, rfl⟩
  set T₀ : Set (Phase d × ℝ × ℝ) := (Φ '' Q) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hT₀
  have hB : ∀ y ∈ T₀, ∀ y' ∈ T₀, dist (F y) (F y') ≤ (|L| + |R|) * dist y y' := by
    rintro y ⟨hz, hr, hr'⟩ y' ⟨hz', -, -⟩
    obtain ⟨hq, -⟩ := hψ _ hz
    obtain ⟨hq', hΦq'⟩ := hψ _ hz'
    have hΦq := (hψ _ hz).2
    set D := dist y y'
    have hD1 : dist y.1 y'.1 ≤ D := PairInverse.dist_fst_le' y y'
    have hD2 : dist y.2.1 y'.2.1 ≤ D :=
      (PairInverse.dist_fst_le' y.2 y'.2).trans (PairInverse.dist_snd_le' y y')
    have hD3 : dist y.2.2 y'.2.2 ≤ D :=
      (PairInverse.dist_snd_le' y.2 y'.2).trans (PairInverse.dist_snd_le' y y')
    have hqq : dist (ψ y.1) (ψ y'.1) ≤ |L| * D := by
      have := hL _ hq _ hq'
      rw [hΦq, hΦq'] at this
      exact this.trans (mul_le_mul (le_abs_self L) hD1 dist_nonneg (abs_nonneg L))
    have hRn : ∀ q ∈ Q, ‖q.2.1‖ ≤ |R| ∧ ‖q.2.2.1‖ ≤ |R| := fun q hq => by
      have h0 := (hR q hq).trans (le_abs_self R)
      exact ⟨(norm_fst_le q.2).trans ((norm_snd_le q).trans h0),
        (norm_fst_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans h0))⟩
    have hc1 := PairInverse.dist_fst_le' (ψ y.1) (ψ y'.1)
    have hc2 : dist (ψ y.1).2.1 (ψ y'.1).2.1 ≤ dist (ψ y.1) (ψ y'.1) :=
      (PairInverse.dist_fst_le' _ _).trans (PairInverse.dist_snd_le' _ _)
    have hc3 : dist (ψ y.1).2.2.1 (ψ y'.1).2.2.1 ≤ dist (ψ y.1) (ψ y'.1) :=
      (PairInverse.dist_fst_le' _ _).trans ((PairInverse.dist_snd_le' _ _).trans
        (PairInverse.dist_snd_le' _ _))
    have hc4 : dist (ψ y.1).2.2.2 (ψ y'.1).2.2.2 ≤ dist (ψ y.1) (ψ y'.1) :=
      (PairInverse.dist_snd_le' _ _).trans ((PairInverse.dist_snd_le' _ _).trans
        (PairInverse.dist_snd_le' _ _))
    have hs2 := dist_smul_smul_le (ρ := y'.2.1) (a := (ψ y.1).2.1) hr (hRn _ hq').1
    have hs3 := dist_smul_smul_le (ρ := y'.2.2) (a := (ψ y.1).2.2.1) hr' (hRn _ hq').2
    have hRD2 : |R| * dist y.2.1 y'.2.1 ≤ |R| * D := by gcongr
    have hRD3 : |R| * dist y.2.2 y'.2.2 ≤ |R| * D := by gcongr
    have hDn : 0 ≤ |R| * D := mul_nonneg (abs_nonneg R) dist_nonneg
    rw [hFdef]
    simp only [Prod.dist_eq]
    refine max_le (by nlinarith) (max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith)))
  set K : ℝ≥0 := Real.toNNReal (|L| + |R|)
  have hF : LipschitzOnWith K F T₀ := LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hB y hy y' hy'
  have key : ∀ E : Set (Phase d), MeasurableSet E →
      μ.map Φ E ≤ C * (c * (K : ℝ≥0∞) ^ Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ)) * volume E := by
    intro E hE
    rw [Measure.map_apply_of_aemeasurable hΦm hE]
    have hS : MeasurableSet (Φ ⁻¹' E ∩ Q) := by
      have h := hQm.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hΦ).measurable hE)
      convert h using 1
      ext q
      simp [and_comm]
    set T : Set (Phase d × ℝ × ℝ) := (Φ '' Q ∩ E) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hT
    have hTsub : T ⊆ T₀ := prod_mono inter_subset_left subset_rfl
    have hincl : nrmX ⁻¹' (Φ ⁻¹' E ∩ Q) ∩ wSet d ⊆ F '' T := by
      rintro x ⟨⟨hxE, hxQ⟩, -, hx2, hx3, -⟩
      have hx2' : x.2.1 ≠ 0 := hx2.2
      have hx3' : x.2.2.1 ≠ 0 := hx3.2
      refine ⟨(Φ (nrmX x), ‖x.2.1‖, ‖x.2.2.1‖), ⟨⟨mem_image_of_mem Φ hxQ, hxE⟩,
        ⟨norm_nonneg _, (mem_ball_zero_iff.1 hx2.1).le⟩,
        ⟨norm_nonneg _, (mem_ball_zero_iff.1 hx3.1).le⟩⟩, ?_⟩
      have hψq : ψ (Φ (nrmX x)) = nrmX x := hinj _ (hψ _ (mem_image_of_mem Φ hxQ)).1 _ hxQ
        (hψ _ (mem_image_of_mem Φ hxQ)).2
      rw [hFdef]
      dsimp only
      rw [hψq]
      simp only [nrmX]
      rw [smul_nrm hx2', smul_nrm hx3']
    have hvT : (volume : Measure (Phase d × ℝ × ℝ)) T ≤ volume E := by
      calc (volume : Measure (Phase d × ℝ × ℝ)) T
          ≤ volume (E ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
            measure_mono (prod_mono inter_subset_right subset_rfl)
        _ = volume E := by
            rw [Measure.volume_eq_prod (Phase d) (ℝ × ℝ), Measure.prod_prod,
              Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
            simp
    calc μ (Φ ⁻¹' E) ≤ μ (Φ ⁻¹' E ∩ Q) + μ Qᶜ := by
          refine (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
          by_cases h : q ∈ Q
          · exact Or.inl ⟨hq, h⟩
          · exact Or.inr h
      _ = μ (Φ ⁻¹' E ∩ Q) := by rw [hQ0, add_zero]
      _ ≤ C * (((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX)
            (Φ ⁻¹' E ∩ Q) := by
          have := Measure.le_iff'.1 hμ (Φ ⁻¹' E ∩ Q)
          rwa [Measure.smul_apply, smul_eq_mul] at this
      _ = C * volume (nrmX ⁻¹' (Φ ⁻¹' E ∩ Q) ∩ wSet d) := by
          rw [Measure.map_apply measurable_nrmX hS, Measure.restrict_apply (measurable_nrmX hS)]
      _ ≤ C * volume (F '' T) := by gcongr
      _ ≤ C * (c * (K : ℝ≥0∞) ^ Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ) *
            (volume : Measure (Phase d × ℝ × ℝ)) T) := by
          gcongr
          exact hcimg K F T (hF.mono hTsub)
      _ ≤ C * (c * (K : ℝ≥0∞) ^ Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ) * volume E) := by
          gcongr
      _ = _ := by ring
  refine Measure.le_iff.2 fun E hE => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact key E hE

/-- **L5 (Fi3b).** If `Φ` has a Lipschitz left inverse on a compact set `Q` carrying `μ`, and `μ` is
dominated by the projected Lebesgue measure of the thickened set `W`, then `μ.map Φ` is at most a
finite multiple of Lebesgue measure on `Phase d`. -/
theorem map_le_of_lip_inverse {μ : Measure (ℝ × Pos d × Pos d × ℝ)}
    {Φ : ℝ × Pos d × Pos d × ℝ → Phase d} {Q : Set (ℝ × Pos d × Pos d × ℝ)} (hQ : IsCompact Q)
    (hΦ : ContinuousOn Φ Q) {L : ℝ} (hL : ∀ q ∈ Q, ∀ q' ∈ Q, dist q q' ≤ L * dist (Φ q) (Φ q'))
    (hμQ : ∀ᵐ q ∂μ, q ∈ Q) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hμ : μ ≤ C • ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ μ.map Φ ≤ C' • (volume : Measure (Phase d)) := by
  obtain ⟨c, hc, h⟩ := exists_map_le_const d
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  exact ⟨_, ENNReal.mul_ne_top hC (ENNReal.mul_ne_top hc (ENNReal.pow_ne_top ENNReal.coe_ne_top)),
    h μ Φ Q L R C hQ hΦ hL hR hμQ hμ⟩

end KineticRiesz.Impl.LaneD.PairDensity
