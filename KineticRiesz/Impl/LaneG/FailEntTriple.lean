module

public import KineticRiesz.Impl.LaneG.FailEntTriMap
public import KineticRiesz.Impl.LaneG.FailEntInternal

/-!
# th:failure (iv), node Fiv2 (part d5-2): the triple internal bound (`d = 1`, lane F)

Source: sec:jointentropy, l.6434-6447, for triples (`m = 3`): the central phase of a triple is
`u + c·Y` in the mean-zero coordinates with `c = (λ/N)^{1/s}` (positions), where the internal law
has the explicit density `χ` (FailureLawData: `internalLaw` for `¬ 2 ≤ d`). The Jacobian of
`(u, Y₀, Y₁) ↦ (u + cY₀, u + cY₁, u - cY₀ - cY₁)` is `3^{2d} c^{2d}` (`9c²` for `d = 1`), so the
law of one group has a Lebesgue bound `c₁ ‖χ‖∞ c^{-2d} 3^{-2d}` on a carrier of volume
`3^{2d} c^{2d} vol(U) vol(supp χ) = O(N^{-2d/s})` (`= N^{-d(m-1)/s}`).

* `chiLaw_le`: the law of `(c·Y₀, c·Y₁)` (position rescaling `smulFst c`) has density at most
  `‖χ‖∞ c^{-2d}` on `chiCarrier c (tsupport χ)`;
* `grpPhase_internal_triple`: the group phase is `castCfg (cfg3Equiv.symm (triMap (u, c·Y)))`;
* `tripleGrp_le`: the Lebesgue bound for one triple (UNCONDITIONAL: the density `χ` is explicit,
  and `groupOrbitOf s c X 0 = X` always);
* `volume_tripleCarrier`: `vol(T₁) = 3^{2d} (vol U · ((c^d)² vol(supp χ)))`.

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

local instance instMeasureSpacePhase3' : MeasureSpace (Phase d × (Phase d × Phase d)) :=
  Measure.prod.measureSpace

/-- The rescaled internal phase `(c·Y₀, c·Y₁)` (positions only). -/
@[expose] def chiScale (c : ℝ) (Y : Config d 2) : Phase d × Phase d := (smulFst c (Y 0), smulFst c (Y 1))

/-- The carrier of the rescaled internal phase. -/
@[expose] def chiCarrier (c : ℝ) (K : Set (Config d 2)) : Set (Phase d × Phase d) :=
  (fun p : Phase d × Phase d => ![smulFst c⁻¹ p.1, smulFst c⁻¹ p.2]) ⁻¹' K

theorem measurable_chiScale (c : ℝ) : Measurable (chiScale (d := d) c) := by
  unfold chiScale
  exact ((measurable_smulFst c).comp (measurable_pi_apply (0 : Fin 2))).prodMk
    ((measurable_smulFst c).comp (measurable_pi_apply (1 : Fin 2)))

theorem measurable_chiInv (c : ℝ) :
    Measurable (fun p : Phase d × Phase d => ![smulFst c⁻¹ p.1, smulFst c⁻¹ p.2]) := by
  refine Measurable.of_eval fun a => ?_
  fin_cases a
  · exact (measurable_smulFst (d := d) c⁻¹).comp measurable_fst
  · exact (measurable_smulFst (d := d) c⁻¹).comp measurable_snd

theorem chiInv_chiScale {c : ℝ} (hc : c ≠ 0) (Y : Config d 2) :
    ![smulFst c⁻¹ (chiScale c Y).1, smulFst c⁻¹ (chiScale c Y).2] = Y := by
  funext a
  fin_cases a <;> simp [chiScale, smulFst, smul_smul, inv_mul_cancel₀ hc]

theorem map_volume_chiScale {c : ℝ} (hc : 0 < c) :
    (volume : Measure (Config d 2)).map (chiScale c) =
      (ENNReal.ofReal (c ^ d)⁻¹ * ENNReal.ofReal (c ^ d)⁻¹) • volume := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have h1 : chiScale (d := d) c = Prod.map (smulFst c) (smulFst c) ∘ MeasurableEquiv.finTwoArrow := rfl
  rw [h1, ← Measure.map_map ((measurable_smulFst c).prodMap (measurable_smulFst c))
    MeasurableEquiv.finTwoArrow.measurable, (volume_preserving_finTwoArrow (Phase d)).map_eq,
    Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (measurable_smulFst c) (measurable_smulFst c),
    map_volume_smulFst hc, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

theorem volume_chiCarrier {c : ℝ} (hc : 0 < c) {K : Set (Config d 2)} (hK : MeasurableSet K) :
    volume (chiCarrier c K) = ENNReal.ofReal (c ^ d) * ENNReal.ofReal (c ^ d) * volume K := by
  have hCm : MeasurableSet (chiCarrier c K) := measurable_chiInv c hK
  have hpre : chiScale c ⁻¹' chiCarrier c K = K := by
    ext Y
    simp only [chiCarrier, mem_preimage, chiInv_chiScale hc.ne']
  have h := congrArg (fun μ : Measure (Phase d × Phase d) => μ (chiCarrier c K))
    (map_volume_chiScale (d := d) hc)
  rw [Measure.map_apply (measurable_chiScale c) hCm, hpre, Measure.smul_apply, smul_eq_mul] at h
  have hk : ENNReal.ofReal (c ^ d) * ENNReal.ofReal (c ^ d)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (pow_pos hc d).le, mul_inv_cancel₀ (pow_pos hc d).ne', ENNReal.ofReal_one]
  rw [h, ← mul_assoc,
    show ENNReal.ofReal (c ^ d) * ENNReal.ofReal (c ^ d) *
        (ENNReal.ofReal (c ^ d)⁻¹ * ENNReal.ofReal (c ^ d)⁻¹) =
      (ENNReal.ofReal (c ^ d) * ENNReal.ofReal (c ^ d)⁻¹) *
        (ENNReal.ofReal (c ^ d) * ENNReal.ofReal (c ^ d)⁻¹) by ring,
    hk, one_mul, one_mul]

/-- The law of `(c·Y₀, c·Y₁)` has density at most `‖χ‖∞ c^{-2d}`, carried by `chiCarrier c (supp χ)`. -/
theorem chiLaw_le {χ : Config d 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hχM : ∀ Y, χ Y ≤ M) {c : ℝ}
    (hc : 0 < c) :
    ∀ A, MeasurableSet A →
      ((volume : Measure (Config d 2)).withDensity fun Y => ENNReal.ofReal (χ Y)).map (chiScale c) A ≤
        ENNReal.ofReal (M * ((c ^ d)⁻¹ * (c ^ d)⁻¹)) * volume (A ∩ chiCarrier c (tsupport χ)) := by
  intro A hA
  have hKm : MeasurableSet (tsupport χ) := (isClosed_tsupport _).measurableSet
  have hCm : MeasurableSet (chiCarrier c (tsupport χ)) := measurable_chiInv c hKm
  have hpA : MeasurableSet (chiScale c ⁻¹' A) := measurable_chiScale c hA
  rw [Measure.map_apply (measurable_chiScale c) hA, withDensity_apply _ hpA]
  calc ∫⁻ Y in chiScale c ⁻¹' A, ENNReal.ofReal (χ Y)
      ≤ ∫⁻ Y in chiScale c ⁻¹' A, (tsupport χ).indicator (fun _ => ENNReal.ofReal M) Y := by
        refine lintegral_mono fun Y => ?_
        by_cases hY : Y ∈ tsupport χ
        · rw [indicator_of_mem hY]; exact ENNReal.ofReal_le_ofReal (hχM Y)
        · rw [indicator_of_notMem hY, image_eq_zero_of_notMem_tsupport hY, ENNReal.ofReal_zero]
    _ = ENNReal.ofReal M * volume (chiScale c ⁻¹' (A ∩ chiCarrier c (tsupport χ))) := by
        rw [lintegral_indicator_const hKm, Measure.restrict_apply hKm]
        congr 2
        ext Y
        simp only [mem_inter_iff, mem_preimage, chiCarrier, chiInv_chiScale hc.ne']
        exact and_comm
    _ = ENNReal.ofReal (M * ((c ^ d)⁻¹ * (c ^ d)⁻¹)) * volume (A ∩ chiCarrier c (tsupport χ)) := by
        rw [← Measure.map_apply (measurable_chiScale c) (hA.inter hCm), map_volume_chiScale hc,
          Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul hM,
          ENNReal.ofReal_mul (inv_nonneg.2 (pow_pos hc d).le)]

theorem grpSize_three (hd : ¬ 2 ≤ d) : grpSize d = 3 := by simp [grpSize, hd]

theorem measurable_meanZeroLift : Measurable (meanZeroLift (d := d)) := by
  refine Measurable.of_eval fun a => ?_
  fin_cases a
  · exact measurable_pi_apply (0 : Fin 2)
  · exact measurable_pi_apply (1 : Fin 2)
  · exact (measurable_pi_apply (0 : Fin 2)).neg.sub (measurable_pi_apply (1 : Fin 2))

/-- The group phase of a triple with internal phase `Y` is `triMap (u, c·Y)` (relabelled). -/
theorem grpPhase_internal_triple (s c' c : ℝ) (h : 3 = grpSize d) (u : Pos d × Pos d)
    (Y : Config d 2) :
    grpPhase (groupOrbitOf s c') (u, castCfg h (fun a => (c • (meanZeroLift Y a).1, (meanZeroLift Y a).2))) =
      castCfg h (cfg3Equiv.symm (triMap (u, chiScale c Y))) := by
  funext a
  simp only [grpPhase, groupOrbitOf_zero, castCfg, cfg3Equiv_symm_apply]
  generalize Fin.cast h.symm a = b
  fin_cases b <;> refine Prod.ext ?_ ?_ <;>
    simp [triMap, chiScale, smulFst, meanZeroLift] <;> module

/-- Fiv2d5-2: one triple's law has a Lebesgue bound (UNCONDITIONAL; explicit density `χ`). -/
theorem tripleGrp_le (δ : FailData d) {s lam : ℝ} (hd : ¬ 2 ≤ d) (hlam : 0 < lam) {N : ℕ}
    (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M) (hχM : ∀ Y, δ.χ Y ≤ M) (cp : Measure (Pos d × Pos d))
    [SFinite cp] {U : Set (Phase d)} (hU : MeasurableSet U) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hcp : ∀ A, MeasurableSet A → cp A ≤ ENNReal.ofReal c₁ * volume (A ∩ U)) :
    ∀ A, MeasurableSet A →
      (cp.prod (internalLaw δ s lam N)).map (grpPhase (groupOrbitOf s (lam / N))) A ≤
        ENNReal.ofReal (c₁ * (M * ((((lam / N) ^ (1 / s)) ^ d)⁻¹ * (((lam / N) ^ (1 / s)) ^ d)⁻¹)) /
            3 ^ (2 * d)) *
          volume (A ∩ castCfg (grpSize_three hd) ⁻¹' (cfg3Equiv ⁻¹'
            (triInv ⁻¹' (U ×ˢ chiCarrier ((lam / N) ^ (1 / s)) (tsupport δ.χ))))) := by
  intro A hA
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have h3 := grpSize_three (d := d) hd
  set c : ℝ := (lam / N) ^ (1 / s) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hlam (Nat.cast_pos.2 hN)) _
  set χl := (volume : Measure (Config d 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y) with hχl
  set ψ : Config d 2 → Config d (grpSize d) :=
    fun Y => castCfg h3.symm (fun a => (c • (meanZeroLift Y a).1, (meanZeroLift Y a).2)) with hψ
  have hint : internalLaw δ s lam N = χl.map ψ := by
    simp only [internalLaw, hd, dite_false, hχl, hψ, hcdef]
  have hψm : Measurable ψ := by
    refine (measurable_castCfg _).comp (Measurable.of_eval fun a => ?_)
    exact (measurable_smulFst c).comp ((measurable_pi_apply a).comp measurable_meanZeroLift)
  have hGm : Measurable (grpPhase (groupOrbitOf s (lam / N)) :
      (Pos d × Pos d) × Config d (grpSize d) → Config d (grpSize d)) := by
    have : grpPhase (groupOrbitOf s (lam / N)) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    fun_prop
  have hKm : MeasurableSet (tsupport δ.χ) := (isClosed_tsupport _).measurableSet
  have hCm : MeasurableSet (chiCarrier c (tsupport δ.χ)) := measurable_chiInv c hKm
  set X := triInv ⁻¹' (U ×ˢ chiCarrier c (tsupport δ.χ)) with hXdef
  have hXm : MeasurableSet X := measurable_triInv (hU.prod hCm)
  set B := cfg3Equiv.symm ⁻¹' (castCfg h3.symm ⁻¹' A) with hBdef
  have hB : MeasurableSet B :=
    cfg3Equiv.symm.measurable (measurable_castCfg _ hA)
  have key : (cp.prod (internalLaw δ s lam N)).map (grpPhase (groupOrbitOf s (lam / N))) A =
      (cp.prod (χl.map (chiScale c))).map triMap B := by
    have e1 : cp.prod (χl.map ψ) = (cp.prod χl).map (Prod.map id ψ) := by
      rw [← Measure.map_prod_map _ _ measurable_id hψm, Measure.map_id]
    have e2 : cp.prod (χl.map (chiScale c)) = (cp.prod χl).map (Prod.map id (chiScale c)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_chiScale c), Measure.map_id]
    rw [hint, e1, e2, Measure.map_apply hGm hA, Measure.map_apply measurable_triMap hB,
      Measure.map_apply (measurable_id.prodMap hψm) (hGm hA),
      Measure.map_apply (measurable_id.prodMap (measurable_chiScale c)) (measurable_triMap hB)]
    congr 1
    ext ⟨u, Y⟩
    simp only [mem_preimage, Prod.map_apply, id, hBdef, hψ]
    rw [grpPhase_internal_triple s (lam / N) c h3.symm u Y]
  have hc₂ : 0 ≤ M * ((c ^ d)⁻¹ * (c ^ d)⁻¹) := by positivity
  rw [key]
  refine (prod_map_tri_le cp (χl.map (chiScale c)) hU hCm hc₁ hc₂ hcp (chiLaw_le hM hχM hc) B hB).trans
    (le_of_eq ?_)
  congr 1
  have hBX : B ∩ X = cfg3Equiv.symm ⁻¹' (castCfg h3.symm ⁻¹' A ∩ cfg3Equiv ⁻¹' X) := by
    ext p; simp [hBdef]
  have hcast : castCfg h3.symm ⁻¹' A ∩ cfg3Equiv ⁻¹' X =
      castCfg h3.symm ⁻¹' (A ∩ castCfg h3 ⁻¹' (cfg3Equiv ⁻¹' X)) := by
    ext Z; simp [castCfg_castCfg]
  rw [hBX, (measurePreserving_cfg3Equiv.symm _).measure_preimage_equiv, hcast,
    volume_castCfg_preimage]

/-- `vol(T₁) = 3^{2d} (vol U · ((c^d)² vol(supp χ)))`. -/
theorem volume_tripleCarrier (hd : ¬ 2 ≤ d) {U : Set (Phase d)} (hU : MeasurableSet U) {c : ℝ}
    (hc : 0 < c) {K : Set (Config d 2)} (hK : MeasurableSet K) :
    volume (castCfg (grpSize_three hd) ⁻¹' (cfg3Equiv ⁻¹' (triInv ⁻¹' (U ×ˢ chiCarrier c K)))) =
      ENNReal.ofReal ((3 : ℝ) ^ (2 * d)) *
        (volume U * (ENNReal.ofReal (c ^ d) * ENNReal.ofReal (c ^ d) * volume K)) := by
  have hCm : MeasurableSet (chiCarrier c K) := measurable_chiInv c hK
  rw [volume_castCfg_preimage, measurePreserving_cfg3Equiv.measure_preimage_equiv,
    volume_triInv_preimage (hU.prod hCm),
    show (volume : Measure (Phase d × (Phase d × Phase d))) = (volume : Measure (Phase d)).prod
      (volume : Measure (Phase d × Phase d)) from rfl]
  rw [show (volume : Measure (Phase d × Phase d)) = (volume : Measure (Phase d)).prod volume from rfl]
  rw [← show (volume : Measure (Phase d × Phase d)) = (volume : Measure (Phase d)).prod volume from rfl,
    Measure.prod_prod, volume_chiCarrier hc hK]

end KineticRiesz.Impl.LaneG.FailEnt
