module

public import KineticRiesz.Impl.LaneS.B3Sphere

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): `law(w, n'', u₀) ≤ C • vol ⊗ (tauS ⊗ ϑ-law)`

Source l.6513-6522. Instantiates `skew_le` for the pair parameter law `pairParamLaw δ.π δ.ϑ δ.g` at both endpoints
`σ = ±1` (`σ = -1`: `w = p n₋`, `n_∓ = n₊ = S`-image of the cap law; `σ = 1`: `w = p n₊`, `n_∓ = n₋`).
Only compact supports / boundedness from `IsFailData` are used (no smallness of the `p`- or `u₀`-intervals).

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairDensity
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Bounds of the pair data used by [B3]. -/
theorem pair_data_bounds (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    Measurable δ.π ∧ (∀ r, 0 ≤ δ.π r) ∧ Measurable δ.g ∧ (∀ x, 0 ≤ δ.g x) ∧ Measurable δ.ϑ ∧
      (∃ pmin : ℝ, 0 < pmin ∧ ∀ r, δ.π r ≠ 0 → pmin ≤ r) ∧ (∃ Mπ : ℝ, ∀ r, δ.π r ≤ Mπ) ∧
      (∃ Mg : ℝ, ∀ x, δ.g x ≤ Mg) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, hπ0, -, hπc, hπI, hϑs, -, -, hϑc, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, -, hgs, hg0, hgU, -, -, -⟩ := hcapd
  refine ⟨hπs.continuous.measurable, hπ0, hgs.continuous.measurable, hg0, hϑs.continuous.measurable,
    ?_, ?_, ?_⟩
  · obtain ⟨pmin, pmax, U, hpmin, hK, hU⟩ := KineticRiesz.Impl.LaneD.PairMeas.exists_box hπc hπI hϑc
    exact ⟨pmin, hpmin, fun r hr => (hK (subset_tsupport _ hr)).1⟩
  · obtain ⟨C, hC⟩ := hπs.continuous.bounded_above_of_compact_support hπc
    exact ⟨C, fun r => (le_abs_self _).trans (hC r)⟩
  · have hcs : HasCompactSupport δ.g := by
      refine HasCompactSupport.intro (isCompact_closedBall
        (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)) ε) fun x hx => ?_
      by_contra h
      exact hx (ball_subset_closedBall (hgU x h))
    obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hcs
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

theorem ofReal_mul_finrank (M : ℝ) :
    ENNReal.ofReal M * (Module.finrank ℝ (Pos d) : ℝ≥0∞) =
      ((M.toNNReal * (Module.finrank ℝ (Pos d) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_mul]; rfl

/-- **Sphere change of variables** ([B3] (ii), group 0): the law of `(w, n'', u₀)` has a bounded density with respect
to `vol ⊗ (tauS ⊗ ϑ-law)`. -/
theorem map_pairParamLaw_le (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (e : Pos d) :
    ∃ C : ℝ≥0, (pairParamLaw δ.π δ.ϑ δ.g).map (fun q => (wOf σ q, (nPP e σ q, q.2.2.2))) ≤
      C • (volume : Measure (Pos d)).prod
        ((tauS d).prod ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.ϑ x))) := by
  obtain ⟨hπm, hπ0, hgm, hg0, hϑm, ⟨pmin, hpmin, hπK⟩, ⟨Mπ, hπM⟩, ⟨Mg, hgM⟩⟩ := pair_data_bounds hd hδ
  have hπpos : ∀ r, δ.π r ≠ 0 → 0 < r := fun r hr => hpmin.trans_le (hπK r hr)
  set πd := (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.π x) with hπd
  set cN := KineticRiesz.Impl.LaneC.FailIII.capN δ.g with hcN
  have : SFinite cN := by rw [hcN]; unfold KineticRiesz.Impl.LaneC.FailIII.capN; infer_instance
  set Sc := cN.map (srcS d) with hSc
  set θd := (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.ϑ x) with hθd
  have hP : pairParamLaw δ.π δ.ϑ δ.g = πd.prod (cN.prod (Sc.prod θd)) := rfl
  have hS : Measurable (srcS d) := (srcS d).continuous.measurable
  set C1 : ℝ≥0 := Real.toNNReal (Mπ * Mg * pmin ^ (1 - (d : ℝ))) with hC1
  set C2 : ℝ≥0 := Mg.toNNReal * (Module.finrank ℝ (Pos d) : ℝ≥0) with hC2
  have hcap := capLawPlus_le (by omega : 1 ≤ d) hπm hgm hg0 hpmin hπK hπ0 hπM hgM
  have hlaw := map_smul_capN (d := d) hπm hπpos hgm
  set skF : (ℝ × Pos d) × (Pos d × ℝ) → Pos d × (Pos d × ℝ) := fun x => (x.1.1 • x.1.2,
    (hhFrame e (‖x.1.1 • x.1.2‖⁻¹ • (x.1.1 • x.1.2)) x.2.1, x.2.2)) with hskF
  refine ⟨C1 * C2, ?_⟩
  rcases hσ with rfl | rfl
  · -- σ = 1: `w = p n₊`, `n_∓ = n₋`
    have h1 : (πd.prod Sc).map (fun x => x.1 • x.2) ≤ C1 • volume := by
      have hm : πd.prod Sc = (πd.prod cN).map (Prod.map id (srcS d)) := by
        rw [hSc, ← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id]
      have hc : (fun x : ℝ × Pos d => x.1 • x.2) ∘ Prod.map id (srcS d) =
          (srcS d) ∘ (fun x : ℝ × Pos d => x.1 • x.2) := by
        funext x; simp
      rw [hm, Measure.map_map (by fun_prop) (measurable_id.prodMap hS), hc,
        ← Measure.map_map hS (by fun_prop), hlaw]
      calc (capLawPlus δ.π δ.g).map (srcS d) ≤ (C1 • (volume : Measure (Pos d))).map (srcS d) :=
            Measure.map_mono hcap hS
        _ = C1 • volume := by
            rw [Measure.map_smul, (srcS d).measurePreserving.map_eq]
            exact hS.aemeasurable
    have h2 : cN.prod θd ≤ C2 • (tauS d).prod θd := by
      have := capLaw_le (d := d) hgM
      rw [ofReal_mul_finrank] at this
      calc cN.prod θd ≤ (C2 • tauS d).prod θd := Measure.prod_mono this le_rfl
        _ = C2 • (tauS d).prod θd := Measure.prod_smul_left _
    have m1 := (MeasurePreserving.id πd).prod
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc cN Sc θd))
    have m2 := (MeasurePreserving.id πd).prod
      ((Measure.measurePreserving_swap (μ := cN) (ν := Sc)).prod (MeasurePreserving.id θd))
    have m3 := (MeasurePreserving.id πd).prod (measurePreserving_prodAssoc Sc cN θd)
    have m4 := MeasurePreserving.symm _ (measurePreserving_prodAssoc πd Sc (cN.prod θd))
    have mc := m4.comp (m3.comp (m2.comp m1))
    have hfun : (fun q : ℝ × Pos d × Pos d × ℝ => (wOf 1 q, (nPP e 1 q, q.2.2.2))) =
        skF ∘ (MeasurableEquiv.prodAssoc.symm ∘ (Prod.map id MeasurableEquiv.prodAssoc ∘
          (Prod.map id (Prod.map Prod.swap id) ∘ Prod.map id MeasurableEquiv.prodAssoc.symm))) := by
      funext q
      obtain ⟨p, n, m, u⟩ := q
      simp only [wOf, nSig, nPP, nOth, ↓reduceIte]
      rfl
    rw [hfun, hP, ← Measure.map_map _ mc.measurable, mc.map_eq]
    · exact skew_le θd h1 h2 e
    · exact (measurable_fst.fst.smul measurable_fst.snd).prodMk
        (((measurable_hhFrame_dir e).comp ((measurable_fst.fst.smul measurable_fst.snd).prodMk
          measurable_snd.fst)).prodMk measurable_snd.snd)
  · -- σ = -1: `w = p n₋`, `n_∓ = n₊`
    have h1 : (πd.prod cN).map (fun x => x.1 • x.2) ≤ C1 • volume := by rw [hlaw]; exact hcap
    have h2 : Sc.prod θd ≤ C2 • (tauS d).prod θd := by
      have := capLaw_srcS_le (d := d) hgM
      rw [ofReal_mul_finrank] at this
      calc Sc.prod θd ≤ (C2 • tauS d).prod θd := Measure.prod_mono this le_rfl
        _ = C2 • (tauS d).prod θd := Measure.prod_smul_left _
    have m4 := MeasurePreserving.symm _ (measurePreserving_prodAssoc πd cN (Sc.prod θd))
    have hne : ((-1 : ℝ) = 1) = False := by norm_num
    have hfun : (fun q : ℝ × Pos d × Pos d × ℝ => (wOf (-1) q, (nPP e (-1) q, q.2.2.2))) =
        skF ∘ MeasurableEquiv.prodAssoc.symm := by
      funext q
      obtain ⟨p, n, m, u⟩ := q
      simp only [wOf, nSig, nPP, nOth, hne, ↓reduceIte]
      rfl
    rw [hfun, hP, ← Measure.map_map _ m4.measurable, m4.map_eq]
    · exact skew_le θd h1 h2 e
    · exact (measurable_fst.fst.smul measurable_fst.snd).prodMk
        (((measurable_hhFrame_dir e).comp ((measurable_fst.fst.smul measurable_fst.snd).prodMk
          measurable_snd.fst)).prodMk measurable_snd.snd)

end KineticRiesz.Impl.LaneS.B3
