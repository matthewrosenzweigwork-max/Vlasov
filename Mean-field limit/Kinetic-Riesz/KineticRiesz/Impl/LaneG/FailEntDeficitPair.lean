module

public import KineticRiesz.Impl.LaneG.FailEntDeficitMap
public import KineticRiesz.Impl.LaneG.FailEntPairCast

/-!
# th:failure (iv), node Fiv3 (part 3): the deficit of the pair central law (lane F)

PRD-46 route (I4-J0, `s = 0`, pairs), source l.6434-6447: the central configuration consists of
`n` independent groups `(u_i, z_i)` (centre/boost `u_i ~ cp`, relative phase `z_i ~ θ_z`),
conditioned on an allowed event of the centres only, placed at `(u_i + z_i, u_i - z_i)`.

`entDef_centralLaw_pair_le`: for any level `B_c, B_z > 0`,

  `entDef ((B_c B_z)ⁿ / (2^{2d})ⁿ) (central law) ≤ P(allowed)⁻¹ · n · (entDef B_c cp + entDef B_z θ_z)`.

Ingredients: the exact factorisation through `H : ω ↦ (u_i, z_i)` (the allowed event is a
preimage under `H`, so conditioning commutes with `H`), the linear equivalence
`(u, z) ↦ (u + z, u - z)` per group (`|det| = 2^{2d}`) and the regrouping `grpJoin`.

UNCONDITIONAL (`θ`-a.e. antisymmetry `X 1 = -X 0` and `W X 0 = X` are inputs). Proof-internal
helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Real Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ProbabilityTheory

variable {d : ℕ}

theorem pmMap_pmInv (q : Phase d × Phase d) : pmMap (pmInv q) = q := by
  refine Prod.ext ?_ ?_ <;> simp only [pmInv, pmMap] <;> module

/-- `(u, z) ↦ (u + z, u - z)` as a measurable equivalence. -/
@[expose] def pmEquiv (d : ℕ) : Phase d × Phase d ≃ᵐ Phase d × Phase d :=
  ⟨⟨pmMap, pmInv, pmInv_pmMap, pmMap_pmInv⟩, measurable_pmMap, measurable_pmInv⟩

theorem map_volume_pmInv :
    (volume : Measure (Phase d × Phase d)).map pmInv = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) • volume := by
  have h1 : ((volume : Measure (Phase d × Phase d)).map pmMap).map pmInv = volume := by
    rw [Measure.map_map measurable_pmInv measurable_pmMap]
    have : pmInv ∘ pmMap = (id : Phase d × Phase d → Phase d × Phase d) := funext pmInv_pmMap
    rw [this, Measure.map_id]
  rw [map_volume_pm, Measure.map_smul _ measurable_pmInv.aemeasurable] at h1
  have hc : ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * ENNReal.ofReal ((2 : ℝ) ^ (2 * d))⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc (volume : Measure (Phase d × Phase d)).map pmInv
      = (ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * ENNReal.ofReal ((2 : ℝ) ^ (2 * d))⁻¹) •
          (volume : Measure (Phase d × Phase d)).map pmInv := by rw [hc, one_smul]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) • volume := by rw [mul_smul, h1]

/-- Finite products of scaled measures. -/
theorem pi_smul_const {X : Type*} [MeasurableSpace X] {n : ℕ} (μ : Measure X) [SigmaFinite μ]
    {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    Measure.pi (fun _ : Fin n => a • μ) = a ^ n • Measure.pi fun _ : Fin n => μ := by
  have : SigmaFinite (a • μ) := by
    have : a • μ = (a.toNNReal : ℝ≥0∞) • μ := by rw [ENNReal.coe_toNNReal ha]
    rw [this]
    exact SMul.sigmaFinite _
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Absolute continuity of finite products of identical factors. -/
theorem pi_absolutelyContinuous {X : Type*} [MeasurableSpace X] {n : ℕ} {ℓ P : Measure X}
    [SigmaFinite ℓ] [IsFiniteMeasure P] (h : P ≪ ℓ) :
    Measure.pi (fun _ : Fin n => P) ≪ Measure.pi fun _ : Fin n => ℓ := by
  set q : X → ℝ := fun x => (P.rnDeriv ℓ x).toReal with hqdef
  have hPq : P = ℓ.withDensity fun x => ENNReal.ofReal (q x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P ℓ h]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top P ℓ] with x hx
    rw [hqdef, ENNReal.ofReal_toReal hx.ne]
  rw [hPq, pi_withDensity_ofReal ℓ (fun x => ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv]
  exact withDensity_absolutelyContinuous _ _

theorem grpBlocks_grpJoin {X : Type*} {m n : ℕ} (Y : Fin n → Fin m → X) :
    grpBlocks (grpJoin Y) = Y := by
  funext i a; simp only [grpJoin, grpBlocks, Equiv.symm_apply_apply]

/-- Regrouping as a measurable equivalence. -/
@[expose] def grpEquiv (X : Type*) [MeasurableSpace X] (m n : ℕ) :
    (Fin n → Fin m → X) ≃ᵐ (Fin (m * n) → X) :=
  ⟨⟨grpJoin, grpBlocks, grpBlocks_grpJoin, grpJoin_grpBlocks⟩, measurable_grpJoin,
    measurable_grpBlocks⟩

/-- Per-group pair placement as a measurable equivalence. -/
@[expose] def pairPlace (d n : ℕ) : (Fin n → Phase d × Phase d) ≃ᵐ (Fin n → Config d 2) :=
  MeasurableEquiv.piCongrRight fun _ => (pmEquiv d).trans MeasurableEquiv.finTwoArrow.symm

theorem pairPlace_apply {n : ℕ} (y : Fin n → Phase d × Phase d) (i : Fin n) :
    pairPlace d n y i = MeasurableEquiv.finTwoArrow.symm (pmMap (y i)) := rfl

theorem map_volume_pairPlace_symm (n : ℕ) :
    (Measure.pi fun _ : Fin n => (volume : Measure (Config d 2))).map (pairPlace d n).symm =
      ENNReal.ofReal (((2 : ℝ) ^ (2 * d)) ^ n) •
        Measure.pi fun _ : Fin n => (volume : Measure (Phase d × Phase d)) := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have hf : ⇑(pairPlace d n).symm = fun x i => (pmInv ∘ MeasurableEquiv.finTwoArrow) (x i) := rfl
  have hg : (volume : Measure (Config d 2)).map (pmInv ∘ MeasurableEquiv.finTwoArrow) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) • volume := by
    rw [← Measure.map_map measurable_pmInv MeasurableEquiv.finTwoArrow.measurable,
      (volume_preserving_finTwoArrow (Phase d)).map_eq, map_volume_pmInv]
  have : ∀ i : Fin n, SigmaFinite ((volume : Measure (Config d 2)).map
      (pmInv ∘ MeasurableEquiv.finTwoArrow)) := fun _ => by
    rw [hg]
    have : ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) • (volume : Measure (Phase d × Phase d)) =
        ((2 : ℝ) ^ (2 * d)).toNNReal • volume := rfl
    rw [this]; exact SMul.sigmaFinite _
  rw [hf, Measure.pi_map_pi (hμ := this) (fun _ =>
    (measurable_pmInv.comp MeasurableEquiv.finTwoArrow.measurable).aemeasurable)]
  simp only [hg]
  rw [pi_smul_const _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_pow (by positivity)]

theorem map_volume_grpEquiv_symm (n : ℕ) :
    (volume : Measure (Config d (2 * n))).map (grpEquiv (Phase d) 2 n).symm =
      ENNReal.ofReal 1 • Measure.pi fun _ : Fin n => (volume : Measure (Config d 2)) := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  rw [ENNReal.ofReal_one, one_smul]
  have : ⇑(grpEquiv (Phase d) 2 n).symm = grpBlocks := rfl
  rw [this, map_grpBlocks_volume]

/-- The central law of `n` pairs, factored through the group parameters `(u_i, z_i)`. -/
theorem centralLaw_pair_eq {n : ℕ} (cp : Measure (Pos d × Pos d)) [IsProbabilityMeasure cp]
    (θ : Measure (Config d 2)) [IsProbabilityMeasure θ] (hanti : ∀ᵐ X ∂θ, X 1 = -X 0)
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hA : MeasurableSet {C : Fin n → Phase d | allowed (fun i => (C i).1) (fun i => (C i).2)})
    (W : Config d 2 → ℝ → Config d 2) (hW0 : ∀ X, W X 0 = X) :
    centralLaw cp θ allowed W =
      (((Measure.pi fun _ : Fin n => cp.prod (θ.map fun X => X 0))[|
        {y : Fin n → Phase d × Phase d | allowed (fun i => (y i).1.1) (fun i => (y i).1.2)}]).map
          (pairPlace d n)).map (grpEquiv (Phase d) 2 n) ∧
    Measure.pi (fun _ : Fin n => cp.prod θ) {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} =
      Measure.pi (fun _ : Fin n => cp.prod (θ.map fun X => X 0))
        {y : Fin n → Phase d × Phase d | allowed (fun i => (y i).1.1) (fun i => (y i).1.2)} := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  set θz := θ.map fun X : Config d 2 => X 0 with hθzdef
  have : IsProbabilityMeasure θz :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  set Pω := Measure.pi fun _ : Fin n => cp.prod θ with hPω
  set Aω := {ω : Fin n → (Pos d × Pos d) × Config d 2 |
    allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAω
  set A₁ := {y : Fin n → Phase d × Phase d | allowed (fun i => (y i).1.1) (fun i => (y i).1.2)}
    with hA₁
  have hfst : Measurable (fun y : Fin n → Phase d × Phase d => fun i => (y i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hA₁m : MeasurableSet A₁ := hfst hA
  set H : (Fin n → (Pos d × Pos d) × Config d 2) → Fin n → Phase d × Phase d :=
    fun ω i => ((ω i).1, (ω i).2 0) with hHdef
  have hHm : Measurable H := Measurable.of_eval fun i =>
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_pi_apply i)))
  have hAH : Aω = H ⁻¹' A₁ := rfl
  set P' := Measure.pi fun _ : Fin n => cp.prod θz with hP'
  have hPH : Pω.map H = P' := by
    have hpr : Measurable (Prod.map id fun X : Config d 2 => X 0 : Phase d × Config d 2 → _) :=
      measurable_id.prodMap (measurable_pi_apply 0)
    have hfac : (cp.prod θ).map (Prod.map id fun X : Config d 2 => X 0) = cp.prod θz := by
      rw [hθzdef, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id]
    have : ∀ i : Fin n, SigmaFinite ((cp.prod θ).map (Prod.map id fun X : Config d 2 => X 0)) :=
      fun _ => by rw [hfac]; infer_instance
    have hH' : H = fun ω i => (Prod.map id fun X : Config d 2 => X 0) (ω i) := rfl
    rw [hPω, hH', Measure.pi_map_pi fun _ => hpr.aemeasurable]
    simp only [hfac, hP']
  have hPA : Pω Aω = P' A₁ := by rw [← hPH, Measure.map_apply hHm hA₁m, hAH]
  have hcondH : (Pω[|Aω]).map H = P'[|A₁] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hHm.aemeasurable, hAH,
      ← Measure.restrict_map hHm hA₁m, hPH, ← hAH, hPA]
  have hΦ : (fun ω : Fin n → (Pos d × Pos d) × Config d 2 =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) =ᵐ[Pω]
      (grpEquiv (Phase d) 2 n) ∘ (pairPlace d n) ∘ H := by
    have hall : ∀ᵐ ω ∂Pω, ∀ i, (ω i).2 1 = -(ω i).2 0 := by
      rw [ae_all_iff]
      intro i
      have hq := ((measurePreserving_eval (fun _ : Fin n => cp.prod θ) i).quasiMeasurePreserving)
      exact QuasiMeasurePreserving.ae hq (QuasiMeasurePreserving.ae
        (measurePreserving_snd (μ := cp) (ν := θ)).quasiMeasurePreserving hanti)
    filter_upwards [hall] with ω hω
    rw [grpConfig_zero_eq]
    show grpJoin (fun i => grpPhase W (ω i)) = grpJoin (pairPlace d n (H ω))
    congr 1
    funext i a
    rw [pairPlace_apply]
    fin_cases a
    · refine Prod.ext ?_ ?_ <;> simp [grpPhase, hW0, pmMap, hHdef]
    · refine Prod.ext ?_ ?_ <;> simp [grpPhase, hW0, pmMap, hHdef, hω i, sub_eq_add_neg]
  have hcondac : Pω[|Aω] ≪ Pω := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hs,
      measure_mono_null inter_subset_left h0, smul_zero]
  refine ⟨?_, hPA⟩
  rw [centralLaw, Measure.map_congr (hcondac.ae_le hΦ), ← hcondH,
    Measure.map_map (pairPlace d n).measurable hHm,
    Measure.map_map (grpEquiv (Phase d) 2 n).measurable ((pairPlace d n).measurable.comp hHm)]

/-- The deficit chain on the factored law. -/
theorem entDef_pairPlace_le {n : ℕ} (cp θz : Measure (Phase d)) [IsProbabilityMeasure cp]
    [IsProbabilityMeasure θz] (hcp : cp ≪ volume) (hθz : θz ≪ volume)
    {A₁ : Set (Fin n → Phase d × Phase d)} (hA₁m : MeasurableSet A₁)
    (hpos : Measure.pi (fun _ : Fin n => cp.prod θz) A₁ ≠ 0) {Bc Bz : ℝ} (hBc : 0 < Bc)
    (hBz : 0 < Bz) :
    (((Measure.pi fun _ : Fin n => cp.prod θz)[|A₁]).map (pairPlace d n)).map
        (grpEquiv (Phase d) 2 n) ≪ volume ∧
      entDef volume ((Bc * Bz) ^ n / ((2 : ℝ) ^ (2 * d)) ^ n)
        ((((Measure.pi fun _ : Fin n => cp.prod θz)[|A₁]).map (pairPlace d n)).map
          (grpEquiv (Phase d) 2 n)) ≤
        (Measure.pi (fun _ : Fin n => cp.prod θz) A₁)⁻¹ *
          (n * (entDef volume Bc cp + entDef volume Bz θz)) := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  set P' := Measure.pi fun _ : Fin n => cp.prod θz with hP'
  have hac : cp.prod θz ≪ (volume : Measure (Phase d × Phase d)) := by
    rw [Measure.volume_eq_prod]; exact hcp.prod hθz
  have hP'ac : P' ≪ Measure.pi fun _ : Fin n => (volume : Measure (Phase d × Phase d)) :=
    pi_absolutelyContinuous hac
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := P') hpos
  have hQy : P'[|A₁] ≪ Measure.pi fun _ : Fin n => (volume : Measure (Phase d × Phase d)) :=
    (Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hs,
        measure_mono_null inter_subset_left h0, smul_zero]).trans hP'ac
  have hB0 : (0 : ℝ) < (Bc * Bz) ^ n := pow_pos (mul_pos hBc hBz) n
  have hc : (0 : ℝ) < ((2 : ℝ) ^ (2 * d)) ^ n := by positivity
  obtain ⟨hKac, hE2⟩ := entDef_map_equiv
    (Measure.pi fun _ : Fin n => (volume : Measure (Phase d × Phase d)))
    (Measure.pi fun _ : Fin n => (volume : Measure (Config d 2))) (pairPlace d n) hc
    (map_volume_pairPlace_symm n) hQy hB0
  obtain ⟨hJac, hE1⟩ := entDef_map_equiv
    (Measure.pi fun _ : Fin n => (volume : Measure (Config d 2)))
    (volume : Measure (Config d (2 * n))) (grpEquiv (Phase d) 2 n) one_pos
    (map_volume_grpEquiv_symm n) hKac (div_pos hB0 hc)
  rw [div_one] at hE1
  refine ⟨hJac, ?_⟩
  rw [hE1, hE2]
  refine (entDef_cond_le _ hP'ac hA₁m hpos hB0).trans (mul_le_mul' le_rfl ?_)
  have h4 := entDef_pi_le (n := n) (volume : Measure (Phase d × Phase d)) hac (Bc * Bz)
  refine h4.trans (mul_le_mul' le_rfl ?_)
  have h5 := entDef_prod_le (volume : Measure (Phase d)) (volume : Measure (Phase d)) hcp hθz
    hBc hBz
  rwa [← Measure.volume_eq_prod] at h5

/-- Fiv3 part 3: the deficit of the central law of `n` pairs (group size `m = 2`). -/
theorem entDef_centralLaw_pair_le {m n : ℕ} (hm : m = 2) (cp : Measure (Pos d × Pos d))
    [IsProbabilityMeasure cp] (hcp : cp ≪ volume) (θ : Measure (Config d m))
    [IsProbabilityMeasure θ] (hθz : θ.map (fun X => castCfg hm X 0) ≪ volume)
    (hanti : ∀ᵐ X ∂θ, castCfg hm X 1 = -castCfg hm X 0)
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hA : MeasurableSet {C : Fin n → Phase d | allowed (fun i => (C i).1) (fun i => (C i).2)})
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X)
    (hpos : Measure.pi (fun _ : Fin n => cp.prod θ)
      {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0)
    {Bc Bz : ℝ} (hBc : 0 < Bc) (hBz : 0 < Bz) :
    centralLaw cp θ allowed W ≪ volume ∧
      entDef volume ((Bc * Bz) ^ n / ((2 : ℝ) ^ (2 * d)) ^ n) (centralLaw cp θ allowed W) ≤
        (Measure.pi (fun _ : Fin n => cp.prod θ)
          {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)})⁻¹ *
          (n * (entDef volume Bc cp + entDef volume Bz (θ.map fun X => castCfg hm X 0))) := by
  subst hm
  have hθz' : θ.map (fun X : Config d 2 => X 0) ≪ volume := by simpa only [castCfg_rfl] using hθz
  have hanti' : ∀ᵐ X ∂θ, X 1 = -X 0 := by simpa only [castCfg_rfl] using hanti
  have hmap : θ.map (fun X => castCfg rfl X 0) = θ.map (fun X : Config d 2 => X 0) := by
    simp only [castCfg_rfl]
  have : IsProbabilityMeasure (θ.map fun X : Config d 2 => X 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨hμ, hPA⟩ := centralLaw_pair_eq cp θ hanti' allowed hA W hW0
  have hfst : Measurable (fun y : Fin n → Phase d × Phase d => fun i => (y i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  rw [hPA] at hpos ⊢
  rw [hμ, hmap]
  exact entDef_pairPlace_le cp _ hcp hθz' (hfst hA) hpos hBc hBz

end KineticRiesz.Impl.LaneG.FailEnt
