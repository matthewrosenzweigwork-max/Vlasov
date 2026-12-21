module

public import KineticRiesz.Impl.LaneG.FailEntDeficit
public import KineticRiesz.Impl.LaneG.FailEntLower

/-!
# th:failure (iv), node Fiv3 (part 2): the entropy deficit under the maps of eq:two (lane F)

PRD-46 route (I4-J0, `s = 0`), source l.6447-6463 ("volume preservation transfers it to either
endpoint", label average). Generic transport of `entDef` (FailEntDeficit):

* `entDef_map_restrict`: a map injective on `S` scaling the reference by `c` on subsets of `S`
  transports the deficit of `Q.restrict S` exactly (level `B ↦ B / c`);
* `entDef_map_le_of_piecewise`: a map that is such a bijection on `S` and the identity off `S`
  (the exact flow, identity off the solvable set) does not increase the deficit (overlaps only add
  density);
* `entDef_map_equiv`: measurable equivalences scaling the reference by `c`.

Configuration layer: `entDef_map_exactFlowAt_le` (G's staged, proved `failure_I2_iface`),
`entDef_map_phaseMap_le`, `entDef_symmLaw_le` (`log N!`), `entDef_mixLaw_le` (`log 2`).

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Real Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

section Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Transport of the deficit of a piece `Q.restrict S` by a map injective on `S` with
`ℓY (E '' A) = c ℓ A` for `A ⊆ S`. -/
theorem entDef_map_restrict (ℓ : Measure X) (ℓY : Measure Y) [SigmaFinite ℓ] [SigmaFinite ℓY]
    {E : X → Y} (hE : Measurable E) {S : Set X} (hS : MeasurableSet S) (hinj : InjOn E S)
    {c : ℝ} (hc : 0 < c)
    (himg : ∀ A ⊆ S, MeasurableSet A → MeasurableSet (E '' A) ∧
      ℓY (E '' A) = ENNReal.ofReal c * ℓ A)
    {Q : Measure X} [IsFiniteMeasure Q] (hQ : Q ≪ ℓ) {B : ℝ} (hB : 0 < B) :
    (Q.restrict S).map E ≪ ℓY ∧
      entDef ℓY (B / c) ((Q.restrict S).map E) =
        ∫⁻ x in S, ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal) ∂Q := by
  set R := (Q.restrict S).map E with hRdef
  have hRapp : ∀ T, MeasurableSet T → R T = Q (E ⁻¹' T ∩ S) := fun T hT => by
    rw [hRdef, Measure.map_apply hE hT, Measure.restrict_apply (hE hT)]
  have hci : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hpre : ∀ A ⊆ S, MeasurableSet A → ℓ A = ENNReal.ofReal c⁻¹ * ℓY (E '' A) := by
    intro A hAS hA
    rw [(himg A hAS hA).2, ← mul_assoc, hci, one_mul]
  have hRac : R ≪ ℓY := by
    refine Measure.AbsolutelyContinuous.mk fun T hT h0 => ?_
    rw [hRapp T hT]
    refine hQ ?_
    rw [hpre _ inter_subset_right ((hE hT).inter hS)]
    have : ℓY (E '' (E ⁻¹' T ∩ S)) = 0 :=
      measure_mono_null (fun y ⟨x, hx, hxy⟩ => hxy ▸ hx.1) h0
    rw [this, mul_zero]
  have hRfin : IsFiniteMeasure R := by rw [hRdef]; infer_instance
  refine ⟨hRac, ?_⟩
  have hrm := Measure.measurable_rnDeriv R ℓY
  have hqm := Measure.measurable_rnDeriv Q ℓ
  -- key identity: `dR/dℓY ∘ E = c⁻¹ dQ/dℓ` a.e. on `S`
  have hkey : ∀ᵐ x ∂(ℓ.restrict S), R.rnDeriv ℓY (E x) = ENNReal.ofReal c⁻¹ * Q.rnDeriv ℓ x := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hrm.comp hE)
      (measurable_const.mul hqm) fun A hA _ => ?_
    rw [Measure.restrict_restrict hA]
    have hA' : MeasurableSet (A ∩ S) := hA.inter hS
    have hmapA : (ℓ.restrict (A ∩ S)).map E = ENNReal.ofReal c⁻¹ • ℓY.restrict (E '' (A ∩ S)) := by
      ext T hT
      rw [Measure.map_apply hE hT, Measure.restrict_apply (hE hT), Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply hT]
      have hsub : E ⁻¹' T ∩ (A ∩ S) ⊆ S := fun x hx => hx.2.2
      rw [hpre _ hsub ((hE hT).inter hA'), inter_comm (E ⁻¹' T), image_inter_preimage,
        inter_comm T]
    have hIm : MeasurableSet (E '' (A ∩ S)) := (himg _ inter_subset_right hA').1
    calc ∫⁻ x in A ∩ S, R.rnDeriv ℓY (E x) ∂ℓ
        = ∫⁻ y, R.rnDeriv ℓY y ∂((ℓ.restrict (A ∩ S)).map E) := (lintegral_map hrm hE).symm
      _ = ENNReal.ofReal c⁻¹ * R (E '' (A ∩ S)) := by
          rw [hmapA, lintegral_smul_measure, smul_eq_mul, Measure.setLIntegral_rnDeriv' hRac hIm]
      _ = ENNReal.ofReal c⁻¹ * Q (A ∩ S) := by
          rw [hRapp _ hIm, hinj.preimage_image_inter inter_subset_right]
      _ = ∫⁻ x in A ∩ S, ENNReal.ofReal c⁻¹ * Q.rnDeriv ℓ x ∂ℓ := by
          rw [lintegral_const_mul _ hqm, Measure.setLIntegral_rnDeriv' hQ hA']
  have hQSac : Q.restrict S ≪ ℓ.restrict S := hQ.restrict S
  unfold entDef
  rw [lintegral_map (measurable_entFun ℓY R (B / c)) hE]
  refine lintegral_congr_ae ?_
  filter_upwards [hQSac.ae_le hkey, ae_restrict_of_ae (Measure.rnDeriv_pos hQ),
    ae_restrict_of_ae (hQ.ae_le (Measure.rnDeriv_lt_top Q ℓ))] with x hx hpos hfin
  rw [hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hc.le),
    Real.log_mul (inv_ne_zero hc.ne') (ENNReal.toReal_pos hpos.ne' hfin.ne).ne',
    Real.log_div hB.ne' hc.ne', Real.log_inv]
  ring_nf

/-- A map that is a reference-preserving bijection on `S` and the identity off `S` does not
increase the deficit. -/
theorem entDef_map_le_of_piecewise (ℓ : Measure X) [SigmaFinite ℓ] {E : X → X}
    (hE : Measurable E) {S : Set X} (hS : MeasurableSet S) (hinj : InjOn E S)
    (himg : ∀ A ⊆ S, MeasurableSet A → MeasurableSet (E '' A) ∧ ℓ (E '' A) = ℓ A)
    (hid : ∀ x ∉ S, E x = x) {Q : Measure X} [IsFiniteMeasure Q] (hQ : Q ≪ ℓ) {B : ℝ}
    (hB : 0 < B) :
    Q.map E ≪ ℓ ∧ entDef ℓ B (Q.map E) ≤ entDef ℓ B Q := by
  have himg1 : ∀ A ⊆ S, MeasurableSet A → MeasurableSet (E '' A) ∧
      ℓ (E '' A) = ENNReal.ofReal 1 * ℓ A := fun A hAS hA => by
    rw [ENNReal.ofReal_one, one_mul]; exact himg A hAS hA
  obtain ⟨hRac, hR⟩ := entDef_map_restrict ℓ ℓ hE hS hinj one_pos himg1 hQ hB
  rw [div_one] at hR
  have hsplit : Q.map E = (Q.restrict S).map E + Q.restrict Sᶜ := by
    ext T hT
    rw [Measure.add_apply, Measure.map_apply hE hT, Measure.map_apply hE hT,
      Measure.restrict_apply (hE hT), Measure.restrict_apply hT,
      ← measure_inter_add_sdiff (E ⁻¹' T) hS]
    congr 1
    congr 1
    ext x
    simp only [Set.mem_sdiff, mem_preimage, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hid x h2 ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hid x h2).symm ▸ h1, h2⟩
  have hac2 : Q.restrict Sᶜ ≪ ℓ :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hQ
  have hacM : Q.map E ≪ ℓ := by rw [hsplit]; exact hRac.add_left hac2
  refine ⟨hacM, ?_⟩
  have hR1 : (Q.restrict S).map E ≤ ENNReal.ofReal 1 • Q.map E := by
    rw [ENNReal.ofReal_one, one_smul, hsplit]; exact Measure.le_add_right le_rfl
  have hR2 : Q.restrict Sᶜ ≤ ENNReal.ofReal 1 • Q.map E := by
    rw [ENNReal.ofReal_one, one_smul, hsplit]; exact Measure.le_add_left le_rfl
  have h1 := lintegral_entFun_le_of_le ℓ hRac hacM hB one_pos hR1
  have h2 := lintegral_entFun_le_of_le ℓ hac2 hacM hB one_pos hR2
  rw [mul_one, hR] at h1
  rw [mul_one, entDef_restrict ℓ hQ hS.compl] at h2
  unfold entDef
  set F := fun x => ENNReal.ofReal (log B - log ((Q.map E).rnDeriv ℓ x).toReal) with hF
  change ∫⁻ x, F x ∂(Q.map E) ≤ _
  rw [hsplit, lintegral_add_measure]
  exact (add_le_add h1 h2).trans_eq (lintegral_add_compl _ hS)

/-- Measurable equivalences with `ℓY.map e.symm = c • ℓ`. -/
theorem entDef_map_equiv (ℓ : Measure X) (ℓY : Measure Y) [SigmaFinite ℓ] [SigmaFinite ℓY]
    (e : X ≃ᵐ Y) {c : ℝ} (hc : 0 < c) (he : ℓY.map e.symm = ENNReal.ofReal c • ℓ)
    {Q : Measure X} [IsFiniteMeasure Q] (hQ : Q ≪ ℓ) {B : ℝ} (hB : 0 < B) :
    Q.map e ≪ ℓY ∧ entDef ℓY (B / c) (Q.map e) = entDef ℓ B Q := by
  have himg : ∀ A ⊆ (univ : Set X), MeasurableSet A → MeasurableSet (e '' A) ∧
      ℓY (e '' A) = ENNReal.ofReal c * ℓ A := fun A _ hA => by
    rw [MeasurableEquiv.image_eq_preimage_symm]
    refine ⟨e.symm.measurable hA, ?_⟩
    rw [← Measure.map_apply e.symm.measurable hA, he, Measure.smul_apply, smul_eq_mul]
  have h := entDef_map_restrict ℓ ℓY e.measurable MeasurableSet.univ e.injective.injOn hc himg hQ hB
  rw [Measure.restrict_univ] at h
  exact h

/-- Measure-preserving maps with a measurable inverse preserve the deficit. -/
theorem entDef_map_of_inverse (ℓ : Measure X) [SigmaFinite ℓ] {f g : X → X} (hf : Measurable f)
    (hg : Measurable g) (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
    (hmp : MeasurePreserving f ℓ ℓ) {Q : Measure X} [IsFiniteMeasure Q] (hQ : Q ≪ ℓ) {B : ℝ}
    (hB : 0 < B) : Q.map f ≪ ℓ ∧ entDef ℓ B (Q.map f) = entDef ℓ B Q := by
  let e : X ≃ᵐ X := ⟨⟨f, g, hgf, hfg⟩, hf, hg⟩
  have he : ℓ.map e.symm = ENNReal.ofReal 1 • ℓ := by
    rw [ENNReal.ofReal_one, one_smul]
    exact (MeasurePreserving.symm e hmp).map_eq
  have h := entDef_map_equiv ℓ ℓ e one_pos he hQ hB
  rw [div_one] at h
  exact h

end Generic

section Config

variable {d N : ℕ}

theorem measurePreserving_comp_perm (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Z : Config d N => Z ∘ σ) volume volume := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  refine ⟨measurable_comp_perm σ, ?_⟩
  rw [volume_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun Z : Config d N => Z ∘ σ) ⁻¹' univ.pi s = univ.pi fun j => s (σ.symm j) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [Measure.map_apply (measurable_comp_perm σ) (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => volume (s i))

/-- Relabelling preserves the deficit. -/
theorem entDef_map_comp_perm (σ : Equiv.Perm (Fin N)) {Q : Measure (Config d N)} [IsFiniteMeasure Q]
    (hQ : Q ≪ volume) {B : ℝ} (hB : 0 < B) :
    Q.map (fun Z => Z ∘ σ) ≪ volume ∧
      entDef volume B (Q.map fun Z => Z ∘ σ) = entDef volume B Q := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  refine entDef_map_of_inverse volume (measurable_comp_perm σ) (measurable_comp_perm σ.symm)
    (fun Z => ?_) (fun Z => ?_) (measurePreserving_comp_perm σ) hQ hB
  · funext i; simp
  · funext i; simp

/-- The label average costs `log N!`. -/
theorem entDef_symmLaw_le {Q : Measure (Config d N)} [IsFiniteMeasure Q] (hQ : Q ≪ volume)
    {B : ℝ} (hB : 0 < B) :
    symmLaw Q ≪ volume ∧
      entDef volume B (symmLaw Q) ≤ entDef volume (B * (Fintype.card (Equiv.Perm (Fin N)) : ℕ)) Q := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  set K := Fintype.card (Equiv.Perm (Fin N)) with hK
  have hK0 : K ≠ 0 := Fintype.card_ne_zero
  have hk : ∀ σ : Equiv.Perm (Fin N), Q.map (fun Z : Config d N => Z ∘ σ) ≪ volume :=
    fun σ => (entDef_map_comp_perm σ hQ hB).1
  have hsymm : symmLaw Q ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [symmLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    simp [fun σ => hk σ h0]
  refine ⟨hsymm, ?_⟩
  have h := entDef_sum_smul_le Finset.univ volume (fun σ : Equiv.Perm (Fin N) =>
    Q.map fun Z : Config d N => Z ∘ σ) hk hK0 hB (Q := symmLaw Q) rfl
  refine h.trans ?_
  have hKpos : (0 : ℝ) < B * K := mul_pos hB (by exact_mod_cast Nat.pos_of_ne_zero hK0)
  simp_rw [fun σ => (entDef_map_comp_perm σ hQ hKpos).2]
  rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hK0) (ENNReal.natCast_ne_top K), one_mul]

/-- The equal two-component mixture costs `log 2`. -/
theorem entDef_mixLaw_le {Q₁ Q₂ : Measure (Config d N)} [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    (h₁ : Q₁ ≪ volume) (h₂ : Q₂ ≪ volume) {B : ℝ} (hB : 0 < B) :
    mixLaw Q₁ Q₂ ≪ volume ∧
      entDef volume B (mixLaw Q₁ Q₂) ≤
        (2 : ℝ≥0∞)⁻¹ * (entDef volume (B * (2 : ℕ)) Q₁ + entDef volume (B * (2 : ℕ)) Q₂) := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have hk : ∀ k : Fin 2, (![Q₁, Q₂] k) ≪ volume := fun k => by
    fin_cases k
    · exact h₁
    · exact h₂
  have : ∀ k : Fin 2, IsFiniteMeasure (![Q₁, Q₂] k) := fun k => by
    fin_cases k
    · show IsFiniteMeasure Q₁; infer_instance
    · show IsFiniteMeasure Q₂; infer_instance
  have hmix : mixLaw Q₁ Q₂ = ((2 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k : Fin 2, ![Q₁, Q₂] k := by
    rw [Fin.sum_univ_two, mixLaw]; simp
  refine ⟨?_, ?_⟩
  · rw [mixLaw]
    exact Measure.AbsolutelyContinuous.mk fun A hA h0 => by
      rw [Measure.smul_apply, Measure.add_apply, h₁ h0, h₂ h0, add_zero, smul_zero]
  · have h := entDef_sum_smul_le Finset.univ volume (fun k : Fin 2 => ![Q₁, Q₂] k) hk
      (by norm_num) hB hmix
    rw [Fin.sum_univ_two] at h
    simpa using h

/-- The exact flow (identity off the solvable set) does not increase the deficit. -/
theorem entDef_map_exactFlowAt_le {s lam h : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h) {Q : Measure (Config d N)}
    [IsFiniteMeasure Q] (hQ : Q ≪ volume) {B : ℝ} (hB : 0 < B) :
    Q.map (exactFlowAt (odeField s lam) (-h) h t) ≪ volume ∧
      entDef volume B (Q.map (exactFlowAt (odeField s lam) (-h) h t)) ≤ entDef volume B Q := by
  classical
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  obtain ⟨Φ, hsolm, hΦm, hagree, hinj⟩ := failure_I2_iface d N s lam h hs hlam hh
  have hsolm' : MeasurableSet (solSet d N s lam h) := hsolm
  set E := exactFlowAt (odeField s lam) (-h) h t with hEdef
  have hEpw : E = (solSet d N s lam h).piecewise (Φ t) id :=
    funext (exactFlowAt_eq_piecewise hagree ht)
  have hEm : Measurable E := by rw [hEpw]; exact (hΦm t).piecewise hsolm' measurable_id
  have hEΦ : EqOn E (Φ t) (solSet d N s lam h) := fun Z hZ => by
    rw [hEpw, piecewise_eq_of_mem _ _ _ hZ]
  refine entDef_map_le_of_piecewise volume hEm hsolm' (((hinj t ht).1).congr hEΦ.symm)
    (fun A hAS hA => ?_) (fun Z hZ => ?_) hQ hB
  · rw [(hEΦ.mono hAS).image_eq]
    exact (hinj t ht).2 A hAS hA
  · rw [hEpw, piecewise_eq_of_notMem _ _ _ hZ]; rfl

/-- The phase map `S` (velocity/position isometry) preserves the deficit. -/
theorem entDef_map_phaseMap (L : Pos d ≃ₗᵢ[ℝ] Pos d) {Q : Measure (Config d N)} [IsFiniteMeasure Q]
    (hQ : Q ≪ volume) {B : ℝ} (hB : 0 < B) :
    Q.map (phaseMap L) ≪ volume ∧ entDef volume B (Q.map (phaseMap L)) = entDef volume B Q := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  refine entDef_map_of_inverse volume (measurable_phaseMap' L) (measurable_phaseMap' L.symm)
    (phaseMap_symm_phaseMap L) (fun Z => ?_) (measurePreserving_phaseMap L) hQ hB
  have := phaseMap_symm_phaseMap L.symm Z
  simpa using this

end Config

end KineticRiesz.Impl.LaneG.FailEnt
