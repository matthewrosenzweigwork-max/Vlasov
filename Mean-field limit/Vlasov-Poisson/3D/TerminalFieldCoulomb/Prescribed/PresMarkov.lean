import Mathlib
import TerminalFieldCoulomb.Prescribed.Brownian3
import TerminalFieldCoulomb.Prescribed.PresFlowVolume

/-!
# Markov property of the prescribed process (for `pres_backward_equation`, the corresponding source passage)

* `presFlow_flow`: cocycle property `Ψ_{r,t} ∘ Ψ_{s,r} = Ψ_{s,t}` (pathwise).
* `presFlow_congr_incr`: `Ψ_{r,t}` depends on the noise path only through its increments
  `w τ - w r`, `τ ∈ [r, t]`.
* `indep_past_future`: for a three-dimensional Brownian motion, the σ-algebra of the path up to
  time `r` and the σ-algebra of the increments after `r`, both completed by the null sets, are
  independent (Mathlib's weak Markov property `IsPreBrownianReal.indepFun_shift` per coordinate,
  combined over the independent coordinates by the vendored HRS lemma `indep_iSup_of_pairs`).
* `pres_markov`: for `0 ≤ s ≤ r ≤ t` and bounded continuous `φ`,
  `P_{s,t} φ (z) = E[P_{r,t} φ (Ψ_{s,r}(z))]`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

/-! ### Pathwise facts -/

section Pathwise

variable {E : ℝ → Space → Space} {w w' : ℝ → Space}

/-- **Cocycle property** of the prescribed flow. -/
theorem presFlow_flow (hE : IsLipSpaceField E) (hw : Continuous w) (s r : ℝ) (z : Phase)
    (t : ℝ) : presFlow E w r (presFlow E w s z r) t = presFlow E w s z t := by
  have hc := continuous_presFlow hE hw s z
  have hcv : Continuous fun τ => (presFlow E w s z τ).vel := continuous_vel.comp hc
  have hcE : Continuous fun τ => E τ (presFlow E w s z τ).pos :=
    hE.continuous.comp (continuous_id.prodMk (continuous_pos.comp hc))
  have := eq_presFlow_of_integral hE hw (s := r) (z := presFlow E w s z r) hc (fun t => by
    obtain ⟨h1, h2⟩ := presFlow_integral hE hw s z t
    obtain ⟨h1', h2'⟩ := presFlow_integral hE hw s z r
    constructor
    · rw [h1, h1', add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hcv.intervalIntegrable _ _) (hcv.intervalIntegrable _ _)]
    · rw [h2, h2', ← intervalIntegral.integral_add_adjacent_intervals
        (hcE.intervalIntegrable s r) (hcE.intervalIntegrable r t)]
      abel)
  exact (congrFun this t).symm

theorem exists_lipschitz_uIcc (hE : IsLipSpaceField E) (r t : ℝ) :
    ∃ K : ℝ≥0, ∀ τ ∈ uIcc r t, LipschitzWith K (charField E τ) := by
  obtain ⟨K, hK⟩ := hE.isLipField.lipschitz (max |r| |t|)
  refine ⟨K, fun τ hτ => hK τ ?_⟩
  have h : |τ| ≤ max |r| |t| := by
    rcases mem_uIcc.1 hτ with h | h
    · exact abs_le_max_abs_abs h.1 h.2
    · rw [max_comm]; exact abs_le_max_abs_abs h.1 h.2
  exact ⟨by linarith [neg_abs_le τ], (le_abs_self τ).trans h⟩

/-- **Locality**: the prescribed flow from `r` to `t` only depends on the noise increments
`w τ - w r` for `τ` between `r` and `t`. -/
theorem presFlow_congr_incr (hE : IsLipSpaceField E) (hw : Continuous w) (hw' : Continuous w')
    {r t : ℝ} (h : ∀ τ ∈ uIcc r t, w τ - w r = w' τ - w' r) (x : Phase) :
    presFlow E w r x t = presFlow E w' r x t := by
  set w'' : ℝ → Space := fun τ => w' τ + (w r - w' r) with hw''
  have hw''c : Continuous w'' := hw'.add continuous_const
  -- shift invariance
  have h2 : presFlow E w' r x = presFlow E w'' r x := by
    refine eq_presFlow_of_integral hE hw''c (continuous_presFlow hE hw' r x) fun τ => ?_
    obtain ⟨h1, h2⟩ := presFlow_integral hE hw' r x τ
    refine ⟨h1, ?_⟩
    rw [h2]; simp only [hw'']; abel
  rw [h2]
  -- locality
  obtain ⟨K, hK⟩ := exists_lipschitz_uIcc hE r t
  have := dist_presFlow_le hE hw hw''c hK (δ := 0) (fun τ hτ => by
    rw [dist_eq_norm, hw'']
    have := h τ hτ
    rw [show w τ - (w' τ + (w r - w' r)) = (w τ - w r) - (w' τ - w' r) by abel, this, sub_self,
      norm_zero]) x
  simp only [mul_zero, zero_mul, add_zero] at this
  exact dist_le_zero.1 this

end Pathwise

/-! ### Independence of past and future increments -/

section Independence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Bm : ℝ≥0 → Ω → Space}

/-- The σ-algebra of the path up to time `r`. -/
def pastSigma (Bm : ℝ≥0 → Ω → Space) (r : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ k : Fin 3, MeasurableSpace.comap (fun ω (τ : Iic r) => Bm τ ω k) inferInstance

/-- The σ-algebra of the increments after time `r`. -/
def futureSigma (Bm : ℝ≥0 → Ω → Space) (r : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ k : Fin 3, MeasurableSpace.comap (fun ω (τ : ℝ≥0) => Bm (r + τ) ω k - Bm r ω k)
    inferInstance

theorem measurable_space_of_coord {m : MeasurableSpace Ω} {f : Ω → Space}
    (h : ∀ k, Measurable[m] fun ω => f ω k) : Measurable[m] f := by
  have e : f = fun ω => WithLp.toLp 2 (fun k => f ω k) := rfl
  rw [e]
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (measurable_pi_iff.2 h)

theorem measurable_past (r : ℝ≥0) {τ : ℝ≥0} (hτ : τ ≤ r) :
    Measurable[pastSigma Bm r] (Bm τ) := by
  refine measurable_space_of_coord fun k => ?_
  have h1 : Measurable[MeasurableSpace.comap (fun ω (τ : Iic r) => Bm τ ω k) inferInstance]
      (fun ω (τ : Iic r) => Bm τ ω k) := Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply (⟨τ, hτ⟩ : Iic r)).comp h1).mono
    (le_iSup (fun k : Fin 3 => MeasurableSpace.comap (fun ω (τ : Iic r) => Bm τ ω k)
      inferInstance) k) le_rfl

theorem measurable_future (r τ : ℝ≥0) :
    Measurable[futureSigma Bm r] (fun ω => Bm (r + τ) ω - Bm r ω) := by
  refine measurable_space_of_coord fun k => ?_
  have h1 : Measurable[MeasurableSpace.comap
      (fun ω (τ : ℝ≥0) => Bm (r + τ) ω k - Bm r ω k) inferInstance]
      (fun ω (τ : ℝ≥0) => Bm (r + τ) ω k - Bm r ω k) := Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply τ).comp h1).mono (le_iSup (fun k : Fin 3 =>
    MeasurableSpace.comap (fun ω (τ : ℝ≥0) => Bm (r + τ) ω k - Bm r ω k) inferInstance) k) le_rfl

/-- **Past and future increments are independent**, also after completing both σ-algebras with
the null sets. -/
theorem indep_past_future [IsProbabilityMeasure P] (hB : IsBrownian3 P Bm) (r : ℝ≥0) :
    Indep (HRS.nullSets P ⊔ pastSigma Bm r) (HRS.nullSets P ⊔ futureSigma Bm r) P := by
  set path : Fin 3 → Ω → ℝ≥0 → ℝ := fun k ω τ => Bm τ ω k
  have hpath : ∀ k, Measurable (path k) := fun k =>
    measurable_pi_iff.2 fun τ => (measurable_pi_apply k).comp
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp (hB.1 τ))
  set C : Fin 3 → MeasurableSpace Ω := fun k => MeasurableSpace.comap (path k) inferInstance
  have hCle : ∀ k, C k ≤ mΩ := fun k => (hpath k).comap_le
  have hC : iIndep C P := (iIndepFun_iff_iIndep _ _ _).1 hB.2.2
  set Y : Fin 3 → MeasurableSpace Ω := fun k =>
    MeasurableSpace.comap (fun ω (τ : Iic r) => Bm τ ω k) inferInstance
  set Z : Fin 3 → MeasurableSpace Ω := fun k =>
    MeasurableSpace.comap (fun ω (τ : ℝ≥0) => Bm (r + τ) ω k - Bm r ω k) inferInstance
  have hY : ∀ k, Y k ≤ C k := by
    intro k
    have : (fun ω (τ : Iic r) => Bm τ ω k) = (fun x : ℝ≥0 → ℝ => fun τ : Iic r => x τ) ∘ path k :=
      rfl
    simp only [Y, C, this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun τ => measurable_pi_apply _).comap_le
  have hZ : ∀ k, Z k ≤ C k := by
    intro k
    have : (fun ω (τ : ℝ≥0) => Bm (r + τ) ω k - Bm r ω k) =
        (fun x : ℝ≥0 → ℝ => fun τ : ℝ≥0 => x (r + τ) - x r) ∘ path k := rfl
    simp only [Z, C, this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun (τ : ℝ≥0) =>
      (measurable_pi_apply (r + τ)).sub (measurable_pi_apply r) :
        Measurable fun x : ℝ≥0 → ℝ => fun τ : ℝ≥0 => x (r + τ) - x r).comap_le
  have hYZ : ∀ k, Indep (Y k) (Z k) P := fun k =>
    ((IndepFun_iff_Indep _ _ P).1
      ((hB.2.1 k).toIsPreBrownianReal.indepFun_shift r)).symm
  have hPF : Indep (pastSigma Bm r) (futureSigma Bm r) P :=
    HRS.indep_iSup_of_pairs P C Y Z hCle hC hY hZ hYZ
  have hPle : pastSigma Bm r ≤ mΩ := iSup_le fun k => (hY k).trans (hCle k)
  have hFle : futureSigma Bm r ≤ mΩ := iSup_le fun k => (hZ k).trans (hCle k)
  have hN : ∀ s, MeasurableSet[HRS.nullSets P] s → MeasurableSet s ∧ (P s = 0 ∨ P sᶜ = 0) :=
    fun s hs => (HRS.measurableSet_nullSets_iff P s).1 hs
  have hNle := HRS.nullSets_le (mΩ := mΩ) P
  have h1 : Indep (futureSigma Bm r) (HRS.nullSets P ⊔ pastSigma Bm r) P :=
    HRS.indep_sup_right_of_indep P hNle hFle hPle hPF.symm
      (HRS.indep_of_null_or_conull P hN (sup_le hFle hPle))
  exact HRS.indep_sup_right_of_indep P hNle (sup_le hNle hPle) hFle h1.symm
    (HRS.indep_of_null_or_conull P hN (sup_le (sup_le hNle hPle) hFle))

end Independence

/-! ### The Markov property -/

section Markov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Bm : ℝ≥0 → Ω → Space}
  {E : ℝ → Space → Space}

theorem continuous_presTransition_initial [IsProbabilityMeasure P] (hB : IsBrownian3 P Bm)
    (ν : ℝ) (hE : IsLipSpaceField E) {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ}
    (hφb : ∀ z, |φ z| ≤ A) (s t : ℝ) : Continuous (presTransition P Bm ν E s t φ) :=
  continuous_of_dominated (bound := fun _ => A)
    (fun z => aestronglyMeasurable_presFlow hE hB.1 hB.ae_continuous hφ s t z)
    (fun z => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _)
    (integrable_const _) (Eventually.of_forall fun ω => hφ.comp (continuous_presFlow_initial _ s t))

/-- A path that is continuous on a measurable set, as a measurable `C(ℝ, ℝ³)`-valued map. -/
theorem measurable_contPath {Z : Type*} [MeasurableSpace Z] {G : Set Z} [∀ ω, Decidable (ω ∈ G)]
    (hG : MeasurableSet G)
    {f : Z → ℝ → Space} (hc : ∀ ω ∈ G, Continuous (f ω)) (hm : ∀ τ, Measurable fun ω => f ω τ) :
    Measurable fun ω => if h : ω ∈ G then (⟨f ω, hc ω h⟩ : C(ℝ, Space)) else 0 := by
  rw [ContinuousMap.measurable_iff_eval]
  intro τ
  have e : (fun ω => (if h : ω ∈ G then (⟨f ω, hc ω h⟩ : C(ℝ, Space)) else 0) τ) =
      G.indicator fun ω => f ω τ := by
    funext ω
    by_cases h : ω ∈ G
    · simp only [dif_pos h, indicator_of_mem h]; rfl
    · simp only [dif_neg h, indicator_of_notMem h]; rfl
  rw [e]
  exact (hm τ).indicator hG

/-- **Markov property of the prescribed process**: for `0 ≤ s ≤ r ≤ t`,
`P_{s,t} φ (z) = E[P_{r,t} φ (Ψ_{s,r}(z))]`. -/
theorem pres_markov [IsProbabilityMeasure P] (hB : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsLipSpaceField E) {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ}
    (hφb : ∀ z, |φ z| ≤ A) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (z : Phase) :
    presTransition P Bm ν E s t φ z =
      ∫ ω, presTransition P Bm ν E r t φ (presFlow E (noisePath Bm ν ω) s z r) ∂P := by
  classical
  have hr : 0 ≤ r := hs.trans hsr
  set rN : ℝ≥0 := ⟨r, hr⟩ with hrN
  have hrN' : r.toNNReal = rN := by rw [hrN]; exact Real.toNNReal_of_nonneg hr
  -- the good set of continuous paths
  set S := toMeasurable P {ω | ¬ Continuous fun τ => Bm τ ω}
  have hS0 : P S = 0 := by rw [measure_toMeasurable]; exact hB.ae_continuous
  set G := Sᶜ with hGdef
  have hGN : MeasurableSet[HRS.nullSets P] G :=
    MeasurableSet.compl (MeasurableSpace.measurableSet_generateFrom
      ⟨measurableSet_toMeasurable _ _, hS0⟩)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have : {a | ¬ a ∈ G} = S := by ext a; simp [hGdef]
    rw [this]; exact hS0
  have hcont : ∀ ω ∈ G, Continuous (noisePath Bm ν ω) := by
    intro ω hω
    have : Continuous fun τ => Bm τ ω := by
      by_contra hne; exact hω (subset_toMeasurable _ _ hne)
    exact (this.comp continuous_real_toNNReal).const_smul (Real.sqrt (2 * ν))
  -- past and future continuous paths
  set fP : Ω → ℝ → Space := fun ω τ => noisePath Bm ν ω (min τ r) with hfP
  set fF : Ω → ℝ → Space := fun ω τ => noisePath Bm ν ω (max τ r) - noisePath Bm ν ω r
    with hfF
  have hfPc : ∀ ω ∈ G, Continuous (fP ω) := fun ω h =>
    (hcont ω h).comp (continuous_id.min continuous_const)
  have hfFc : ∀ ω ∈ G, Continuous (fF ω) := fun ω h =>
    ((hcont ω h).comp (continuous_id.max continuous_const)).sub continuous_const
  set gP : Ω → C(ℝ, Space) := fun ω => if h : ω ∈ G then ⟨fP ω, hfPc ω h⟩ else 0 with hgP
  set gF : Ω → C(ℝ, Space) := fun ω => if h : ω ∈ G then ⟨fF ω, hfFc ω h⟩ else 0 with hgF
  have hgPm : Measurable[HRS.nullSets P ⊔ pastSigma Bm rN] gP := by
    refine @measurable_contPath Ω (HRS.nullSets P ⊔ pastSigma Bm rN) G _
      (le_sup_left (a := HRS.nullSets P) _ hGN) fP hfPc fun τ => ?_
    have hle : (min τ r).toNNReal ≤ rN := by
      rw [← hrN']; exact Real.toNNReal_le_toNNReal (min_le_right _ _)
    exact ((measurable_past (Bm := Bm) rN hle).const_smul (Real.sqrt (2 * ν))).mono
      le_sup_right le_rfl
  have hgFm : Measurable[HRS.nullSets P ⊔ futureSigma Bm rN] gF := by
    refine @measurable_contPath Ω (HRS.nullSets P ⊔ futureSigma Bm rN) G _
      (le_sup_left (a := HRS.nullSets P) _ hGN) fF hfFc fun τ => ?_
    have ht : (max τ r).toNNReal = rN + (max τ r - r).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ (hr.trans (le_max_right _ _)),
        Real.coe_toNNReal _ (sub_nonneg.2 (le_max_right _ _))]
      show max τ r = r + (max τ r - r); ring
    have e : (fun ω => fF ω τ) = fun ω =>
        Real.sqrt (2 * ν) • (Bm (rN + (max τ r - r).toNNReal) ω - Bm rN ω) := by
      funext ω
      simp only [hfF, noisePath, ht, hrN', smul_sub]
    rw [e]
    exact ((measurable_future (Bm := Bm) rN _).const_smul (Real.sqrt (2 * ν))).mono
      le_sup_right le_rfl
  set X : Ω → Phase := fun ω => presFlow E (gP ω) s z r with hXdef
  have hX : Measurable[HRS.nullSets P ⊔ pastSigma Bm rN] X :=
    (continuous_presFlow_path hE s r z).measurable.comp hgPm
  -- independence
  have hind : IndepFun X gF P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le (indep_past_future hB rN) hX.comap_le hgFm.comap_le
  have hcoord : ∀ (τ : ℝ≥0) (k : Fin 3), Measurable fun ω => Bm τ ω k := fun τ k =>
    (measurable_pi_apply k).comp
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp (hB.1 τ))
  have hle1 : HRS.nullSets P ⊔ pastSigma Bm rN ≤ ‹MeasurableSpace Ω› :=
    sup_le (HRS.nullSets_le P) (iSup_le fun k =>
      (measurable_pi_iff.2 fun (τ : Iic rN) => hcoord τ k :
        Measurable fun ω (τ : Iic rN) => Bm τ ω k).comap_le)
  have hle2 : HRS.nullSets P ⊔ futureSigma Bm rN ≤ ‹MeasurableSpace Ω› :=
    sup_le (HRS.nullSets_le P) (iSup_le fun k =>
      (measurable_pi_iff.2 fun (τ : ℝ≥0) => (hcoord (rN + τ) k).sub (hcoord rN k) :
        Measurable fun ω (τ : ℝ≥0) => Bm (rN + τ) ω k - Bm rN ω k).comap_le)
  have hXm : Measurable X := hX.mono hle1 le_rfl
  have hYm : Measurable gF := hgFm.mono hle2 le_rfl
  -- the integrand on `Phase × C(ℝ, ℝ³)`
  set F : Phase × C(ℝ, Space) → ℝ := fun p => φ (presFlow E p.2 r p.1 t) with hF
  have hFm : Measurable F :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x (y : C(ℝ, Space)) =>
      φ (presFlow E y r x t)) (fun y => hφ.comp (continuous_presFlow_initial _ r t))
      (fun x => (hφ.comp (continuous_presFlow_path hE r t x)).measurable)
  have hFb : ∀ p, ‖F p‖ ≤ A := fun p => by rw [Real.norm_eq_abs]; exact hφb _
  set μX := P.map X
  set μY := P.map gF
  -- pathwise identities on the good set
  have hPast : ∀ ω ∈ G, X ω = presFlow E (noisePath Bm ν ω) s z r := by
    intro ω hω
    simp only [hXdef, hgP, dif_pos hω]
    refine presFlow_congr_incr hE (hfPc ω hω) (hcont ω hω) (fun τ hτ => ?_) z
    rw [uIcc_of_le hsr] at hτ
    simp only [ContinuousMap.coe_mk, hfP, min_eq_left hτ.2, min_eq_left hsr]
  have hFut : ∀ x, ∀ ω ∈ G, F (x, gF ω) = φ (presFlow E (noisePath Bm ν ω) r x t) := by
    intro x ω hω
    simp only [hF, hgF, dif_pos hω]
    congr 1
    refine presFlow_congr_incr hE (hfFc ω hω) (hcont ω hω) (fun τ hτ => ?_) x
    rw [uIcc_of_le hrt] at hτ
    simp only [ContinuousMap.coe_mk, hfF, max_eq_left hτ.1, max_self, sub_self, sub_zero]
  have hM1 : ∀ ω ∈ G, φ (presFlow E (noisePath Bm ν ω) s z t) = F (X ω, gF ω) := by
    intro ω hω
    rw [hFut _ ω hω, hPast ω hω, presFlow_flow hE (hcont ω hω)]
  -- the computation
  have h1 : presTransition P Bm ν E s t φ z = ∫ ω, F (X ω, gF ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hGae] with ω hω using hM1 ω hω
  have h2 : ∫ ω, F (X ω, gF ω) ∂P = ∫ p, F p ∂(P.map fun ω => (X ω, gF ω)) :=
    (integral_map (hXm.prodMk hYm).aemeasurable hFm.aestronglyMeasurable).symm
  have h3 : P.map (fun ω => (X ω, gF ω)) = μX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hind
  have hFi : Integrable F (μX.prod μY) :=
    Integrable.of_bound hFm.aestronglyMeasurable A (Eventually.of_forall hFb)
  have hGf : ∀ x, ∫ y, F (x, y) ∂μY = presTransition P Bm ν E r t φ x := by
    intro x
    show ∫ y, F (x, y) ∂(P.map gF) = _
    rw [integral_map (f := fun y => F (x, y)) hYm.aemeasurable
      (hFm.comp measurable_prodMk_left).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hGae] with ω hω using hFut x ω hω
  have hu_c := continuous_presTransition_initial hB ν hE hφ hφb r t
  rw [h1, h2, h3, integral_prod F hFi]
  simp only [hGf]
  rw [integral_map hXm.aemeasurable hu_c.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hGae] with ω hω
  rw [hPast ω hω]

end Markov

end TerminalFieldCoulomb.Prescribed
