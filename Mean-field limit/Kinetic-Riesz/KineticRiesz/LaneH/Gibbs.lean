module

public import KineticRiesz.Shared.Basic
public import KineticRiesz.Shared.Vlasov
public import KineticRiesz.Shared.Particles
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import KineticRiesz.Frozen.LaneH.PotP
public import KineticRiesz.Frozen.LaneH.PotI
public import KineticRiesz.Frozen.LaneH.ModEnergyWellDefined
public import KineticRiesz.Frozen.LaneH.ModEnergy
public import KineticRiesz.Frozen.LaneH.PartitionFn
public import KineticRiesz.Frozen.LaneH.GibbsRef
public import KineticRiesz.Frozen.LaneH.EqGibbs

/-! # Lane H checked helpers: PRD-2 end to end (`log Z_{N,β}` for `0 < s < d`, proof of pr:gibbs l.8328-8351)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
This module is the single-file union of `GibbsJensen.lean` (sha bcaa30bc…, Step 1, verbatim) and `VR.lean` v2
(sha 1d6327a8…, Steps 2-4, verbatim), followed by the assembly: the `P₀`-a.e. distinctness of positions (R-3)
and the two-sided bound `0 ≤ log Z_{N,β} ≤ β C N^{s/d}`, hence `N⁻¹ sup_{β∈[0,B]} |log Z_{N,β}| → 0`.
It supersedes both files (land only this one; the two copies would clash). -/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneH

open MeasureTheory KineticRiesz
open scoped ENNReal NNReal

-- v5: `potP`, `potI`, `ModEnergyWellDefined`, `modEnergy`, `partitionFn` are imported from Frozen/LaneH (FREEZE-3).

/-- Jensen for `exp` as a lower integral: `exp(∫ g dP) ≤ ∫⁻ exp(g) dP` for a probability measure and an
integrable `g` (no integrability of `exp ∘ g` assumed). -/
theorem ofReal_exp_integral_le_lintegral {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {g : α → ℝ} (hg : Integrable g P) :
    ENNReal.ofReal (Real.exp (∫ a, g a ∂P)) ≤ ∫⁻ a, ENNReal.ofReal (Real.exp (g a)) ∂P := by
  by_cases htop : ∫⁻ a, ENNReal.ofReal (Real.exp (g a)) ∂P = ∞
  · rw [htop]
    exact le_top
  have hmeas : AEStronglyMeasurable (fun a => Real.exp (g a)) P :=
    Real.continuous_exp.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[P] fun a => Real.exp (g a) :=
    Filter.Eventually.of_forall fun a => (Real.exp_pos _).le
  have hint : Integrable (fun a => Real.exp (g a)) P :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr htop)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_le_ofReal <|
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hg hint

/-- Jensen lower bound for the partition function (l.8328-8329): if `𝒟_N` is `P₀`-integrable, then
`Z_{N,β} ≥ exp(-β E_{P₀} 𝒟_N)`, for every real `β`. -/
theorem partitionFn_ge_exp {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (N : ℕ)
    (hD : Integrable (modEnergy (N := N) s f₀) (prodLaw f₀ N)) (β : ℝ) :
    ENNReal.ofReal (Real.exp (-β * ∫ Z, modEnergy s f₀ Z ∂(prodLaw f₀ N))) ≤ partitionFn s N f₀ β := by
  have : IsProbabilityMeasure (densMeas f₀) := by
    obtain ⟨hnn, hint, hone⟩ := hf
    constructor
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hone,
      ENNReal.ofReal_one]
  have : IsProbabilityMeasure (prodLaw f₀ N) := by
    unfold prodLaw
    infer_instance
  rw [partitionFn, ← integral_const_mul]
  exact ofReal_exp_integral_le_lintegral _ (hD.const_mul (-β))

/-- The `log` form: `log Z_{N,β} ≥ -β E_{P₀} 𝒟_N` (with `Z_{N,β} ≠ ∞`, so that `toReal` is genuine). -/
theorem log_partitionFn_ge {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (N : ℕ)
    (hD : Integrable (modEnergy (N := N) s f₀) (prodLaw f₀ N)) (β : ℝ)
    (hZ : partitionFn s N f₀ β ≠ ∞) :
    -β * ∫ Z, modEnergy s f₀ Z ∂(prodLaw f₀ N) ≤ Real.log (partitionFn s N f₀ β).toReal := by
  have h := partitionFn_ge_exp hf N hD β
  have h2 : Real.exp (-β * ∫ Z, modEnergy s f₀ Z ∂(prodLaw f₀ N)) ≤ (partitionFn s N f₀ β).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hZ).mp h
  have hpos : 0 < (partitionFn s N f₀ β).toReal := (Real.exp_pos _).trans_le h2
  rw [← Real.exp_le_exp, Real.exp_log hpos]
  exact h2

/-! ## `E_{P₀} 𝒟_N = -I/2` for `s > 0` (PRD-2 Step 1, second half; l.3172, l.8328-8329). Route: Tonelli,
using `V ≥ 0` for `s > 0`. -/

section Mean

variable {d : ℕ}

theorem rieszPotential_nonneg {s : ℝ} (hs : 0 < s) (x : Pos d) : 0 ≤ rieszPotential s x := by
  simp only [rieszPotential, hs.ne', ↓reduceIte]
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le

theorem measurable_rieszPotential {s : ℝ} (hs : 0 < s) : Measurable (rieszPotential (d := d) s) := by
  have h : rieszPotential (d := d) s = fun x => ‖x‖ ^ (-s) / s := by
    funext x
    simp only [rieszPotential, hs.ne', ↓reduceIte]
  rw [h]
  fun_prop

theorem spatialDensity_nonneg {f₀ : Phase d → ℝ} (hnn : ∀ z, 0 ≤ f₀ z) (x : Pos d) :
    0 ≤ spatialDensity f₀ x :=
  integral_nonneg fun v => hnn (x, v)

theorem aestronglyMeasurable_spatialDensity {f₀ : Phase d → ℝ} (hint : Integrable f₀) :
    AEStronglyMeasurable (spatialDensity f₀) volume := by
  have hint' : Integrable f₀ ((volume : Measure (Pos d)).prod volume) := hint
  exact hint'.aestronglyMeasurable.integral_prod_right'

theorem isProbabilityMeasure_densMeas' {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) :
    IsProbabilityMeasure (densMeas f₀) := by
  obtain ⟨hnn, hint, hone⟩ := hf
  constructor
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hone,
    ENNReal.ofReal_one]

/-- `∫ φ(x) f₀(x,v) dx dv = ∫ φ ρ₀` for `φ ≥ 0`, as lower integrals. -/
theorem lintegral_fst_densMeas {f₀ : Phase d → ℝ} (hnn : ∀ z, 0 ≤ f₀ z) (hint : Integrable f₀)
    {φ : Pos d → ℝ≥0∞} (hφ : AEMeasurable φ volume) :
    ∫⁻ z, φ z.1 ∂(densMeas f₀) = ∫⁻ x, φ x * ENNReal.ofReal (spatialDensity f₀ x) := by
  have hint' : Integrable f₀ ((volume : Measure (Pos d)).prod volume) := hint
  have hfm : AEMeasurable (fun z => ENNReal.ofReal (f₀ z)) (volume : Measure (Phase d)) :=
    hint.aemeasurable.ennreal_ofReal
  have hφ' : AEMeasurable (fun z : Phase d => φ z.1) (volume : Measure (Phase d)) := by
    exact hφ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  rw [densMeas, lintegral_withDensity_eq_lintegral_mul₀ hfm hφ']
  simp only [Pi.mul_apply]
  rw [show (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume from rfl,
    lintegral_prod _ (by exact hfm.mul hφ')]
  refine lintegral_congr_ae ?_
  filter_upwards [hint'.prod_right_ae] with x hx
  rw [lintegral_mul_const'' _ hx.aemeasurable.ennreal_ofReal, spatialDensity,
    ofReal_integral_eq_lintegral_ofReal hx (Filter.Eventually.of_forall fun v => hnn (x, v)), mul_comm]

theorem map_eval_prodLaw {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) {N : ℕ} (i : Fin N) :
    (prodLaw f₀ N).map (fun Z => Z i) = densMeas f₀ := by
  have := isProbabilityMeasure_densMeas' hf
  classical
  have h := Measure.pi_map_eval (μ := fun _ : Fin N => densMeas f₀) i
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  exact h

theorem map_pair_prodLaw {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) :
    (prodLaw f₀ N).map (fun Z => (Z i, Z j)) = (densMeas f₀).prod (densMeas f₀) := by
  have := isProbabilityMeasure_densMeas' hf
  have hind : ProbabilityTheory.IndepFun (fun Z : Config d N => Z i) (fun Z => Z j) (prodLaw f₀ N) :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => densMeas f₀)
      (X := fun _ => (id : Phase d → Phase d)) (fun _ => aemeasurable_id)).indepFun hij
  have : IsProbabilityMeasure (prodLaw f₀ N) := by
    unfold prodLaw
    infer_instance
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp hind,
    map_eval_prodLaw hf, map_eval_prodLaw hf]

theorem quasiMeasurePreserving_evalFst {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) {N : ℕ}
    (i : Fin N) :
    QuasiMeasurePreserving (fun Z : Config d N => (Z i).1) (prodLaw f₀ N) volume := by
  have h1 : QuasiMeasurePreserving (fun Z : Config d N => Z i) (prodLaw f₀ N)
      (densMeas f₀) :=
    ⟨measurable_pi_apply i, by rw [map_eval_prodLaw hf]⟩
  have h2 : QuasiMeasurePreserving (id : Phase d → Phase d) (densMeas f₀)
      ((volume : Measure (Pos d)).prod volume) :=
    ⟨measurable_id, by rw [Measure.map_id]; exact withDensity_absolutelyContinuous _ _⟩
  exact (Measure.quasiMeasurePreserving_fst.comp h2).comp h1

theorem aestronglyMeasurable_potP {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hint : Integrable f₀) :
    AEStronglyMeasurable (potP s f₀) volume := by
  have hρ := aestronglyMeasurable_spatialDensity hint
  have h : AEStronglyMeasurable (fun p : Pos d × Pos d => rieszPotential s (p.1 - p.2) *
      spatialDensity f₀ p.2) ((volume : Measure (Pos d)).prod volume) :=
    ((measurable_rieszPotential hs).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      (hρ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact h.integral_prod_right'

theorem potP_nonneg {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hnn : ∀ z, 0 ≤ f₀ z) (x : Pos d) :
    0 ≤ potP s f₀ x :=
  integral_nonneg fun y => mul_nonneg (rieszPotential_nonneg hs _) (spatialDensity_nonneg hnn y)

/-- `∫ p(x) f₀(x,v) = I` as lower integrals. -/
theorem lintegral_potP_densMeas {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (hW : ModEnergyWellDefined s f₀) :
    ∫⁻ z, ENNReal.ofReal (potP s f₀ z.1) ∂(densMeas f₀) = ENNReal.ofReal (potI s f₀) := by
  rw [lintegral_fst_densMeas (φ := fun x => ENNReal.ofReal (potP s f₀ x)) hf.1 hf.2.1
      (aestronglyMeasurable_potP hs hf.2.1).aemeasurable.ennreal_ofReal,
    potI, ofReal_integral_eq_lintegral_ofReal hW.2 (Filter.Eventually.of_forall fun x =>
      mul_nonneg (potP_nonneg hs hf.1 x) (spatialDensity_nonneg hf.1 x))]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (potP_nonneg hs hf.1 x)]

/-- `∫ V(x - y) f₀(y,w) dy dw = p(x)` as lower integrals. -/
theorem lintegral_V_densMeas {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (hW : ModEnergyWellDefined s f₀) (x : Pos d) :
    ∫⁻ w, ENNReal.ofReal (rieszPotential s (x - w.1)) ∂(densMeas f₀) = ENNReal.ofReal (potP s f₀ x) := by
  rw [lintegral_fst_densMeas (φ := fun y => ENNReal.ofReal (rieszPotential s (x - y))) hf.1 hf.2.1
      (by exact ((measurable_rieszPotential hs).comp
        (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable),
    potP, ofReal_integral_eq_lintegral_ofReal (hW.1 x) (Filter.Eventually.of_forall fun y =>
      mul_nonneg (rieszPotential_nonneg hs _) (spatialDensity_nonneg hf.1 y))]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (rieszPotential_nonneg hs _)]

theorem integrable_and_integral_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → ℝ} (hT : AEStronglyMeasurable T μ) (hnn : ∀ a, 0 ≤ T a) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ a, ENNReal.ofReal (T a) ∂μ = ENNReal.ofReal c) : Integrable T μ ∧ ∫ a, T a ∂μ = c := by
  have hnn' : 0 ≤ᵐ[μ] T := Filter.Eventually.of_forall hnn
  refine ⟨⟨hT, (hasFiniteIntegral_iff_ofReal hnn').mpr (h ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn' hT, h, ENNReal.toReal_ofReal hc]

theorem potI_nonneg {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hnn : ∀ z, 0 ≤ f₀ z) :
    0 ≤ potI s f₀ :=
  integral_nonneg fun x => mul_nonneg (potP_nonneg hs hnn x) (spatialDensity_nonneg hnn x)

/-- `E_{P₀} p(x_i) = I`, with integrability. -/
theorem potP_eval_prodLaw {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (hW : ModEnergyWellDefined s f₀) {N : ℕ} (i : Fin N) :
    Integrable (fun Z : Config d N => potP s f₀ (Z i).1) (prodLaw f₀ N) ∧
      ∫ Z, potP s f₀ (Z i).1 ∂(prodLaw f₀ N) = potI s f₀ := by
  have hP := aestronglyMeasurable_potP hs hf.2.1
  refine integrable_and_integral_of_lintegral (T := fun Z : Config d N => potP s f₀ (Z i).1)
    (hP.comp_quasiMeasurePreserving (quasiMeasurePreserving_evalFst hf i))
    (fun Z => potP_nonneg hs hf.1 _) (potI_nonneg hs hf.1) ?_
  have hg : AEMeasurable (fun z : Phase d => ENNReal.ofReal (potP s f₀ z.1))
      ((prodLaw f₀ N).map fun Z => Z i) := by
    rw [map_eval_prodLaw hf]
    exact (hP.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp
        (⟨measurable_id, by rw [Measure.map_id]; exact withDensity_absolutelyContinuous _ _⟩ :
          QuasiMeasurePreserving (id : Phase d → Phase d) (densMeas f₀)
            ((volume : Measure (Pos d)).prod volume))))
  rw [← lintegral_potP_densMeas hs hf hW, ← map_eval_prodLaw hf i,
    lintegral_map' hg (measurable_pi_apply i).aemeasurable]

/-- `E_{P₀} V(x_i - x_j) = I` for `i ≠ j`, with integrability. -/
theorem V_pair_prodLaw {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (hW : ModEnergyWellDefined s f₀) {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun Z : Config d N => rieszPotential s ((Z i).1 - (Z j).1)) (prodLaw f₀ N) ∧
      ∫ Z, rieszPotential s ((Z i).1 - (Z j).1) ∂(prodLaw f₀ N) = potI s f₀ := by
  have := isProbabilityMeasure_densMeas' hf
  have hVm : Measurable fun p : Phase d × Phase d => ENNReal.ofReal (rieszPotential s (p.1.1 - p.2.1)) :=
    ((measurable_rieszPotential hs).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).ennreal_ofReal
  refine integrable_and_integral_of_lintegral
    (T := fun Z : Config d N => rieszPotential s ((Z i).1 - (Z j).1))
    ((measurable_rieszPotential hs).comp (((measurable_pi_apply i).fst).sub
      ((measurable_pi_apply j).fst))).aestronglyMeasurable
    (fun Z => rieszPotential_nonneg hs _) (potI_nonneg hs hf.1) ?_
  have h1 : ∫⁻ Z, ENNReal.ofReal (rieszPotential s ((Z i).1 - (Z j).1)) ∂(prodLaw f₀ N) =
      ∫⁻ p, ENNReal.ofReal (rieszPotential s (p.1.1 - p.2.1)) ∂((densMeas f₀).prod (densMeas f₀)) := by
    rw [← map_pair_prodLaw hf hij, lintegral_map hVm
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
  rw [h1, lintegral_prod _ hVm.aemeasurable]
  simp_rw [lintegral_V_densMeas hs hf hW]
  exact lintegral_potP_densMeas hs hf hW

/-- Counting the pairs: `2 ∑_i ∑_j [i < j] = N² - N`. -/
theorem two_mul_card_lt (N : ℕ) :
    2 * (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) = (N : ℝ) * N - N := by
  have h3 : ∀ i j : Fin N, ((if i < j then (1 : ℝ) else 0) + (if j < i then 1 else 0)) +
      (if i = j then 1 else 0) = 1 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (((if i < j then (1 : ℝ) else 0) + (if j < i then 1 else 0)) +
      (if i = j then 1 else 0)) = (N : ℝ) * N := by
    simp_rw [h3]
    simp
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => if j < i then (1 : ℝ) else 0)] at hsum
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- PRD-2 Step 1, second half (l.3172 `E_{P₀} 𝒟_N = -I/2`), for `s > 0`, `N ≥ 1`: `𝒟_N` is
`P₀`-integrable and `∫ 𝒟_N dP₀ = -I/2`. -/
theorem integral_modEnergy_prodLaw {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (hW : ModEnergyWellDefined s f₀) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (modEnergy (N := N) s f₀) (prodLaw f₀ N) ∧
      ∫ Z, modEnergy s f₀ Z ∂(prodLaw f₀ N) = -(potI s f₀) / 2 := by
  have := isProbabilityMeasure_densMeas' hf
  have : IsProbabilityMeasure (prodLaw f₀ N) := by
    unfold prodLaw
    infer_instance
  have hT : ∀ i j : Fin N, Integrable (fun Z : Config d N =>
      if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0) (prodLaw f₀ N) ∧
      ∫ Z, (if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0) ∂(prodLaw f₀ N) =
        if i < j then potI s f₀ else 0 := by
    intro i j
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      exact V_pair_prodLaw hs hf hW h.ne
    · simp only [h, ↓reduceIte, integral_zero]
      exact ⟨integrable_zero _ _ _, trivial⟩
  have hA : Integrable (fun Z : Config d N => ∑ i, ∑ j,
      if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0) (prodLaw f₀ N) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hT i j).1
  have hB : Integrable (fun Z : Config d N => ∑ i, potP s f₀ (Z i).1) (prodLaw f₀ N) :=
    integrable_finsetSum _ fun i _ => (potP_eval_prodLaw hs hf hW i).1
  have hint : Integrable (modEnergy (N := N) s f₀) (prodLaw f₀ N) :=
    ((hA.const_mul _).sub hB).add (integrable_const _)
  refine ⟨hint, ?_⟩
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  have hcount := two_mul_card_lt N
  have hA' : Integrable (fun Z : Config d N => 1 / (N : ℝ) * ∑ i, ∑ j,
      if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0) (prodLaw f₀ N) := hA.const_mul _
  have hAB : Integrable (fun Z : Config d N => (1 / (N : ℝ) * ∑ i, ∑ j,
      if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0) - ∑ i, potP s f₀ (Z i).1)
      (prodLaw f₀ N) := hA'.sub hB
  unfold modEnergy
  rw [integral_add hAB (integrable_const _), integral_sub hA' hB,
    integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hT i j).1,
    integral_finsetSum _ fun i _ => (potP_eval_prodLaw hs hf hW i).1, integral_const]
  simp_rw [integral_finsetSum _ fun j _ => (hT _ j).1, (hT _ _).2, (potP_eval_prodLaw hs hf hW _).2]
  have hS : (∑ i : Fin N, ∑ j : Fin N, if i < j then potI s f₀ else 0) =
      potI s f₀ * ∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hS]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, probReal_univ,
    smul_eq_mul, one_mul]
  have hS2 : (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) = ((N : ℝ) * N - N) / 2 := by
    linarith
  rw [hS2]
  field_simp
  ring

end Mean

end KineticRiesz.LaneH

namespace KineticRiesz.LaneH

open MeasureTheory Set Real KineticRiesz
open scoped ENNReal NNReal

/-- `V_R(x) = (s Γ(s/2))⁻¹ ∫_0^{R²} e^{-t|x|²} t^{s/2-1} dt` (l.8330-8333). -/
@[expose] noncomputable def truncKernel {d : ℕ} (s R : ℝ) (x : Pos d) : ℝ :=
  (s * Gamma (s / 2))⁻¹ * ∫ t in Ioc (0 : ℝ) (R ^ 2), t ^ (s / 2 - 1) * exp (-(‖x‖ ^ 2) * t)

/-- Gamma subordination: `∫_0^∞ e^{-t r²} t^{s/2-1} dt = Γ(s/2) r^{-s}` for `s, r > 0`. -/
theorem integral_subordination {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-(r ^ 2) * t) = Gamma (s / 2) * r ^ (-s) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s / 2 - 1) (b := r ^ 2) one_pos
    (by linarith) (by positivity)
  simp only [rpow_one, div_one, sub_add_cancel, mul_one] at h
  rw [h, mul_comm]
  congr 1
  rw [← rpow_natCast, ← rpow_mul hr.le]
  congr 1
  push_cast
  ring

theorem integrableOn_subordination {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * exp (-b * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s / 2 - 1) (b := b)
    (by linarith) one_pos hb
  simpa only [rpow_one] using h

/-- Subordination form of the Riesz potential (`s > 0`, `x ≠ 0`). -/
theorem rieszPotential_eq_subordination {d : ℕ} {s : ℝ} (hs : 0 < s) {x : Pos d} (hx : x ≠ 0) :
    rieszPotential s x =
      (s * Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-(‖x‖ ^ 2) * t) := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  rw [integral_subordination hs (norm_pos_iff.mpr hx)]
  simp only [rieszPotential, hs.ne', ↓reduceIte]
  field_simp

theorem integrableOn_Ioc_rpow {s R : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1)) (Ioc 0 (R ^ 2)) := by
  have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R ^ 2) (r := s / 2 - 1)
    (by linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp this

theorem integrableOn_Ioc_truncIntegrand {d : ℕ} {s R : ℝ} (hs : 0 < s) (x : Pos d) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * exp (-(‖x‖ ^ 2) * t)) (Ioc 0 (R ^ 2)) := by
  refine (integrableOn_Ioc_rpow (R := R) hs).mono' ?_ ?_
  · exact ((continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht.1)).mul
      (by fun_prop : Continuous fun t : ℝ => exp (-(‖x‖ ^ 2) * t)).continuousOn).aestronglyMeasurable
      measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have h0 : 0 ≤ t ^ (s / 2 - 1) := rpow_nonneg ht.1.le _
    have h1 : exp (-(‖x‖ ^ 2) * t) ≤ 1 := by
      rw [exp_le_one_iff]; have := ht.1.le; nlinarith [sq_nonneg ‖x‖]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
    calc t ^ (s / 2 - 1) * exp (-(‖x‖ ^ 2) * t) ≤ t ^ (s / 2 - 1) * 1 :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = t ^ (s / 2 - 1) := mul_one _

/-- `0 ≤ V_R`. -/
theorem truncKernel_nonneg {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) (x : Pos d) :
    0 ≤ truncKernel s R x := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  refine mul_nonneg (inv_nonneg.mpr (mul_pos hs hG).le) ?_
  exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
    mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le

/-- `V_R ≤ V` off the origin ("is bounded by `V`", l.8335). -/
theorem truncKernel_le_rieszPotential {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) {x : Pos d}
    (hx : x ≠ 0) : truncKernel s R x ≤ rieszPotential s x := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  rw [rieszPotential_eq_subordination hs hx, truncKernel]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_pos hs hG).le)
  refine setIntegral_mono_set (integrableOn_subordination hs (by positivity)) ?_ ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
      mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
  · exact Filter.Eventually.of_forall fun t ht => (Ioc_subset_Ioi_self ht : t ∈ Ioi 0)

/-- `V_R(0) = C_s R^s` with `C_s = 2/(s² Γ(s/2))` (l.8336). -/
theorem truncKernel_zero {d : ℕ} {s : ℝ} (hs : 0 < s) {R : ℝ} (hR : 0 ≤ R) :
    truncKernel s R (0 : Pos d) = 2 / (s ^ 2 * Gamma (s / 2)) * R ^ s := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  have hint : ∫ t in Ioc (0 : ℝ) (R ^ 2), t ^ (s / 2 - 1) * exp (-(‖(0 : Pos d)‖ ^ 2) * t) =
      2 / s * R ^ s := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_mul, exp_zero, mul_one]
    rw [← intervalIntegral.integral_of_le (by positivity), integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, zero_rpow (by positivity), sub_zero, ← rpow_natCast, ← rpow_mul hR]
    push_cast
    rw [show (2 : ℝ) * (s / 2) = s by ring]
    field_simp
  rw [truncKernel, hint]
  field_simp

/-- `V_R ≤ V_R(0)`. -/
theorem truncKernel_le_zero {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) (x : Pos d) :
    truncKernel s R x ≤ truncKernel s R (0 : Pos d) := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_pos hs hG).le)
  refine setIntegral_mono_on (integrableOn_Ioc_truncIntegrand hs x)
    (integrableOn_Ioc_truncIntegrand hs 0) measurableSet_Ioc fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg ht.1.le _)
  rw [exp_le_exp, norm_zero]
  have := ht.1.le
  nlinarith [sq_nonneg ‖x‖]

/-! ## The tail `V - V_R` and its convolution bound (l.8337-8342) -/

/-- `(s Γ(s/2))⁻¹ ∫_{R²}^∞ e^{-t r²} t^{s/2-1} dt`, the tail kernel as a function of `r = |x|`. -/
@[expose] noncomputable def tailKernel (s R r : ℝ) : ℝ :=
  (s * Gamma (s / 2))⁻¹ * ∫ t in Ioi (R ^ 2), t ^ (s / 2 - 1) * exp (-(r ^ 2) * t)

theorem tailKernel_nonneg {s : ℝ} (hs : 0 < s) (R r : ℝ) : 0 ≤ tailKernel s R r := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  refine mul_nonneg (inv_nonneg.mpr (mul_pos hs hG).le) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (rpow_nonneg ((sq_nonneg R).trans ht.le) _) (exp_pos _).le

/-- `V - V_R` is the tail kernel off the origin. -/
theorem rieszPotential_sub_truncKernel {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) {x : Pos d}
    (hx : x ≠ 0) : rieszPotential s x - truncKernel s R x = tailKernel s R ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [rieszPotential_eq_subordination hs hx, truncKernel, tailKernel, ← mul_sub]
  congr 1
  rw [← Ioc_union_Ioi_eq_Ioi (sq_nonneg R), setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (integrableOn_Ioc_truncIntegrand hs x)
    ((integrableOn_subordination hs (by positivity)).mono_set
      (Ioi_subset_Ioi (sq_nonneg R)))]
  ring

theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

theorem integrable_gaussian_norm {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable fun y : Pos d => exp (-b * ‖y‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (rpow_pos_of_pos (div_pos pi_pos hb) _).ne'

/-- The space integral of the Gaussian slice: `∫ e^{-t|y|²} dy = (π/t)^{d/2}`. -/
theorem lintegral_gaussian_slice {d : ℕ} {s t : ℝ} (ht : 0 < t) :
    ∫⁻ y : Pos d, ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-(‖y‖ ^ 2) * t)) =
      ENNReal.ofReal (t ^ (s / 2 - 1) * (π / t) ^ ((d : ℝ) / 2)) := by
  have h1 : ∀ y : Pos d, ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-(‖y‖ ^ 2) * t)) =
      ENNReal.ofReal (t ^ (s / 2 - 1)) * ENNReal.ofReal (exp (-t * ‖y‖ ^ 2)) := by
    intro y
    rw [← ENNReal.ofReal_mul (rpow_nonneg ht.le _)]
    congr 2
    ring_nf
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian_norm ht)
      (Filter.Eventually.of_forall fun y => (exp_pos _).le),
    GaussianFourier.integral_rexp_neg_mul_sq_norm ht, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_mul (rpow_nonneg ht.le _)]

/-- The time integral of the tail: `∫_{R²}^∞ t^{s/2-1} (π/t)^{d/2} dt = π^{d/2} 2 R^{s-d}/(d-s)`. -/
theorem integral_tail_time {d : ℕ} {s R : ℝ} (hsd : s < d) (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (π / t) ^ ((d : ℝ) / 2)) (Ioi (R ^ 2)) ∧
    ∫ t in Ioi (R ^ 2), t ^ (s / 2 - 1) * (π / t) ^ ((d : ℝ) / 2) =
      π ^ ((d : ℝ) / 2) * (2 / ((d : ℝ) - s) * R ^ (s - d)) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have heq : EqOn (fun t : ℝ => t ^ (s / 2 - 1) * (π / t) ^ ((d : ℝ) / 2))
      (fun t : ℝ => π ^ ((d : ℝ) / 2) * t ^ ((s - d) / 2 - 1)) (Ioi (R ^ 2)) := by
    intro t ht
    have htp : 0 < t := hR2.trans ht
    simp only
    rw [div_rpow pi_pos.le htp.le, show (s - d) / 2 - 1 = (s / 2 - 1) - (d : ℝ) / 2 by ring,
      rpow_sub htp (s / 2 - 1) ((d : ℝ) / 2)]
    ring
  have hlt : (s - d) / 2 - 1 < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => π ^ ((d : ℝ) / 2) * t ^ ((s - d) / 2 - 1)) (Ioi (R ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt hlt hR2).const_mul _
  refine ⟨hint.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_rpow_of_lt hlt hR2, sub_add_cancel, ← rpow_natCast, ← rpow_mul hR.le]
  have hds : (d : ℝ) - s ≠ 0 := by linarith
  have hsd' : s - (d : ℝ) ≠ 0 := by linarith
  rw [show ((2 : ℕ) : ℝ) * ((s - d) / 2) = s - d by push_cast; ring]
  congr 1
  have h2 : -R ^ (s - d) / ((s - d) / 2) = 2 / ((d : ℝ) - s) * R ^ (s - d) := by
    field_simp
    ring
  exact h2

theorem measurable_tailIntegrand {d : ℕ} (s : ℝ) :
    Measurable fun p : Pos d × ℝ => ENNReal.ofReal (p.2 ^ (s / 2 - 1) * exp (-(‖p.1‖ ^ 2) * p.2)) := by
  fun_prop

/-- Tonelli bound: `∫ (V - V_R) ≤ π^{d/2} 2 R^{s-d} / ((d-s) s Γ(s/2))`, as a lower integral. -/
theorem lintegral_tailKernel_le {d : ℕ} {s R : ℝ} (hs : 0 < s) (hsd : s < d) (hR : 0 < R) :
    ∫⁻ y : Pos d, ENNReal.ofReal (tailKernel s R ‖y‖) ≤
      ENNReal.ofReal (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) * R ^ (s - d)) := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  have hc : 0 ≤ (s * Gamma (s / 2))⁻¹ := inv_nonneg.mpr (mul_pos hs hG).le
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨hTint, hTval⟩ := integral_tail_time (d := d) hsd hR
  calc ∫⁻ y : Pos d, ENNReal.ofReal (tailKernel s R ‖y‖)
      ≤ ∫⁻ y : Pos d, ENNReal.ofReal (s * Gamma (s / 2))⁻¹ *
          ∫⁻ t in Ioi (R ^ 2), ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-(‖y‖ ^ 2) * t)) := by
        refine lintegral_mono fun y => ?_
        rw [tailKernel, ENNReal.ofReal_mul hc]
        refine mul_le_mul_right ?_ _
        refine ofReal_integral_le_lintegral _ _ ?_
        exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
          mul_nonneg (rpow_nonneg (hR2.le.trans ht.le) _) (exp_pos _).le)
    _ = ENNReal.ofReal (s * Gamma (s / 2))⁻¹ *
          ∫⁻ t in Ioi (R ^ 2), ∫⁻ y : Pos d,
            ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-(‖y‖ ^ 2) * t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap (measurable_tailIntegrand (d := d) s).aemeasurable
    _ = ENNReal.ofReal (s * Gamma (s / 2))⁻¹ *
          ∫⁻ t in Ioi (R ^ 2), ENNReal.ofReal (t ^ (s / 2 - 1) * (π / t) ^ ((d : ℝ) / 2)) := by
        congr 1
        exact setLIntegral_congr_fun measurableSet_Ioi fun t ht =>
          lintegral_gaussian_slice (hR2.trans ht)
    _ = ENNReal.ofReal (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) *
          R ^ (s - d)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hTint
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
            mul_nonneg (rpow_nonneg (hR2.le.trans ht.le) _)
              (rpow_nonneg (div_nonneg pi_pos.le (hR2.le.trans ht.le)) _))),
          hTval, ← ENNReal.ofReal_mul hc]
        congr 1
        field_simp

theorem integrable_tailKernel {d : ℕ} {s R : ℝ} (hs : 0 < s) (hsd : s < d) (hR : 0 < R) :
    Integrable (fun y : Pos d => tailKernel s R ‖y‖) ∧
    ∫ y : Pos d, tailKernel s R ‖y‖ ≤
      π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) * R ^ (s - d) := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  have hK : 0 ≤ π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) * R ^ (s - d) := by
    have : 0 < (d : ℝ) - s := by linarith
    have := rpow_pos_of_pos pi_pos ((d : ℝ) / 2)
    have := rpow_pos_of_pos hR (s - d)
    positivity
  have hnn : 0 ≤ᵐ[volume] fun y : Pos d => tailKernel s R ‖y‖ :=
    Filter.Eventually.of_forall fun y => tailKernel_nonneg hs R ‖y‖
  have hmeas : AEStronglyMeasurable (fun y : Pos d => tailKernel s R ‖y‖) volume := by
    have hF : StronglyMeasurable fun p : ℝ × ℝ => p.2 ^ (s / 2 - 1) * exp (-(p.1 ^ 2) * p.2) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 ^ (s / 2 - 1) * exp (-(p.1 ^ 2) * p.2)).stronglyMeasurable
    have h1 : StronglyMeasurable fun r : ℝ => tailKernel s R r :=
      (hF.integral_prod_right' (ν := volume.restrict (Ioi (R ^ 2)))).const_mul _
    exact (h1.comp_measurable continuous_norm.measurable).aestronglyMeasurable
  have hlt := lintegral_tailKernel_le (d := d) hs hsd hR
  have hint : Integrable (fun y : Pos d => tailKernel s R ‖y‖) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr (hlt.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  exact ENNReal.toReal_le_of_le_ofReal hK hlt

/-- Tail bound (l.8337-8342): `‖(V - V_R) * ρ‖_∞ ≤ ‖ρ‖_∞ π^{d/2} 2 R^{s-d}/((d-s) s Γ(s/2))`, pointwise in
`x`, for `0 < s < d`, `R > 0` and any `ρ` with `|ρ| ≤ M`. -/
theorem truncKernel_tail_bound {d : ℕ} {s R M : ℝ} (hs : 0 < s) (hsd : s < d) (hR : 0 < R)
    (ρ : Pos d → ℝ) (hρ : ∀ y, |ρ y| ≤ M) (x : Pos d) :
    |∫ y, (rieszPotential s (x - y) - truncKernel s R (x - y)) * ρ y| ≤
      M * (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) * R ^ (s - d)) := by
  have hd : 0 < d := by
    have : (0 : ℝ) < d := hs.trans hsd
    exact_mod_cast this
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hρ x)
  obtain ⟨hint, hval⟩ := integrable_tailKernel (d := d) hs hsd hR
  have hint' : Integrable fun y : Pos d => M * tailKernel s R ‖y - x‖ :=
    (hint.comp_sub_right x).const_mul M
  have hae : ∀ᵐ y : Pos d, y ≠ x := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint' ?_).trans ?_
  · filter_upwards [hae] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    rw [rieszPotential_sub_truncKernel hs R hxy, norm_sub_rev, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (tailKernel_nonneg hs R _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hρ y) (tailKernel_nonneg hs R _)
  · rw [integral_const_mul, integral_sub_right_eq_self (fun y : Pos d => tailKernel s R ‖y‖) x]
    exact mul_le_mul_of_nonneg_left hval hM

/-! ## Positive definiteness of the Gaussian and of `V_R` ("positive definite by the Gaussian Fourier
transform", l.8334). Route: the Gaussian semigroup identity
`∫ e^{-2t|x-z|²} e^{-2t|y-z|²} dz = (π/4t)^{d/2} e^{-t|x-y|²}` (completing the square), which gives
`∬ e^{-t|x-y|²} dμ dν = (π/4t)^{-d/2} ∫ Ψ_μ Ψ_ν` and hence `2Q(μ,ν) ≤ Q(μ,μ) + Q(ν,ν)`; this is the
real-variable form of the Fourier argument. Signed measures enter as differences `μ - ν` of finite
measures (Jordan decomposition), so the inequality is positive definiteness against `μ - ν`. -/

theorem norm_sq_parallelogram {d : ℕ} (x y z : Pos d) :
    2 * ‖x - z‖ ^ 2 + 2 * ‖y - z‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ (x - z) (y - z)
  have h1 : (x - z) + (y - z) = (-2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by module
  have h2 : (x - z) - (y - z) = x - y := by abel
  rw [h1, h2, norm_smul, mul_pow, Real.norm_eq_abs, abs_neg, abs_two,
    show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  linarith

theorem integral_gaussian_product {d : ℕ} {t : ℝ} (ht : 0 < t) (x y : Pos d) :
    ∫ z : Pos d, exp (-(‖x - z‖ ^ 2) * (2 * t)) * exp (-(‖y - z‖ ^ 2) * (2 * t)) =
      (π / (4 * t)) ^ ((d : ℝ) / 2) * exp (-(‖x - y‖ ^ 2) * t) := by
  have hpt : ∀ z : Pos d, exp (-(‖x - z‖ ^ 2) * (2 * t)) * exp (-(‖y - z‖ ^ 2) * (2 * t)) =
      exp (-(‖x - y‖ ^ 2) * t) * exp (-(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
    intro z
    rw [← exp_add, ← exp_add]
    congr 1
    linear_combination (-t) * norm_sq_parallelogram x y z
  simp_rw [hpt]
  rw [integral_const_mul]
  have htr := integral_sub_right_eq_self (μ := (volume : Measure (Pos d)))
    (fun z : Pos d => exp (-(4 * t) * ‖z‖ ^ 2)) ((1 / 2 : ℝ) • (x + y))
  rw [htr, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin,
    mul_comm]

theorem lintegral_gaussian_product {d : ℕ} {t : ℝ} (ht : 0 < t) (x y : Pos d) :
    ∫⁻ z : Pos d, ENNReal.ofReal (exp (-(‖x - z‖ ^ 2) * (2 * t))) *
        ENNReal.ofReal (exp (-(‖y - z‖ ^ 2) * (2 * t))) =
      ENNReal.ofReal ((π / (4 * t)) ^ ((d : ℝ) / 2)) * ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) := by
  have h1 : ∀ z : Pos d, ENNReal.ofReal (exp (-(‖x - z‖ ^ 2) * (2 * t))) *
      ENNReal.ofReal (exp (-(‖y - z‖ ^ 2) * (2 * t))) =
      ENNReal.ofReal (exp (-(‖x - z‖ ^ 2) * (2 * t)) * exp (-(‖y - z‖ ^ 2) * (2 * t))) :=
    fun z => (ENNReal.ofReal_mul (exp_pos _).le).symm
  have hc : 0 < (π / (4 * t)) ^ ((d : ℝ) / 2) := rpow_pos_of_pos (by positivity) _
  have hint : Integrable fun z : Pos d =>
      exp (-(‖x - z‖ ^ 2) * (2 * t)) * exp (-(‖y - z‖ ^ 2) * (2 * t)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_gaussian_product ht]
    exact (mul_pos hc (exp_pos _)).ne'
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (mul_pos (exp_pos _) (exp_pos _)).le),
    integral_gaussian_product ht, ENNReal.ofReal_mul hc.le]

theorem ennreal_two_mul_le_add_sq (a b : ℝ≥0∞) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have : 2 * (a * b) ≤ a * a + b * b := by
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast this

/-- The Gaussian kernel is positive definite, as lower integrals against s-finite measures:
`2 ∬ e^{-t|x-y|²} dν dμ ≤ ∬ e^{-t|x-y|²} dμ dμ + ∬ e^{-t|x-y|²} dν dν`. -/
theorem gaussian_lintegral_posDef {d : ℕ} {t : ℝ} (ht : 0 < t) (μ ν : Measure (Pos d))
    [SFinite μ] [SFinite ν] :
    2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂ν ∂μ ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂μ ∂μ) +
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂ν ∂ν := by
  set c : ℝ≥0∞ := ENNReal.ofReal ((π / (4 * t)) ^ ((d : ℝ) / 2)) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact rpow_pos_of_pos (by positivity) _
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set g : Pos d → Pos d → ℝ≥0∞ := fun x z => ENNReal.ofReal (exp (-(‖x - z‖ ^ 2) * (2 * t)))
    with hgdef
  have hg : Measurable (Function.uncurry g) := by
    simp only [hgdef]
    fun_prop
  set Ψ : Measure (Pos d) → Pos d → ℝ≥0∞ := fun l z => ∫⁻ x, g x z ∂l with hΨdef
  have hΨ : ∀ (l : Measure (Pos d)) [SFinite l], Measurable (Ψ l) := by
    intro l _
    exact hg.lintegral_prod_left'
  have hgz : ∀ z : Pos d, Measurable fun x => g x z := fun z => by
    simp only [hgdef]
    fun_prop
  have hgx : ∀ x : Pos d, Measurable (g x) := fun x => by
    simp only [hgdef]
    fun_prop
  clear_value Ψ g
  have key : ∀ (l₁ l₂ : Measure (Pos d)) [SFinite l₁] [SFinite l₂],
      c * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂l₂ ∂l₁ =
        ∫⁻ z, Ψ l₁ z * Ψ l₂ z := by
    intro l₁ l₂ _ _
    calc c * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂l₂ ∂l₁
        = ∫⁻ x, ∫⁻ y, (∫⁻ z, g x z * g y z) ∂l₂ ∂l₁ := by
          rw [← lintegral_const_mul' _ _ hctop]
          apply lintegral_congr
          intro x
          rw [← lintegral_const_mul' _ _ hctop]
          apply lintegral_congr
          intro y
          rw [hgdef, lintegral_gaussian_product ht]
      _ = ∫⁻ x, (∫⁻ z, g x z * Ψ l₂ z) ∂l₁ := by
          apply lintegral_congr
          intro x
          have hm : AEMeasurable (Function.uncurry fun (y : Pos d) (z : Pos d) => g x z * g y z)
              (l₂.prod volume) := by
            apply Measurable.aemeasurable
            change Measurable fun p : Pos d × Pos d => g x p.2 * g p.1 p.2
            exact ((hgx x).comp measurable_snd).mul hg
          rw [lintegral_lintegral_swap hm]
          apply lintegral_congr
          intro z
          rw [lintegral_const_mul _ (hgz z), hΨdef]
      _ = ∫⁻ z, ∫⁻ x, g x z * Ψ l₂ z ∂l₁ := by
          have hm : AEMeasurable (Function.uncurry fun (x : Pos d) (z : Pos d) => g x z * Ψ l₂ z)
              (l₁.prod volume) := by
            apply Measurable.aemeasurable
            change Measurable fun p : Pos d × Pos d => g p.1 p.2 * Ψ l₂ p.2
            exact hg.mul ((hΨ l₂).comp measurable_snd)
          rw [lintegral_lintegral_swap hm]
      _ = ∫⁻ z, Ψ l₁ z * Ψ l₂ z := by
          apply lintegral_congr
          intro z
          rw [lintegral_mul_const _ (hgz z), hΨdef]
  rw [← ENNReal.mul_le_mul_iff_right hc0 hctop, mul_add, mul_left_comm, key μ ν, key μ μ, key ν ν,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine (lintegral_mono fun z => ennreal_two_mul_le_add_sq (Ψ μ z) (Ψ ν z)).trans (le_of_eq ?_)
  exact lintegral_add_left ((hΨ μ).mul (hΨ μ)) (fun z => Ψ ν z * Ψ ν z)

/-- `V_R(z) = (sΓ(s/2))⁻¹ ∫_0^{R²} t^{s/2-1} e^{-|z|²t} dt` as a lower integral. -/
theorem ofReal_truncKernel_eq {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) (z : Pos d) :
    ENNReal.ofReal (truncKernel s R z) = ENNReal.ofReal (s * Gamma (s / 2))⁻¹ *
      ∫⁻ t in Ioc (0 : ℝ) (R ^ 2),
        ENNReal.ofReal (t ^ (s / 2 - 1)) * ENNReal.ofReal (exp (-(‖z‖ ^ 2) * t)) := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  rw [truncKernel, ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hs hG).le),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioc_truncIntegrand hs z)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht =>
        mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le))]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht =>
    ENNReal.ofReal_mul (rpow_nonneg ht.1.le _)

theorem measurable_gaussianForm {d : ℕ} (l₁ l₂ : Measure (Pos d)) [SFinite l₁] [SFinite l₂] :
    Measurable fun t : ℝ =>
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂l₂ ∂l₁ := by
  have h1 : Measurable fun q : (ℝ × Pos d) × Pos d =>
      ENNReal.ofReal (exp (-(‖q.1.2 - q.2‖ ^ 2) * q.1.1)) := by fun_prop
  have h2 := h1.lintegral_prod_right' (ν := l₂)
  exact h2.lintegral_prod_right' (ν := l₁)

/-- Positive definiteness of `V_R` (l.8334), as lower integrals against s-finite measures:
`2 ∬ V_R(x-y) dν dμ ≤ ∬ V_R(x-y) dμ dμ + ∬ V_R(x-y) dν dν`. -/
theorem truncKernel_lintegral_posDef {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) (μ ν : Measure (Pos d))
    [SFinite μ] [SFinite ν] :
    2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncKernel s R (x - y)) ∂ν ∂μ ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncKernel s R (x - y)) ∂μ ∂μ) +
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncKernel s R (x - y)) ∂ν ∂ν := by
  have hctop : ENNReal.ofReal (s * Gamma (s / 2))⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ (l₁ l₂ : Measure (Pos d)) [SFinite l₁] [SFinite l₂],
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncKernel s R (x - y)) ∂l₂ ∂l₁ =
        ENNReal.ofReal (s * Gamma (s / 2))⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (R ^ 2),
          ENNReal.ofReal (t ^ (s / 2 - 1)) *
            ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂l₂ ∂l₁ := by
    intro l₁ l₂ _ _
    have hM1 : ∀ x : Pos d, Measurable fun p : Pos d × ℝ =>
        ENNReal.ofReal (p.2 ^ (s / 2 - 1)) * ENNReal.ofReal (exp (-(‖x - p.1‖ ^ 2) * p.2)) :=
      fun x => by fun_prop
    have hM2 : Measurable fun q : (Pos d × ℝ) × Pos d =>
        ENNReal.ofReal (q.1.2 ^ (s / 2 - 1)) * ENNReal.ofReal (exp (-(‖q.1.1 - q.2‖ ^ 2) * q.1.2)) := by
      fun_prop
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncKernel s R (x - y)) ∂l₂ ∂l₁
        = ENNReal.ofReal (s * Gamma (s / 2))⁻¹ * ∫⁻ x, ∫⁻ y, (∫⁻ t in Ioc (0 : ℝ) (R ^ 2),
            ENNReal.ofReal (t ^ (s / 2 - 1)) * ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t))) ∂l₂ ∂l₁ := by
          simp_rw [ofReal_truncKernel_eq hs R]
          rw [← lintegral_const_mul' _ _ hctop]
          apply lintegral_congr
          intro x
          rw [← lintegral_const_mul' _ _ hctop]
      _ = ENNReal.ofReal (s * Gamma (s / 2))⁻¹ * ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) (R ^ 2), ∫⁻ y,
            ENNReal.ofReal (t ^ (s / 2 - 1)) * ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂l₂) ∂l₁ := by
          congr 1
          apply lintegral_congr
          intro x
          exact lintegral_lintegral_swap (hM1 x).aemeasurable
      _ = ENNReal.ofReal (s * Gamma (s / 2))⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (R ^ 2), ∫⁻ x, ∫⁻ y,
            ENNReal.ofReal (t ^ (s / 2 - 1)) * ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂l₂ ∂l₁ := by
          congr 1
          exact lintegral_lintegral_swap (hM2.lintegral_prod_right' (ν := l₂)).aemeasurable
      _ = ENNReal.ofReal (s * Gamma (s / 2))⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (R ^ 2),
            ENNReal.ofReal (t ^ (s / 2 - 1)) *
              ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂l₂ ∂l₁ := by
          congr 1
          apply lintegral_congr
          intro t
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          apply lintegral_congr
          intro x
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hW : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (s / 2 - 1)) := by fun_prop
  rw [key μ ν, key μ μ, key ν ν, ← mul_add, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine le_trans ?_ (le_of_eq (lintegral_add_left (hW.mul (measurable_gaussianForm μ μ))
    (fun t => ENNReal.ofReal (t ^ (s / 2 - 1)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (-(‖x - y‖ ^ 2) * t)) ∂ν ∂ν)))
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun t ht => ?_))
  simp only [Pi.mul_apply]
  rw [mul_left_comm, ← mul_add]
  exact mul_le_mul_right (gaussian_lintegral_posDef ht.1 μ ν) _

theorem stronglyMeasurable_truncKernel {d : ℕ} (s R : ℝ) :
    StronglyMeasurable fun z : Pos d => truncKernel s R z := by
  have hF : StronglyMeasurable fun p : Pos d × ℝ => p.2 ^ (s / 2 - 1) * exp (-(‖p.1‖ ^ 2) * p.2) :=
    (by fun_prop : Measurable fun p : Pos d × ℝ =>
      p.2 ^ (s / 2 - 1) * exp (-(‖p.1‖ ^ 2) * p.2)).stronglyMeasurable
  exact (hF.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (R ^ 2)))).const_mul _

/-- For finite measures the double Bochner integral of `V_R(x-y)` is genuine, nonnegative, and equals
the lower integral. -/
theorem truncKernel_double_integral {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) (l₁ l₂ : Measure (Pos d))
    [IsFiniteMeasure l₁] [IsFiniteMeasure l₂] :
    0 ≤ ∫ x, ∫ y, truncKernel s R (x - y) ∂l₂ ∂l₁ ∧
    ENNReal.ofReal (∫ x, ∫ y, truncKernel s R (x - y) ∂l₂ ∂l₁) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncKernel s R (x - y)) ∂l₂ ∂l₁ := by
  have hK := stronglyMeasurable_truncKernel (d := d) s R
  have hK2 : StronglyMeasurable fun p : Pos d × Pos d => truncKernel s R (p.1 - p.2) :=
    hK.comp_measurable (measurable_fst.sub measurable_snd)
  set K0 := truncKernel s R (0 : Pos d)
  have hb : ∀ z : Pos d, ‖truncKernel s R z‖ ≤ K0 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (truncKernel_nonneg hs R z)]
    exact truncKernel_le_zero hs R z
  have hin : ∀ x : Pos d, Integrable (fun y => truncKernel s R (x - y)) l₂ := fun x =>
    Integrable.of_bound (hK.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable
      K0 (Filter.Eventually.of_forall fun y => hb _)
  have hinn : ∀ x : Pos d, 0 ≤ ∫ y, truncKernel s R (x - y) ∂l₂ := fun x =>
    integral_nonneg fun y => truncKernel_nonneg hs R _
  have hout : Integrable (fun x => ∫ y, truncKernel s R (x - y) ∂l₂) l₁ :=
    Integrable.of_bound (hK2.integral_prod_right' (ν := l₂)).aestronglyMeasurable (K0 * l₂.real univ)
      (Filter.Eventually.of_forall fun x => norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun y => hb _))
  refine ⟨integral_nonneg hinn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hout (Filter.Eventually.of_forall hinn)]
  refine lintegral_congr fun x => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hin x)
    (Filter.Eventually.of_forall fun y => truncKernel_nonneg hs R _)

/-- Positive definiteness of `V_R` (l.8334) against the finite signed measure `μ - ν`:
`∬ V_R(x-y) d(μ-ν)(x) d(μ-ν)(y) ≥ 0`, written without signed measures as
`2 ∬ V_R(x-y) dν dμ ≤ ∬ V_R(x-y) dμ dμ + ∬ V_R(x-y) dν dν` (Bochner integrals; finite `μ, ν`). -/
theorem truncKernel_posDef {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) (μ ν : Measure (Pos d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    2 * ∫ x, ∫ y, truncKernel s R (x - y) ∂ν ∂μ ≤
      (∫ x, ∫ y, truncKernel s R (x - y) ∂μ ∂μ) + ∫ x, ∫ y, truncKernel s R (x - y) ∂ν ∂ν := by
  obtain ⟨h1, e1⟩ := truncKernel_double_integral hs R μ ν
  obtain ⟨h2, e2⟩ := truncKernel_double_integral hs R μ μ
  obtain ⟨h3, e3⟩ := truncKernel_double_integral hs R ν ν
  have h := truncKernel_lintegral_posDef hs R μ ν
  have htwo : ∀ a : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := fun a => by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [← e1, ← e2, ← e3, ← ENNReal.ofReal_add h2 h3, htwo] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h2 h3)).mp h

/-! ## PRD-2 Step 3: pointwise lower bound for the modulated energy (l.8343-8350), by completing the square
with `μ_N - ρ₀`. Stated for a measurable bounded density `ρ` on positions; `potP s f₀ = rhoPot s (spatialDensity f₀)`
and `modEnergy s f₀ Z = posModEnergy s (spatialDensity f₀) (fun i => (Z i).1)` hold by definition (v4.2), and
`rhoPot` only depends on the a.e. class of `ρ`. -/

/-- `p_ρ = V * ρ`. -/
@[expose] noncomputable def rhoPot {d : ℕ} (s : ℝ) (ρ : Pos d → ℝ) (x : Pos d) : ℝ :=
  ∫ y, rieszPotential s (x - y) * ρ y

/-- `I_ρ = ∫ p_ρ ρ`. -/
@[expose] noncomputable def rhoEnergy {d : ℕ} (s : ℝ) (ρ : Pos d → ℝ) : ℝ :=
  ∫ x, rhoPot s ρ x * ρ x

/-- The modulated energy at positions `X` (the body of v4.2's `modEnergy`, read on positions). -/
@[expose] noncomputable def posModEnergy {d N : ℕ} (s : ℝ) (ρ : Pos d → ℝ) (X : Fin N → Pos d) : ℝ :=
  (1 / (N : ℝ)) * (∑ i, ∑ j, if i < j then rieszPotential s (X i - X j) else 0)
    - ∑ i, rhoPot s ρ (X i) + (N : ℝ) * rhoEnergy s ρ / 2

theorem truncKernel_neg {d : ℕ} (s R : ℝ) (z : Pos d) : truncKernel s R (-z) = truncKernel s R z := by
  simp only [truncKernel, norm_neg]

/-- `∫ g d(N⁻¹ ∑ δ_{X i}) = N⁻¹ ∑ g(X i)`. -/
theorem integral_empirical {d N : ℕ} (X : Fin N → Pos d) (g : Pos d → ℝ) :
    ∫ x, g x ∂(((N : ℝ≥0∞)⁻¹) • ∑ i, Measure.dirac (X i)) = (N : ℝ)⁻¹ * ∑ i, g (X i) := by
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => integrable_dirac enorm_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp only [integral_dirac]

/-- The pair-sum symmetrization: `2 ∑_{i<j} K(X_i - X_j) + N K(0) = ∑_{i,j} K(X_i - X_j)`. -/
theorem sum_lt_truncKernel {d N : ℕ} (s R : ℝ) (X : Fin N → Pos d) :
    2 * (∑ i, ∑ j, if i < j then truncKernel s R (X i - X j) else 0) + N * truncKernel s R (0 : Pos d) =
      ∑ i, ∑ j, truncKernel s R (X i - X j) := by
  have h3 : ∀ i j : Fin N, ((if i < j then truncKernel s R (X i - X j) else 0) +
      (if j < i then truncKernel s R (X j - X i) else 0)) +
      (if i = j then truncKernel s R (X i - X j) else 0) = truncKernel s R (X i - X j) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h
      simp
    · simp only [h, h.ne', not_lt.mpr h.le, ↓reduceIte, zero_add, add_zero]
      rw [← neg_sub, truncKernel_neg]
  have hsum := congrArg (fun F => F) (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h3 i j)
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => if j < i then truncKernel s R (X j - X i) else 0)] at hsum
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- PRD-2 Step 3 (l.8343-8350): for pairwise distinct positions,
`𝒟_N ≥ -V_R(0)/2 - N ‖ρ‖_∞ π^{d/2} 2 R^{s-d}/((d-s) s Γ(s/2))`, for `0 < s < d`, `R > 0`, `N ≥ 1`. -/
theorem posModEnergy_lower_bound {d N : ℕ} {s R M : ℝ} (hs : 0 < s) (hsd : s < d) (hR : 0 < R)
    {ρ : Pos d → ℝ} (hρm : Measurable ρ) (hρnn : ∀ y, 0 ≤ ρ y) (hρM : ∀ y, ρ y ≤ M)
    (hρi : Integrable ρ) (hW1 : ∀ x, Integrable fun y => rieszPotential s (x - y) * ρ y)
    (hW2 : Integrable fun x => rhoPot s ρ x * ρ x) (hN : 1 ≤ N) (X : Fin N → Pos d)
    (hX : Pairwise fun i j => X i ≠ X j) :
    -(truncKernel s R (0 : Pos d)) / 2 -
        N * (M * (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) * R ^ (s - d))) ≤
      posModEnergy s ρ X := by
  have hd : 0 < d := by
    have : (0 : ℝ) < d := hs.trans hsd
    exact_mod_cast this
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  set c := M * (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) * R ^ (s - d)) with hcdef
  set K0 := truncKernel s R (0 : Pos d) with hK0
  have hKb : ∀ z : Pos d, ‖truncKernel s R z‖ ≤ K0 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (truncKernel_nonneg hs R z)]
    exact truncKernel_le_zero hs R z
  have hK := stronglyMeasurable_truncKernel (d := d) s R
  -- q x = ∫ K(x - y) ρ(y) dy
  set q : Pos d → ℝ := fun x => ∫ y, truncKernel s R (x - y) * ρ y with hqdef
  have hKρ : ∀ x, Integrable fun y => truncKernel s R (x - y) * ρ y := fun x =>
    (hρi.const_mul K0).mono'
      ((hK.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hρm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs (ρ y), abs_of_nonneg (hρnn y)]
        exact mul_le_mul_of_nonneg_right (hKb _) (hρnn y))
  have hqm : StronglyMeasurable q := by
    have h2 : StronglyMeasurable fun p : Pos d × Pos d => truncKernel s R (p.1 - p.2) * ρ p.2 :=
      (hK.comp_measurable (measurable_fst.sub measurable_snd)).mul
        (hρm.comp measurable_snd).stronglyMeasurable
    exact h2.integral_prod_right'
  have hqb : ∀ x, ‖q x‖ ≤ K0 * ∫ y, ρ y := fun x => by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hρi.const_mul K0) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs (ρ y), abs_of_nonneg (hρnn y)]
    exact mul_le_mul_of_nonneg_right (hKb _) (hρnn y)
  have hρq : Integrable fun x => ρ x * q x :=
    (hρi.mul_const (K0 * ∫ y, ρ y)).mono' (hρm.aestronglyMeasurable.mul hqm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs (ρ x), abs_of_nonneg (hρnn x)]
        exact mul_le_mul_of_nonneg_left (hqb x) (hρnn x))
  -- (C) tail: p ≤ q + c
  have hC : ∀ x, rhoPot s ρ x ≤ q x + c := fun x => by
    have ht := truncKernel_tail_bound hs hsd hR ρ (fun y => by
      rw [abs_of_nonneg (hρnn y)]; exact hρM y) x
    have he : ∫ y, (rieszPotential s (x - y) - truncKernel s R (x - y)) * ρ y = rhoPot s ρ x - q x := by
      simp_rw [sub_mul]
      rw [integral_sub (hW1 x) (hKρ x)]
      rfl
    rw [he] at ht
    have := le_abs_self (rhoPot s ρ x - q x)
    linarith
  -- (D) q ≤ p, hence ∫ ρ q ≤ I
  have hqp : ∀ x, q x ≤ rhoPot s ρ x := fun x => by
    refine integral_mono_ae (hKρ x) (hW1 x) ?_
    have hae : ∀ᵐ y : Pos d, y ≠ x := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [hae] with y hy
    exact mul_le_mul_of_nonneg_right
      (truncKernel_le_rieszPotential hs R (sub_ne_zero.mpr (Ne.symm hy))) (hρnn y)
  have hD : ∫ x, ρ x * q x ≤ rhoEnergy s ρ := by
    refine integral_mono hρq hW2 fun x => ?_
    rw [mul_comm (ρ x)]
    exact mul_le_mul_of_nonneg_right (hqp x) (hρnn x)
  -- (A) V ≥ K on the pairs
  have hA : (∑ i, ∑ j, if i < j then truncKernel s R (X i - X j) else 0) ≤
      ∑ i, ∑ j, if i < j then rieszPotential s (X i - X j) else 0 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      exact truncKernel_le_rieszPotential hs R (sub_ne_zero.mpr (hX h.ne))
    · simp [h]
  -- (E) positive definiteness with μ_N and ρ dx
  set μN : Measure (Pos d) := ((N : ℝ≥0∞)⁻¹) • ∑ i, Measure.dirac (X i) with hμN
  set ν : Measure (Pos d) := volume.withDensity fun y => ENNReal.ofReal (ρ y) with hν
  have : IsFiniteMeasure μN := by
    refine ⟨?_⟩
    rw [hμN, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast (by omega : 0 < N)))
      (ENNReal.natCast_lt_top N)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hρi.2
  have hνint : ∀ g : Pos d → ℝ, ∫ y, g y ∂ν = ∫ y, ρ y * g y := fun g => by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
      (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ENNReal.toReal_ofReal (hρnn y), smul_eq_mul]
  have hPD := truncKernel_posDef hs R μN ν
  have e1 : ∫ x, ∫ y, truncKernel s R (x - y) ∂ν ∂μN = (N : ℝ)⁻¹ * ∑ i, q (X i) := by
    rw [integral_empirical]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hνint]
    simp only [hqdef, mul_comm (ρ _)]
  have e2 : ∫ x, ∫ y, truncKernel s R (x - y) ∂μN ∂μN =
      (N : ℝ)⁻¹ * ∑ i, ((N : ℝ)⁻¹ * ∑ j, truncKernel s R (X i - X j)) := by
    rw [integral_empirical]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_empirical]
  have e3 : ∫ x, ∫ y, truncKernel s R (x - y) ∂ν ∂ν = ∫ x, ρ x * q x := by
    rw [hνint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hνint, hqdef, mul_comm (ρ _)]
  rw [e1, e2, e3] at hPD
  -- (F) arithmetic
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsym := sum_lt_truncKernel s R X
  set S := ∑ i, ∑ j, truncKernel s R (X i - X j) with hS
  set A := ∑ i, ∑ j, if i < j then rieszPotential s (X i - X j) else 0 with hAdef
  set B := ∑ i, ∑ j, if i < j then truncKernel s R (X i - X j) else 0 with hBdef
  set Q := ∑ i, q (X i) with hQ
  set J := ∫ x, ρ x * q x with hJ
  have hS' : (∑ i, ((N : ℝ)⁻¹ * ∑ j, truncKernel s R (X i - X j))) = (N : ℝ)⁻¹ * S := by
    rw [hS, Finset.mul_sum]
  rw [hS'] at hPD
  have hP : ∑ i, rhoPot s ρ (X i) ≤ Q + N * c := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hC (X i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    exact this
  have hPD' : Q ≤ S / (2 * N) + N * J / 2 := by
    have h2 : 2 * ((N : ℝ)⁻¹ * Q) * N ^ 2 ≤ ((N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * S) + J) * N ^ 2 :=
      mul_le_mul_of_nonneg_right hPD (by positivity)
    have h3 : 2 * ((N : ℝ)⁻¹ * Q) * N ^ 2 = 2 * N * Q := by field_simp
    have h4 : ((N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * S) + J) * N ^ 2 = S + J * N ^ 2 := by field_simp
    rw [h3, h4] at h2
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith
  have hAN : (S - N * K0) / (2 * N) ≤ 1 / (N : ℝ) * A := by
    rw [div_le_iff₀ (by positivity)]
    have : (S - N * K0) = 2 * B := by linarith
    rw [this]
    field_simp
    linarith
  have hSK : (S - N * K0) / (2 * N) = S / (2 * N) - K0 / 2 := by
    field_simp
  unfold posModEnergy
  rw [← hAdef]
  have hI : (N : ℝ) * J / 2 ≤ (N : ℝ) * rhoEnergy s ρ / 2 := by
    have := mul_le_mul_of_nonneg_left hD hn.le
    linarith
  linarith

/-- PRD-2 Step 4 (l.8351): with `R = N^{1/d}`, `𝒟_N ≥ -C N^{s/d}` for pairwise distinct positions, where
`C = 1/(s²Γ(s/2)) + ‖ρ‖_∞ π^{d/2} 2/((d-s) s Γ(s/2))`. -/
theorem posModEnergy_ge_neg_pow {d N : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d)
    {ρ : Pos d → ℝ} (hρm : Measurable ρ) (hρnn : ∀ y, 0 ≤ ρ y) (hρM : ∀ y, ρ y ≤ M)
    (hρi : Integrable ρ) (hW1 : ∀ x, Integrable fun y => rieszPotential s (x - y) * ρ y)
    (hW2 : Integrable fun x => rhoPot s ρ x * ρ x) (hN : 1 ≤ N) (X : Fin N → Pos d)
    (hX : Pairwise fun i j => X i ≠ X j) :
    -((1 / (s ^ 2 * Gamma (s / 2)) +
        M * (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)))) * (N : ℝ) ^ (s / d)) ≤
      posModEnergy s ρ X := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdpos : (0 : ℝ) < d := hs.trans hsd
  set R : ℝ := (N : ℝ) ^ (1 / (d : ℝ)) with hRdef
  have hR : 0 < R := rpow_pos_of_pos hn _
  have h := posModEnergy_lower_bound (R := R) hs hsd hR hρm hρnn hρM hρi hW1 hW2 hN X hX
  rw [truncKernel_zero hs hR.le] at h
  have hRs : R ^ s = (N : ℝ) ^ (s / d) := by
    rw [hRdef, ← rpow_mul hn.le]
    congr 1
    field_simp
  have hRsd : (N : ℝ) * R ^ (s - d) = (N : ℝ) ^ (s / d) := by
    rw [hRdef, ← rpow_mul hn.le]
    rw [show (N : ℝ) * (N : ℝ) ^ (1 / (d : ℝ) * (s - d)) = (N : ℝ) ^ (1 + 1 / (d : ℝ) * (s - d)) by
      rw [rpow_add hn, rpow_one]]
    congr 1
    field_simp
    ring
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  have e1 : -(2 / (s ^ 2 * Gamma (s / 2)) * R ^ s) / 2 = -(1 / (s ^ 2 * Gamma (s / 2))) * (N : ℝ) ^ (s / d) := by
    rw [hRs]
    field_simp
  have e2 : (N : ℝ) * (M * (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)) * R ^ (s - d))) =
      M * (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2))) * (N : ℝ) ^ (s / d) := by
    rw [← hRsd]
    ring
  rw [e1, e2] at h
  linarith

end KineticRiesz.LaneH

namespace KineticRiesz.LaneH

open MeasureTheory Set Real KineticRiesz Filter
open scoped ENNReal NNReal Topology

/-! ## PRD-2 assembly -/

/-- Positions of two independent `f₀`-distributed particles coincide with probability zero (R-3). -/
theorem prod_densMeas_diag_null {d : ℕ} (hd : 0 < d) (f₀ : Phase d → ℝ) [SFinite (densMeas f₀)] :
    ((densMeas f₀).prod (densMeas f₀)) {p : Phase d × Phase d | p.1.1 = p.2.1} = 0 := by
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hS : MeasurableSet {p : Phase d × Phase d | p.1.1 = p.2.1} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h : ∀ x : Phase d, densMeas f₀ (Prod.mk x ⁻¹' {p : Phase d × Phase d | p.1.1 = p.2.1}) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' {p : Phase d × Phase d | p.1.1 = p.2.1} =
        ({x.1} : Set (Pos d)) ×ˢ (univ : Set (Pos d)) := by
      ext w
      simp [eq_comm]
    rw [hpre]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [Measure.prod_apply hS]
  simp only [h, lintegral_zero]

/-- Under `P₀ = f₀^{⊗N}` the positions are pairwise distinct almost surely (`d ≥ 1`). -/
theorem ae_pairwise_ne_prodLaw {d : ℕ} (hd : 0 < d) {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (N : ℕ) : ∀ᵐ Z ∂(prodLaw f₀ N), Pairwise fun i j => (Z i).1 ≠ (Z j).1 := by
  have := isProbabilityMeasure_densMeas' hf
  have h : ∀ i j : Fin N, i ≠ j → ∀ᵐ Z ∂(prodLaw f₀ N), (Z i).1 ≠ (Z j).1 := by
    intro i j hij
    have hS : MeasurableSet {p : Phase d × Phase d | p.1.1 = p.2.1} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hm : Measurable fun Z : Config d N => (Z i, Z j) := by fun_prop
    rw [ae_iff]
    have h0 := prod_densMeas_diag_null hd f₀
    rw [← map_pair_prodLaw hf hij, Measure.map_apply hm hS] at h0
    convert h0 using 2
    ext Z
    simp
  have hall : ∀ᵐ Z ∂(prodLaw f₀ N), ∀ i j : Fin N, i ≠ j → (Z i).1 ≠ (Z j).1 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [h i j hij] with Z hZ _ using hZ
  filter_upwards [hall] with Z hZ i j hij using hZ i j hij

/-- The constant of PRD-2 Step 4: `1/(s²Γ(s/2)) + M π^{d/2} 2/((d-s) s Γ(s/2))`. -/
@[expose] noncomputable def gibbsConst (s : ℝ) (d : ℕ) (M : ℝ) : ℝ :=
  1 / (s ^ 2 * Gamma (s / 2)) + M * (π ^ ((d : ℝ) / 2) * 2 / (((d : ℝ) - s) * s * Gamma (s / 2)))

theorem gibbsConst_nonneg {s : ℝ} {d : ℕ} {M : ℝ} (hs : 0 < s) (hsd : s < d) (hM : 0 ≤ M) :
    0 ≤ gibbsConst s d M := by
  have hG : 0 < Gamma (s / 2) := Gamma_pos_of_pos (by linarith)
  have hds : 0 < (d : ℝ) - s := sub_pos.mpr hsd
  unfold gibbsConst
  exact add_nonneg (div_nonneg zero_le_one (mul_pos (pow_pos hs 2) hG).le)
    (mul_nonneg hM (div_nonneg (by positivity) (mul_pos (mul_pos hds hs) hG).le))

/-- PRD-2 Step 4, integrated: `Z_{N,β} ≤ exp(β C N^{s/d})` for `β ≥ 0`. -/
theorem partitionFn_le {d N : ℕ} {s M β : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hM : ∀ x, spatialDensity f₀ x ≤ M)
    (hW : ModEnergyWellDefined s f₀) (hN : 1 ≤ N) (hβ : 0 ≤ β) :
    partitionFn s N f₀ β ≤ ENNReal.ofReal (Real.exp (β * (gibbsConst s d M * (N : ℝ) ^ (s / d)))) := by
  have hd : 0 < d := by
    have : (0 : ℝ) < d := hs.trans hsd
    exact_mod_cast this
  have := isProbabilityMeasure_densMeas' hf
  have hP : IsProbabilityMeasure (prodLaw f₀ N) := by
    unfold prodLaw
    infer_instance
  have hρm : Measurable (spatialDensity f₀) := by
    have h := (hfm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
    exact h
  have hint' : Integrable f₀ ((volume : Measure (Pos d)).prod volume) := hf.2.1
  have hρi : Integrable (spatialDensity f₀) := hint'.integral_prod_left
  calc partitionFn s N f₀ β
      = ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ Z)) ∂(prodLaw f₀ N) := rfl
    _ ≤ ∫⁻ _Z, ENNReal.ofReal (Real.exp (β * (gibbsConst s d M * (N : ℝ) ^ (s / d))))
          ∂(prodLaw f₀ N) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pairwise_ne_prodLaw hd hf N] with Z hZ
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have h := posModEnergy_ge_neg_pow (ρ := spatialDensity f₀) (X := fun i => (Z i).1) hs hsd
          hρm (spatialDensity_nonneg hf.1) hM hρi hW.1 hW.2 hN hZ
        change _ ≤ modEnergy s f₀ Z at h
        have h2 := mul_le_mul_of_nonneg_left h hβ
        unfold gibbsConst
        linarith
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- PRD-2 (l.8328-8351) for `0 < s < d` and `β ≥ 0`: `0 < Z_{N,β} < ∞` and
`0 ≤ β I/2 ≤ log Z_{N,β} ≤ β C N^{s/d}`. -/
theorem log_partitionFn_bounds {d N : ℕ} {s M β : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hM : ∀ x, spatialDensity f₀ x ≤ M)
    (hW : ModEnergyWellDefined s f₀) (hN : 1 ≤ N) (hβ : 0 ≤ β) :
    partitionFn s N f₀ β ≠ 0 ∧ partitionFn s N f₀ β ≠ ⊤ ∧
      β * potI s f₀ / 2 ≤ Real.log (partitionFn s N f₀ β).toReal ∧
      Real.log (partitionFn s N f₀ β).toReal ≤ β * (gibbsConst s d M * (N : ℝ) ^ (s / d)) := by
  obtain ⟨hDi, hDE⟩ := integral_modEnergy_prodLaw hs hf hW hN
  have hup := partitionFn_le hs hsd hf hfm hM hW hN hβ
  have htop : partitionFn s N f₀ β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hlow := partitionFn_ge_exp hf N hDi β
  have hpos : partitionFn s N f₀ β ≠ 0 := by
    intro h0
    rw [h0] at hlow
    have h1 := le_antisymm hlow bot_le
    rw [ENNReal.ofReal_eq_zero] at h1
    linarith [Real.exp_pos (-β * ∫ Z, modEnergy s f₀ Z ∂(prodLaw f₀ N))]
  have hlog := log_partitionFn_ge hf N hDi β htop
  rw [hDE] at hlog
  refine ⟨hpos, htop, by linarith, ?_⟩
  have hZpos : 0 < (partitionFn s N f₀ β).toReal := ENNReal.toReal_pos hpos htop
  rw [Real.log_le_iff_le_exp hZpos]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hup

/-- PRD-2 conclusion (l.8351 and the form consumed by eq:gibbs): for every `B` and `ε > 0`, eventually in `N`,
for all `β ∈ [0, B]`, `0 < Z_{N,β} < ∞` and `N⁻¹ |log Z_{N,β}| ≤ ε`. -/
theorem log_partitionFn_div_tendsto {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hM : ∀ x, spatialDensity f₀ x ≤ M)
    (hW : ModEnergyWellDefined s f₀) (B : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
      partitionFn s N f₀ β ≠ 0 ∧ partitionFn s N f₀ β ≠ ⊤ ∧
      (1 / (N : ℝ)) * |Real.log (partitionFn s N f₀ β).toReal| ≤ ε := by
  intro ε hε
  have hdpos : (0 : ℝ) < d := hs.trans hsd
  have hM0 : 0 ≤ M := (spatialDensity_nonneg hf.1 0).trans (hM 0)
  have hC := gibbsConst_nonneg hs hsd hM0
  have hexp : 0 < 1 - s / d := by rw [sub_pos, div_lt_one hdpos]; exact hsd
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 - s / d))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun N : ℕ => (max B 0 * gibbsConst s d M) * (N : ℝ) ^ (-(1 - s / d))) atTop
      (𝓝 0) := by
    simpa using ht.const_mul (max B 0 * gibbsConst s d M)
  filter_upwards [ht2.eventually (eventually_le_nhds hε), eventually_ge_atTop 1] with N hN1 hN β hβ
  obtain ⟨h0, htop, hlo, hhi⟩ := log_partitionFn_bounds hs hsd hf hfm hM hW hN hβ.1
  refine ⟨h0, htop, ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hI := potI_nonneg hs hf.1
  have hlo' : 0 ≤ Real.log (partitionFn s N f₀ β).toReal := le_trans (div_nonneg (mul_nonneg hβ.1 hI) two_pos.le) hlo
  rw [abs_of_nonneg hlo']
  have hpow : (N : ℝ) ^ (-(1 - s / d)) = (N : ℝ) ^ (s / d) / N := by
    rw [show -(1 - s / d) = s / d - 1 by ring, rpow_sub hn, rpow_one]
  rw [hpow] at hN1
  have hP : 0 ≤ (N : ℝ) ^ (s / d) := rpow_nonneg hn.le _
  have hb : β * (gibbsConst s d M * (N : ℝ) ^ (s / d)) ≤
      max B 0 * (gibbsConst s d M * (N : ℝ) ^ (s / d)) :=
    mul_le_mul_of_nonneg_right (le_trans hβ.2 (le_max_left _ _)) (mul_nonneg hC hP)
  have hinv : (0 : ℝ) ≤ 1 / N := by positivity
  calc (1 / (N : ℝ)) * Real.log (partitionFn s N f₀ β).toReal
      ≤ (1 / (N : ℝ)) * (max B 0 * (gibbsConst s d M * (N : ℝ) ^ (s / d))) :=
        mul_le_mul_of_nonneg_left (hhi.trans hb) hinv
    _ = max B 0 * gibbsConst s d M * ((N : ℝ) ^ (s / d) / N) := by ring
    _ ≤ ε := hN1

end KineticRiesz.LaneH

namespace KineticRiesz.LaneH

open MeasureTheory Filter Topology InformationTheory KineticRiesz
open scoped ENNReal NNReal

/-! ## PRD-2 entropy part (eq:gibbs, l.8315-8327): `Γ_{N,β}` is the exponential tilt of `P₀`, and
`H(Q|Γ_{N,β}) = H(Q|P₀) + β E_Q 𝒟_N + log Z_{N,β}`. `gibbsRef`, `EqGibbs`: frozen LaneH definitions. -/


-- v5: `gibbsRef`, `EqGibbs` are imported from Frozen/LaneH (FREEZE-3).

theorem integrable_exp_modEnergy {d N : ℕ} {s β : ℝ} {f₀ : Phase d → ℝ}
    (hD : AEStronglyMeasurable (modEnergy (N := N) s f₀) (prodLaw f₀ N))
    (htop : partitionFn s N f₀ β ≠ ⊤) :
    Integrable (fun Z => Real.exp (-β * modEnergy s f₀ Z)) (prodLaw f₀ N) ∧
      ∫ Z, Real.exp (-β * modEnergy s f₀ Z) ∂(prodLaw f₀ N) = (partitionFn s N f₀ β).toReal := by
  have hm : AEStronglyMeasurable (fun Z => Real.exp (-β * modEnergy s f₀ Z)) (prodLaw f₀ N) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hD.const_mul (-β))
  have hnn : 0 ≤ᵐ[prodLaw f₀ N] fun Z => Real.exp (-β * modEnergy s f₀ Z) :=
    Filter.Eventually.of_forall fun Z => (Real.exp_pos _).le
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr htop)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  rfl

/-- `Γ_{N,β} = P₀` tilted by `-β 𝒟_N`, when `0 < Z_{N,β} < ∞`. -/
theorem gibbsRef_eq_tilted {d N : ℕ} {s β : ℝ} {f₀ : Phase d → ℝ}
    (hD : AEStronglyMeasurable (modEnergy (N := N) s f₀) (prodLaw f₀ N))
    (h0 : partitionFn s N f₀ β ≠ 0) (htop : partitionFn s N f₀ β ≠ ⊤) :
    gibbsRef s N f₀ β = (prodLaw f₀ N).tilted fun Z => -β * modEnergy s f₀ Z := by
  have hI := (integrable_exp_modEnergy hD htop).2
  unfold gibbsRef Measure.tilted
  congr 1
  funext Z
  rw [hI, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]

/-- The relative-entropy identity behind eq:gibbs: for a probability measure `Q` with `H(Q|P₀) < ∞` and
`𝒟_N ∈ L¹(Q) ∩ L¹(P₀)`, `0 < Z < ∞` gives `H(Q|Γ) < ∞` and `H(Q|Γ) = H(Q|P₀) + β E_Q 𝒟_N + log Z`. -/
theorem klDiv_gibbsRef {d N : ℕ} {s β : ℝ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (Q : Measure (Config d N)) [IsProbabilityMeasure Q]
    (hKL : klDiv Q (prodLaw f₀ N) ≠ ⊤) (hDQ : Integrable (modEnergy (N := N) s f₀) Q)
    (hDP : AEStronglyMeasurable (modEnergy (N := N) s f₀) (prodLaw f₀ N))
    (h0 : partitionFn s N f₀ β ≠ 0) (htop : partitionFn s N f₀ β ≠ ⊤) :
    klDiv Q (gibbsRef s N f₀ β) ≠ ⊤ ∧
      (klDiv Q (gibbsRef s N f₀ β)).toReal = (klDiv Q (prodLaw f₀ N)).toReal +
        β * ∫ Z, modEnergy s f₀ Z ∂Q + Real.log (partitionFn s N f₀ β).toReal := by
  have := isProbabilityMeasure_densMeas' hf
  have hP : IsProbabilityMeasure (prodLaw f₀ N) := by
    unfold prodLaw
    infer_instance
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hKL
  obtain ⟨hexp, hZ⟩ := integrable_exp_modEnergy hDP htop
  rw [gibbsRef_eq_tilted hDP h0 htop]
  have hfQ : Integrable (fun Z => -β * modEnergy s f₀ Z) Q := hDQ.const_mul (-β)
  have hac' : Q ≪ (prodLaw f₀ N).tilted fun Z => -β * modEnergy s f₀ Z :=
    hac.trans (absolutelyContinuous_tilted hexp)
  have hint := integrable_llr_tilted_right hac hfQ hllr hexp
  have hT : IsProbabilityMeasure ((prodLaw f₀ N).tilted fun Z => -β * modEnergy s f₀ Z) :=
    isProbabilityMeasure_tilted hexp
  refine ⟨klDiv_ne_top hac' hint, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac' (by rw [measure_univ, measure_univ]),
    toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_llr_tilted_right hac hfQ hexp hllr, hZ, integral_const_mul]
  ring

/-- PRD-2 closed for `0 < s < d`: `EqGibbs` for every law sequence `Q` of probability measures with
eventually `H(Q_N|P₀) < ∞`, eventually `𝒟_N ∈ L¹(Q_N)`, and `N⁻¹ E_{Q_N} 𝒟_N → 0`.
Helper premises `Measurable f₀` and `ρ₀ ≤ M` must be discharged by the consumer from pr:gibbs's hypotheses. -/
theorem eqGibbs_of_entropy {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hM : ∀ x, spatialDensity f₀ x ≤ M)
    (hW : ModEnergyWellDefined s f₀) (Q : (N : ℕ) → Measure (Config d N))
    [∀ N, IsProbabilityMeasure (Q N)]
    (hKL : ∀ᶠ N : ℕ in atTop, klDiv (Q N) (prodLaw f₀ N) ≠ ⊤)
    (hDQ : ∀ᶠ N : ℕ in atTop, Integrable (modEnergy (N := N) s f₀) (Q N))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (1 / (N : ℝ)) * |∫ Z, modEnergy s f₀ Z ∂(Q N)| ≤ ε)
    (B : ℝ) : EqGibbs s f₀ Q B := by
  refine ⟨hW, fun ε hε => ?_⟩
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hε2 : 0 < ε / 2 := by linarith
  have hε' : 0 < ε / (2 * (max B 0 + 1)) := div_pos hε (by linarith)
  filter_upwards [log_partitionFn_div_tendsto hs hsd hf hfm hM hW B (ε / 2) hε2, hKL, hDQ,
    hE _ hε', eventually_ge_atTop 1] with N hlog hKLN hDQN hEN hN β hβ
  obtain ⟨h0, htop, hlogN⟩ := hlog β hβ
  have hDP := (integral_modEnergy_prodLaw hs hf hW hN).1
  obtain ⟨hKLG, hid⟩ := klDiv_gibbsRef hf (Q N) hKLN hDQN hDP.aestronglyMeasurable h0 htop
  refine ⟨h0, htop, hKLG, hKLN, ?_⟩
  rw [hid]
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinv : (0 : ℝ) ≤ 1 / N := by positivity
  set E := ∫ Z, modEnergy s f₀ Z ∂(Q N)
  set L := Real.log (partitionFn s N f₀ β).toReal
  have h1 : |(klDiv (Q N) (prodLaw f₀ N)).toReal + β * E + L - (klDiv (Q N) (prodLaw f₀ N)).toReal|
      ≤ max B 0 * |E| + |L| := by
    rw [show (klDiv (Q N) (prodLaw f₀ N)).toReal + β * E + L - (klDiv (Q N) (prodLaw f₀ N)).toReal
      = β * E + L by ring]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_of_nonneg hβ.1]
    exact mul_le_mul_of_nonneg_right (hβ.2.trans (le_max_left _ _)) (abs_nonneg _)
  have h2 : max B 0 * ((1 / (N : ℝ)) * |E|) ≤ max B 0 * (ε / (2 * (max B 0 + 1))) :=
    mul_le_mul_of_nonneg_left hEN hB
  have h3 : max B 0 * (ε / (2 * (max B 0 + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  calc (1 / (N : ℝ)) * |(klDiv (Q N) (prodLaw f₀ N)).toReal + β * E + L -
        (klDiv (Q N) (prodLaw f₀ N)).toReal|
      ≤ (1 / (N : ℝ)) * (max B 0 * |E| + |L|) := mul_le_mul_of_nonneg_left h1 hinv
    _ = max B 0 * ((1 / (N : ℝ)) * |E|) + (1 / (N : ℝ)) * |L| := by ring
    _ ≤ ε := by linarith

end KineticRiesz.LaneH

namespace KineticRiesz.LaneH

open MeasureTheory Filter Topology InformationTheory KineticRiesz
open scoped ENNReal NNReal

/-! ## PRD-2 meanD (proof of pr:gibbs, l.8353-8360, the case `Q_{N,1} = f₀`):
`N⁻¹ E_{Q_N} 𝒟_N = E_{Q_N} H_N - H(f₀)` for symmetric laws with first marginal `f₀`, so eq:energy gives
`N⁻¹ E_{Q_N} 𝒟_N → 0`; with `Q_{N,1} = f₀` from eq:init this yields `EqGibbs` (`eqGibbs_of_initCond`). -/

/-- A symmetric law whose first one-particle marginal is `f₀` has every one-particle marginal `f₀`. -/
theorem map_eval_of_symm {d n : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    {μ : Measure (Config d (1 + n))} (hsym : IsSymmetric μ) (hm : marg 1 n μ = prodLaw f₀ 1)
    (i : Fin (1 + n)) : μ.map (fun Z => Z i) = densMeas f₀ := by
  set i₀ : Fin (1 + n) := Fin.castAdd n 0 with hi₀
  have h0 : μ.map (fun Z => Z i₀) = densMeas f₀ := by
    have hproj : Measurable fun (Z : Config d (1 + n)) (j : Fin 1) => Z (Fin.castAdd n j) := by
      fun_prop
    have hcomp : (fun Z : Config d (1 + n) => Z i₀) = (fun W : Config d 1 => W 0) ∘
        (fun (Z : Config d (1 + n)) (j : Fin 1) => Z (Fin.castAdd n j)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) hproj]
    change (marg 1 n μ).map (fun W : Config d 1 => W 0) = _
    rw [hm, map_eval_prodLaw hf]
  have hσ := hsym (Equiv.swap i₀ i)
  have hcomp : (fun Z : Config d (1 + n) => Z i) =
      (fun Z => Z i₀) ∘ (fun Z : Config d (1 + n) => Z ∘ Equiv.swap i₀ i) := by
    funext Z
    simp [Equiv.swap_apply_left]
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i₀) (by fun_prop), hσ, h0]

/-- `𝒟_N = N H_N - ½ ∑|v_i|² - ∑ p(x_i) + N I/2` (l.8355). -/
theorem modEnergy_eq_particleEnergy {d N : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (hN : 1 ≤ N)
    (Z : Config d N) :
    modEnergy s f₀ Z = (N : ℝ) * particleEnergy s Z - (1 / 2) * ∑ i, ‖(Z i).2‖ ^ 2
      - ∑ i, potP s f₀ (Z i).1 + (N : ℝ) * potI s f₀ / 2 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpair : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1) =
      ∑ i, ∑ j, if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  unfold modEnergy particleEnergy
  rw [hpair]
  field_simp
  ring

/-- For `s > 0`, `H(f₀) = (∫|v|² f₀ + I)/2` (the source's `K(f₀) + I/2`, l.8355-8360). -/
theorem vlasovEnergy_eq {d : ℕ} {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (hfm : Measurable f₀) (hW : ModEnergyWellDefined s f₀) :
    vlasovEnergy s f₀ = ((kineticPart f₀).toReal + potI s f₀) / 2 := by
  have hneg : interactionNeg s f₀ = 0 := by
    unfold interactionNeg
    have h : ∀ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) = 0 := fun p =>
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (rieszPotential_nonneg hs _))
    simp only [h, zero_mul, lintegral_zero]
  have hL : Measurable (spatialDensityL f₀) := by
    have h := hfm.ennreal_ofReal.lintegral_prod_right' (ν := (volume : Measure (Pos d)))
    exact h
  have hint' : Integrable f₀ ((volume : Measure (Pos d)).prod volume) := hf.2.1
  have hae : ∀ᵐ x : Pos d, spatialDensityL f₀ x = ENNReal.ofReal (spatialDensity f₀ x) := by
    filter_upwards [hint'.prod_right_ae] with x hx
    rw [spatialDensity, spatialDensityL,
      ofReal_integral_eq_lintegral_ofReal hx (Filter.Eventually.of_forall fun v => hf.1 _)]
  have hVm : Measurable fun p : Pos d × Pos d => ENNReal.ofReal (rieszPotential s (p.1 - p.2)) :=
    ((measurable_rieszPotential hs).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hpos : interactionPos s f₀ = ENNReal.ofReal (potI s f₀) := by
    have hprodm : Measurable fun p : Pos d × Pos d => ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
        spatialDensityL f₀ p.1 * spatialDensityL f₀ p.2 :=
      (hVm.mul (hL.comp measurable_fst)).mul (hL.comp measurable_snd)
    unfold interactionPos
    rw [Measure.volume_eq_prod, lintegral_prod _ hprodm.aemeasurable,
      potI, ofReal_integral_eq_lintegral_ofReal hW.2 (Filter.Eventually.of_forall fun x =>
        mul_nonneg (potP_nonneg hs hf.1 x) (spatialDensity_nonneg hf.1 x))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hin : ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * spatialDensityL f₀ y =
        ENNReal.ofReal (potP s f₀ x) := by
      rw [potP, ofReal_integral_eq_lintegral_ofReal (hW.1 x) (Filter.Eventually.of_forall fun y =>
        mul_nonneg (rieszPotential_nonneg hs _) (spatialDensity_nonneg hf.1 y))]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy, ENNReal.ofReal_mul (rieszPotential_nonneg hs _)]
    have hm : Measurable fun y => ENNReal.ofReal (rieszPotential s (x - y)) * spatialDensityL f₀ y :=
      ((measurable_rieszPotential hs).comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul hL
    calc ∫⁻ y, ENNReal.ofReal (rieszPotential s ((x, y).1 - (x, y).2)) * spatialDensityL f₀ (x, y).1 *
          spatialDensityL f₀ (x, y).2
        = spatialDensityL f₀ x * ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) *
            spatialDensityL f₀ y := by
          rw [← lintegral_const_mul _ hm]
          refine lintegral_congr fun y => ?_
          simp only
          ring
      _ = ENNReal.ofReal (potP s f₀ x * spatialDensity f₀ x) := by
          rw [hin, hx, ENNReal.ofReal_mul (potP_nonneg hs hf.1 x), mul_comm]
  rw [vlasovEnergy, hneg, hpos, ENNReal.toReal_ofReal (potI_nonneg hs hf.1), ENNReal.toReal_zero,
    sub_zero]

/-- meanD at fixed `N`: for a probability law `μ` with all one-particle marginals `f₀`,
`𝒟_N ∈ L¹(μ)` and `N⁻¹ |E_μ 𝒟_N| ≤ E_μ |H_N - H(f₀)|`. -/
theorem mean_modEnergy_bound {d N : ℕ} {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hW : ModEnergyWellDefined s f₀)
    (hK : kineticPart f₀ < ⊤) (hN : 1 ≤ N) (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hmap : ∀ i, μ.map (fun Z => Z i) = densMeas f₀)
    (hE : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂μ ≠ ⊤) :
    Integrable (modEnergy (N := N) s f₀) μ ∧
      (1 / (N : ℝ)) * |∫ Z, modEnergy s f₀ Z ∂μ| ≤
        (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂μ).toReal := by
  have hdm := isProbabilityMeasure_densMeas' hf
  set H := vlasovEnergy s f₀ with hHdef
  have hkin : Integrable (fun z : Phase d => ‖z.2‖ ^ 2) (densMeas f₀) ∧
      ∫ z, ‖z.2‖ ^ 2 ∂(densMeas f₀) = (kineticPart f₀).toReal := by
    refine integrable_and_integral_of_lintegral
      (by fun_prop : Continuous fun z : Phase d => ‖z.2‖ ^ 2).aestronglyMeasurable
      (fun z => by positivity) ENNReal.toReal_nonneg ?_
    rw [ENNReal.ofReal_toReal hK.ne, densMeas, lintegral_withDensity_eq_lintegral_mul₀
      hfm.ennreal_ofReal.aemeasurable
      (by fun_prop : Measurable fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2)).aemeasurable,
      kineticPart]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hf.1 z), mul_comm]
  have hq : QuasiMeasurePreserving (fun z : Phase d => z.1) (densMeas f₀) volume := by
    have h2 : QuasiMeasurePreserving (id : Phase d → Phase d) (densMeas f₀)
        ((volume : Measure (Pos d)).prod volume) :=
      ⟨measurable_id, by rw [Measure.map_id]; exact withDensity_absolutelyContinuous _ _⟩
    exact Measure.quasiMeasurePreserving_fst.comp h2
  have hpot : Integrable (fun z : Phase d => potP s f₀ z.1) (densMeas f₀) ∧
      ∫ z, potP s f₀ z.1 ∂(densMeas f₀) = potI s f₀ :=
    integrable_and_integral_of_lintegral
      ((aestronglyMeasurable_potP hs hf.2.1).comp_quasiMeasurePreserving hq)
      (fun z => potP_nonneg hs hf.1 _) (potI_nonneg hs hf.1) (lintegral_potP_densMeas hs hf hW)
  have htr : ∀ g : Phase d → ℝ, Integrable g (densMeas f₀) → ∀ i,
      Integrable (fun Z : Config d N => g (Z i)) μ ∧
        ∫ Z, g (Z i) ∂μ = ∫ z, g z ∂(densMeas f₀) := by
    intro g hg i
    have hmi : AEMeasurable (fun Z : Config d N => Z i) μ := (measurable_pi_apply i).aemeasurable
    rw [← hmap i] at hg ⊢
    exact ⟨(integrable_map_measure hg.aestronglyMeasurable hmi).mp hg,
      (integral_map hmi hg.aestronglyMeasurable).symm⟩
  have hk : ∀ i, Integrable (fun Z : Config d N => ‖(Z i).2‖ ^ 2) μ ∧
      ∫ Z, ‖(Z i).2‖ ^ 2 ∂μ = (kineticPart f₀).toReal := fun i =>
    ⟨(htr _ hkin.1 i).1, (htr _ hkin.1 i).2.trans hkin.2⟩
  have hp : ∀ i, Integrable (fun Z : Config d N => potP s f₀ (Z i).1) μ ∧
      ∫ Z, potP s f₀ (Z i).1 ∂μ = potI s f₀ := fun i =>
    ⟨(htr _ hpot.1 i).1, (htr _ hpot.1 i).2.trans hpot.2⟩
  have hV := measurable_rieszPotential (d := d) hs
  have hPm : Measurable (particleEnergy (d := d) (N := N) s) := by
    unfold particleEnergy
    refine ((Finset.measurable_sum _ fun i _ => ?_).const_mul _).add
      ((Finset.measurable_sum _ fun p _ => ?_).const_mul _)
    · fun_prop
    · exact hV.comp ((measurable_pi_apply p.1).fst.sub (measurable_pi_apply p.2).fst)
  have hHint : Integrable (fun Z => particleEnergy s Z - H) μ := by
    refine ⟨(hPm.sub measurable_const).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [Real.enorm_eq_ofReal_abs]
    exact lt_top_iff_ne_top.mpr hE
  have hPint : Integrable (particleEnergy (N := N) s) μ := by
    exact (hHint.add (integrable_const H)).congr (Filter.Eventually.of_forall fun Z => by simp)
  have hD : modEnergy (N := N) s f₀ = fun Z => (N : ℝ) * particleEnergy s Z -
      (1 / 2) * ∑ i, ‖(Z i).2‖ ^ 2 - ∑ i, potP s f₀ (Z i).1 + (N : ℝ) * potI s f₀ / 2 :=
    funext (modEnergy_eq_particleEnergy s f₀ hN)
  have hI1 : Integrable (fun Z : Config d N => ∑ i, ‖(Z i).2‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (hk i).1
  have hI2 : Integrable (fun Z : Config d N => ∑ i, potP s f₀ (Z i).1) μ :=
    integrable_finsetSum _ fun i _ => (hp i).1
  have hA := (hPint.const_mul (N : ℝ)).sub (hI1.const_mul (1 / 2))
  have hDint : Integrable (modEnergy (N := N) s f₀) μ := by
    rw [hD]
    exact (hA.sub hI2).add (integrable_const _)
  refine ⟨hDint, ?_⟩
  have hH : H = ((kineticPart f₀).toReal + potI s f₀) / 2 := vlasovEnergy_eq hs hf hfm hW
  have hval : ∫ Z, modEnergy s f₀ Z ∂μ = (N : ℝ) * ((∫ Z, particleEnergy s Z ∂μ) - H) := by
    have hPN : Integrable (fun Z => (N : ℝ) * particleEnergy s Z) μ := hPint.const_mul _
    have hK' : Integrable (fun Z : Config d N => 1 / 2 * ∑ i, ‖(Z i).2‖ ^ 2) μ := hI1.const_mul _
    have hA' : Integrable (fun Z => (N : ℝ) * particleEnergy s Z - 1 / 2 * ∑ i, ‖(Z i).2‖ ^ 2) μ := hA
    have hB' : Integrable (fun Z => (N : ℝ) * particleEnergy s Z - 1 / 2 * ∑ i, ‖(Z i).2‖ ^ 2 -
        ∑ i, potP s f₀ (Z i).1) μ := hA.sub hI2
    rw [hD]
    beta_reduce
    rw [integral_add hB' (integrable_const _), integral_sub hA' hI2,
      integral_sub hPN hK', integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hk i).1, integral_finsetSum _ fun i _ => (hp i).1]
    simp only [fun i => (hk i).2, fun i => (hp i).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, one_smul]
    rw [hH]
    ring
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [hval, abs_mul, abs_of_pos hn, ← mul_assoc, one_div, inv_mul_cancel₀ hn.ne', one_mul]
  have hsub : ∫ Z, particleEnergy s Z ∂μ - H = ∫ Z, (particleEnergy s Z - H) ∂μ := by
    rw [integral_sub hPint (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
  simp only [Real.norm_eq_abs]

/-- pr:gibbs, eq:gibbs from the producer's own conclusions, for `0 < s < d`: if the laws are symmetric
probability measures satisfying eq:init (only `Q_{N,1} = f₀` is used) and eq:energy, and eventually
`H(Q_N|P₀) < ∞`, then `EqGibbs s f₀ Q B` for every `B`. Helper premises `Measurable f₀` and `ρ₀ ≤ M`
are to be discharged by the consumer from pr:gibbs's hypotheses. -/
theorem eqGibbs_of_initCond {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hM : ∀ x, spatialDensity f₀ x ≤ M)
    (hW : ModEnergyWellDefined s f₀) (Q : (N : ℕ) → Measure (Config d N))
    [∀ N, IsProbabilityMeasure (Q N)] (hsym : ∀ N, IsSymmetric (Q N)) (hinit : InitCond f₀ Q)
    (hen : EnergyCond s f₀ Q) (hKL : ∀ᶠ N : ℕ in atTop, klDiv (Q N) (prodLaw f₀ N) ≠ ⊤)
    (B : ℝ) : EqGibbs s f₀ Q B := by
  obtain ⟨⟨hK, -, -⟩, -, hlim⟩ := hen
  have hfin : ∀ᶠ N : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  have hmain : ∀ᶠ N : ℕ in atTop, Integrable (modEnergy (N := N) s f₀) (Q N) ∧
      (1 / (N : ℝ)) * |∫ Z, modEnergy s f₀ Z ∂(Q N)| ≤
        (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N)).toReal := by
    filter_upwards [hfin, eventually_ge_atTop 1] with N h1 hN
    obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
    exact mean_modEnergy_bound hs hf hfm hW hK hN (Q (1 + n))
      (map_eval_of_symm hf (hsym _) (hinit.1 n)) (ne_top_of_lt h1)
  refine eqGibbs_of_entropy hs hsd hf hfm hM hW Q hKL (hmain.mono fun N h => h.1) ?_ B
  intro ε hε
  have hto : Tendsto (fun N =>
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at h
    exact h
  filter_upwards [hmain, hto.eventually (eventually_le_nhds hε)] with N h1 h2 using h1.2.trans h2

end KineticRiesz.LaneH

namespace KineticRiesz.LaneH

open MeasureTheory Set Real KineticRiesz Filter
open scoped ENNReal NNReal ContDiff

/-! ## Discharge lemmas for the helper premises of `eqGibbs_of_entropy` / `eqGibbs_of_initCond`
(consumer side): for `f₀` smooth with compact support, `Measurable f₀`, a bound `ρ₀ ≤ M`, and
`ModEnergyWellDefined s f₀` (`0 < s < d`) all hold. -/

theorem measurable_of_contDiff {d : ℕ} {f₀ : Phase d → ℝ} (h : ContDiff ℝ ∞ f₀) : Measurable f₀ :=
  h.continuous.measurable

/-- `ρ₀` is bounded for continuous compactly supported `f₀` (l.3158 premise "ρ₀ bounded"). -/
theorem spatialDensity_bounded {d : ℕ} {f₀ : Phase d → ℝ} (hc : Continuous f₀)
    (hcs : HasCompactSupport f₀) : ∃ M : ℝ, ∀ x, spatialDensity f₀ x ≤ M := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall 0
  refine ⟨volume.real (Metric.closedBall (0 : Pos d) R) • C, fun x => ?_⟩
  have hg : Integrable ((Metric.closedBall (0 : Pos d) R).indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hb : ∀ᵐ v : Pos d, ‖f₀ (x, v)‖ ≤ (Metric.closedBall (0 : Pos d) R).indicator (fun _ => C) v := by
    refine Filter.Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ Metric.closedBall (0 : Pos d) R
    · rw [indicator_of_mem hv]
      exact hC _
    · have hz : f₀ (x, v) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hv ?_
        have h1 := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
        exact (norm_snd_le (x, v)).trans h1
      rw [hz, norm_zero, indicator_of_notMem hv]
  have h := norm_integral_le_of_norm_le hg hb
  rw [integral_indicator_const _ measurableSet_closedBall] at h
  exact (le_abs_self _).trans h

/-- `ModEnergyWellDefined s f₀` for `0 < s < d` and a measurable probability density with bounded `ρ₀`. -/
theorem modEnergyWellDefined_of_bounded {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hfm : Measurable f₀)
    (hM : ∀ x, spatialDensity f₀ x ≤ M) : ModEnergyWellDefined s f₀ := by
  have hd : 0 < d := by
    have : (0 : ℝ) < d := hs.trans hsd
    exact_mod_cast this
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hρm : Measurable (spatialDensity f₀) := by
    have h := (hfm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
    exact h
  have hint' : Integrable f₀ ((volume : Measure (Pos d)).prod volume) := hf.2.1
  have hρi : Integrable (spatialDensity f₀) := hint'.integral_prod_left
  have hρnn : ∀ y, 0 ≤ spatialDensity f₀ y := spatialDensity_nonneg hf.1
  have hone : ∫ x, spatialDensity f₀ x = 1 := by
    rw [← hf.2.2]
    exact (integral_prod f₀ hint').symm
  set K0 := truncKernel s 1 (0 : Pos d) with hK0
  obtain ⟨hT, -⟩ := integrable_tailKernel (d := d) hs hsd one_pos
  set T := ∫ y : Pos d, tailKernel s 1 ‖y‖ with hTdef
  have hTx : ∀ x : Pos d, Integrable fun y => tailKernel s 1 ‖x - y‖ := fun x =>
    hT.comp_sub_left x
  have hg : ∀ x : Pos d, Integrable fun y =>
      K0 * spatialDensity f₀ y + M * tailKernel s 1 ‖x - y‖ := fun x =>
    (hρi.const_mul K0).add ((hTx x).const_mul M)
  have hVm := measurable_rieszPotential (d := d) hs
  have hm : ∀ x : Pos d, AEStronglyMeasurable
      (fun y => rieszPotential s (x - y) * spatialDensity f₀ y) volume := fun x =>
    ((hVm.comp (measurable_const.sub measurable_id)).mul hρm).aestronglyMeasurable
  have hb : ∀ x : Pos d, ∀ᵐ y : Pos d, ‖rieszPotential s (x - y) * spatialDensity f₀ y‖ ≤
      K0 * spatialDensity f₀ y + M * tailKernel s 1 ‖x - y‖ := by
    intro x
    have hae : ∀ᵐ y : Pos d, y ≠ x := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [hae] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have e := rieszPotential_sub_truncKernel hs 1 hxy
    have h1 := truncKernel_le_zero hs 1 (x - y)
    have h2 := tailKernel_nonneg hs 1 ‖x - y‖
    have h3 : spatialDensity f₀ y ≤ M := hM y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszPotential_nonneg hs _) (hρnn y))]
    have hsplit : rieszPotential s (x - y) = truncKernel s 1 (x - y) + tailKernel s 1 ‖x - y‖ := by
      linarith
    rw [hsplit, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (hρnn y))
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 h2)
  have hW1 : ∀ x, Integrable fun y => rieszPotential s (x - y) * spatialDensity f₀ y := fun x =>
    (hg x).mono' (hm x) (hb x)
  have hpb : ∀ x, ‖potP s f₀ x‖ ≤ K0 * 1 + M * T := fun x => by
    have h := norm_integral_le_of_norm_le (hg x) (hb x)
    rw [integral_add (hρi.const_mul K0) ((hTx x).const_mul M), integral_const_mul,
      integral_const_mul, hone,
      integral_sub_left_eq_self (fun y : Pos d => tailKernel s 1 ‖y‖) volume x] at h
    exact h
  refine ⟨hW1, ?_⟩
  have hPm := aestronglyMeasurable_potP hs hf.2.1
  refine (hρi.const_mul (K0 * 1 + M * T)).mono' (hPm.mul hρm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (spatialDensity f₀ x), abs_of_nonneg (hρnn x)]
  exact mul_le_mul_of_nonneg_right (hpb x) (hρnn x)

/-- Consumer form: for `f₀` smooth, compactly supported probability density and `0 < s < d`, every
helper premise of `eqGibbs_of_initCond` on `f₀` holds. -/
theorem gibbs_premises_of_Cc {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀) (hcs : HasCompactSupport f₀) :
    Measurable f₀ ∧ ∃ M : ℝ, (∀ x, spatialDensity f₀ x ≤ M) ∧ ModEnergyWellDefined s f₀ := by
  obtain ⟨M, hM⟩ := spatialDensity_bounded hsm.continuous hcs
  exact ⟨measurable_of_contDiff hsm, M, hM,
    modEnergyWellDefined_of_bounded hs hsd hf (measurable_of_contDiff hsm) hM⟩

end KineticRiesz.LaneH
