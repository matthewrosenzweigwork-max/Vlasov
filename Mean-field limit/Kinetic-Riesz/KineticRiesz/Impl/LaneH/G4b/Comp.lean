module

public import KineticRiesz.Impl.LaneH.RemStab.PhaseField
public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Frozen.LaneH.GZero

/-! # Lane H checked helper: lem:gavg node G4b-2 (components, summation, normalization; l.7722-7727, l.7764-7765)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: `idealMajorant_of_local_stab` (interface 6a8a5e97), fields 3-4;
`exists_smoothCharFlow` is burden B1 of C's REVIEW_G4b_iface (the reference flow that `hcont` needs at the limit centres).
* `exists_charFlowExt`: a perturbed solution has a characteristic flow from time `0` on `[a,b]` for every external field
  that is uniformly Lipschitz in `x` and continuous in `t` (global Picard-Lindelöf, staged RS3b-ii `RemStab.exists_sol`).
* `exists_smoothCharFlow` (B1): every solution of lem:local's class on `[a,b] ∋ 0` has an `IsSmoothCharFlow`.
* `isProbDensity_comp_inv`: transport of a probability density by a measure-preserving homeomorphism.
* `isProbDensity_packet`: `ℓ^{-d} G₀(ℓ⁻¹(x - c), v - p)` is a probability density (the summands of `gZero`).
* `comp_of_sol` (G4b-2): the components `gⱼ ∘ (Y t)⁻¹`, transported along the TOTAL characteristic flow `Y`, sum to the
  solution with weight `1/L`, and each is a probability density at every time. Reuse: staged `charFlow_eq_flow_mp`
  (GavgPush; A's flow and Liouville).
* `gZero_comp` : the specialisation to the data `gZero G₀ ℓ ϖ` of eq:ideal. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology KineticRiesz
open scoped NNReal ENNReal

variable {d : ℕ}

/-- A characteristic flow of a perturbed solution plus a Lipschitz, time-continuous external field. -/
theorem exists_charFlowExt {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {G' : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ G' f₀ a b F) {H : ℝ → Pos d → Pos d} {KH : ℝ≥0}
    (hHL : ∀ t ∈ Icc a b, LipschitzWith KH (H t)) (hHc : ∀ x, ContinuousOn (H · x) (Icc a b))
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ Ψ : ℝ → Phase d → Phase d, IsSmoothCharFlowExt s κ H F a b Ψ := by
  obtain ⟨K, hK, hc⟩ := RemStab.perturbed_phaseField hs hF hHL hHc
  have h := fun z : Phase d =>
    RemStab.exists_sol (f := fun t (z : Phase d) => (z.2, κ • rieszFieldSmooth s (F t) z.1 + H t z.1))
      hK hc (t₁ := 0) ⟨ha, hb⟩ z
  choose α hα0 hαd using h
  exact ⟨fun u z => α z u, hα0, fun z t ht => hαd z t ht⟩

/-- B1: a solution of lem:local's class has a characteristic flow on `[a,b] ∋ 0`. -/
theorem exists_smoothCharFlow {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f)
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s κ f a b Φ :=
  exists_charFlowExt hs (RemStab.perturbed_of_smooth hf) (H := fun _ _ => 0) (KH := 0)
    (fun _ _ => LipschitzWith.const 0) (fun _ => continuousOn_const) ha hb

/-- Transport of a probability density by a measure-preserving homeomorphism `Y` with inverse `Yi`. -/
theorem isProbDensity_comp_inv {g : Phase d → ℝ} (hg : IsProbDensity g) {Y Yi : Phase d → Phase d}
    (hY : Continuous Y) (hYi : Continuous Yi) (hl : Function.LeftInverse Yi Y)
    (hr : Function.RightInverse Yi Y) (hmp : MeasurePreserving Y volume volume) :
    IsProbDensity (fun z => g (Yi z)) := by
  let e : Phase d ≃ᵐ Phase d :=
    { toFun := Y, invFun := Yi, left_inv := hl, right_inv := hr,
      measurable_toFun := hY.measurable, measurable_invFun := hYi.measurable }
  have hmps : MeasurePreserving e.symm volume volume := MeasurePreserving.symm e hmp
  refine ⟨fun z => hg.1 _, ?_, ?_⟩
  · exact (hmps.integrable_comp_emb e.symm.measurableEmbedding).2 hg.2.1
  · exact (hmps.integral_comp' g).trans hg.2.2

/-- The phase-space map `(x, v) ↦ (ℓ⁻¹(x - c), v - p)` multiplies Lebesgue measure by `ℓ^d`. -/
theorem map_packetCoord {ℓ : ℝ} (hℓ : 0 < ℓ) (q : Pos d × Pos d) :
    Measure.map (fun z : Phase d => (ℓ⁻¹ • (z.1 - q.1), z.2 - q.2)) volume =
      ENNReal.ofReal (ℓ ^ d) • (volume : Measure (Phase d)) := by
  have h1 : Measure.map (fun x : Pos d => ℓ⁻¹ • (x - q.1)) volume =
      ENNReal.ofReal (ℓ ^ d) • (volume : Measure (Pos d)) := by
    have e : (fun x : Pos d => ℓ⁻¹ • (x - q.1)) = (fun x => ℓ⁻¹ • x) ∘ (fun x => x - q.1) := rfl
    rw [e, ← Measure.map_map (measurable_const_smul ℓ⁻¹) (measurable_sub_const q.1),
      map_sub_right_eq_self, Measure.map_addHaar_smul _ (inv_ne_zero hℓ.ne'),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hℓ d)]
  have h2 : Measure.map (fun v : Pos d => v - q.2) volume = volume :=
    map_sub_right_eq_self _ _
  have e2 : (fun z : Phase d => (ℓ⁻¹ • (z.1 - q.1), z.2 - q.2)) =
      Prod.map (fun x : Pos d => ℓ⁻¹ • (x - q.1)) (fun v : Pos d => v - q.2) := rfl
  have hm1 : Measurable (fun x : Pos d => ℓ⁻¹ • (x - q.1)) :=
    (measurable_const_smul ℓ⁻¹).comp (measurable_sub_const q.1)
  rw [e2, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hm1 (measurable_sub_const q.2),
    h1, h2, Measure.prod_smul_left]

/-- The summands of `gZero` are probability densities. -/
theorem isProbDensity_packet {G0 : Phase d → ℝ} (hG0 : IsProbDensity G0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (q : Pos d × Pos d) :
    IsProbDensity (fun z : Phase d => ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • (z.1 - q.1), z.2 - q.2)) := by
  set S : Phase d → Phase d := fun z => (ℓ⁻¹ • (z.1 - q.1), z.2 - q.2) with hSdef
  have hSm : Measurable S :=
    (((measurable_const_smul ℓ⁻¹).comp (measurable_sub_const q.1)).comp measurable_fst).prodMk
      ((measurable_sub_const q.2).comp measurable_snd)
  have hmap := map_packetCoord (d := d) hℓ q
  set g : Phase d → ℝ := fun w => ℓ ^ (-(d : ℝ)) * G0 w with hgdef
  have hgi : Integrable g volume := hG0.2.1.const_mul _
  have hc : ENNReal.ofReal (ℓ ^ d) ≠ ∞ := ENNReal.ofReal_ne_top
  have hgm : AEStronglyMeasurable g (Measure.map S volume) := by
    rw [hmap]; exact hgi.aestronglyMeasurable.smul_measure _
  have hfun : (fun z : Phase d => ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • (z.1 - q.1), z.2 - q.2)) = g ∘ S := rfl
  have hpow : ℓ ^ d * ℓ ^ (-(d : ℝ)) = 1 := by
    rw [Real.rpow_neg hℓ.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_pos hℓ d).ne']
  refine ⟨fun z => mul_nonneg (Real.rpow_nonneg hℓ.le _) (hG0.1 _), ?_, ?_⟩
  · rw [hfun, ← integrable_map_measure hgm hSm.aemeasurable, hmap]
    exact hgi.smul_measure hc
  · rw [hfun]
    show ∫ z, g (S z) = 1
    rw [← integral_map hSm.aemeasurable hgm, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_pos hℓ d).le, hgdef, integral_const_mul, hG0.2.2, smul_eq_mul,
      mul_one, hpow]

/-- G4b-2: components transported along the total characteristic flow. -/
theorem comp_of_sol {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {L : ℕ}
    {g₀ : Phase d → ℝ} {gc : Fin L → Phase d → ℝ}
    (hsum : ∀ z, g₀ z = (1 / (L : ℝ)) * ∑ j, gc j z) (hgc : ∀ j, IsProbDensity (gc j))
    {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 g₀ a b f) :
    ∃ Y Yi : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => Y p.1 p.2) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t, MeasurePreserving (Y t) volume volume) ∧
      IsSmoothCharFlow s 1 f a b Y ∧
      (∀ t ∈ Icc a b, ∀ w, f t (Y t w) = g₀ w) ∧
      (∀ t ∈ Icc a b, ∀ z, f t z = (1 / (L : ℝ)) * ∑ j, gc j (Yi t z)) ∧
      ∀ j, ∀ t, IsProbDensity (fun z => gc j (Yi t z)) := by
  obtain ⟨Φ, hΦ⟩ := exists_smoothCharFlow hs hf ha hb
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hab ha hb hf hΦ
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f a b Φ := hΦ
  have hYflow : IsSmoothCharFlow s 1 f a b Y := by
    refine ⟨fun z => ?_, fun z t ht => ?_⟩
    · rw [← hΦY 0 ⟨ha, hb⟩ z]; exact hΦ'.1 z
    · have h := hΦ'.2 z t ht
      rw [hΦY t ht z] at h
      exact h.congr (fun u hu => (hΦY u hu z).symm) (hΦY t ht z).symm
  refine ⟨Y, Yi, hYc, hYic, hinv, hmp, hYflow, hconst, fun t ht z => ?_, fun j t => ?_⟩
  · rw [← hsum, ← hconst t ht, (hinv t).2 z]
  · exact isProbDensity_comp_inv (hgc j) (hYc.comp (continuous_const.prodMk continuous_id))
      (hYic.comp (continuous_const.prodMk continuous_id)) (hinv t).1 (hinv t).2 (hmp t)

/-- G4b-2 at the data of eq:ideal: `g⁰ = gZero G₀ ℓ ϖ` (l.7722-7724). -/
theorem gZero_comp {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {L : ℕ}
    {G0 : Phase d → ℝ} (hG0 : IsProbDensity G0) {ℓ : ℝ} (hℓ : 0 < ℓ) (ϖ : Fin L → Pos d × Pos d)
    {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ ϖ) a b f) :
    ∃ Y Yi : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => Y p.1 p.2) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t, MeasurePreserving (Y t) volume volume) ∧
      IsSmoothCharFlow s 1 f a b Y ∧
      (∀ t ∈ Icc a b, ∀ w, f t (Y t w) = LaneH.gZero G0 ℓ ϖ w) ∧
      (∀ t ∈ Icc a b, ∀ z, f t z = (1 / (L : ℝ)) * ∑ j,
        ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • ((Yi t z).1 - (ϖ j).1), (Yi t z).2 - (ϖ j).2)) ∧
      ∀ j, ∀ t, IsProbDensity (fun z =>
        ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • ((Yi t z).1 - (ϖ j).1), (Yi t z).2 - (ϖ j).2)) :=
  comp_of_sol hs (gc := fun j z => ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • (z.1 - (ϖ j).1), z.2 - (ϖ j).2))
    (fun _ => rfl) (fun j => isProbDensity_packet hG0 hℓ (ϖ j)) hab ha hb hf

end KineticRiesz.Impl.LaneH.G4b
