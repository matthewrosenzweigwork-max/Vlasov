module

public import KineticRiesz.Impl.LaneH.GavgPush

/-!
# th:main approximation chain, C4.1 node H1.a: transport representation and eq:cuttransport (source l.5313-5322)

For a smooth solution `f` on `[0,b]` (`0 < b`) with characteristic flow `Φ`, the staged two-sided flow `Y` of
`LaneH.charFlow_eq_flow_mp` (continuous, continuous inverse `Yi`, Lebesgue-measure preserving, `Φ = Y` on `[0,b]`)
represents the solution as `f_t = f₀ ∘ Yi_t` (`flow_rep`). For cut data `f₀ = B F₀ / m` this is eq:cuttransport,
`F^B_t = m⁻¹ (B ∘ Yi_t) (F₀ ∘ Yi_t) = m⁻¹ B_t U_t` (`cut_transport`), with `U_t = F₀ ∘ Yi_t` the transport of the uncut
data by the same flow, and the L¹ identity `∫ |F^B_t - U_t| = ∫ |B F₀ / m - F₀|` (volume preservation), the input of the
omitted-mass field bound (X5d.norm_rieszField_sub_le_mass) in eq:unif.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Transport representation of a smooth solution through the staged two-sided flow. -/
theorem flow_rep {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∃ Y Yi : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => Y p.1 p.2) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ z, Φ t z = Y t z) ∧
      (∀ t, MeasurePreserving (Y t) volume volume) ∧
      (∀ t, MeasurePreserving (Yi t) volume volume) ∧
      ∀ t ∈ Icc (0 : ℝ) b, ∀ w, f t w = f₀ (Yi t w) := by
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ :=
    LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hmpi : ∀ t, MeasurePreserving (Yi t) volume volume := fun t => by
    have hYt : Continuous (Y t) := hYc.comp (continuous_const.prodMk continuous_id)
    have hYit : Continuous (Yi t) := hYic.comp (continuous_const.prodMk continuous_id)
    let e : Phase d ≃ₜ Phase d :=
      { toFun := Y t, invFun := Yi t, left_inv := (hinv t).1, right_inv := (hinv t).2,
        continuous_toFun := hYt, continuous_invFun := hYit }
    exact (show MeasurePreserving e.toMeasurableEquiv volume volume from hmp t).symm
  refine ⟨Y, Yi, hYc, hYic, hinv, hΦY, hmp, hmpi, fun t ht w => ?_⟩
  conv_lhs => rw [← (hinv t).2 w]
  exact hconst t ht _

/-- eq:cuttransport for cut data `B F₀ / m`, with the L¹ identity for `F^B_t - U_t`, `U_t = F₀ ∘ Yi_t`. -/
theorem cut_transport {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {F₀ B : Phase d → ℝ} {m b : ℝ} (hb : 0 < b) {fB : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b fB) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 fB 0 b Φ) :
    ∃ Y Yi : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => Y p.1 p.2) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ z, Φ t z = Y t z) ∧
      (∀ t, MeasurePreserving (Y t) volume volume) ∧
      (∀ t, MeasurePreserving (Yi t) volume volume) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ w, fB t w = m⁻¹ * (B (Yi t w) * F₀ (Yi t w))) ∧
      ∀ t ∈ Icc (0 : ℝ) b,
        ∫ w, |fB t w - F₀ (Yi t w)| = ∫ z, |B z * F₀ z / m - F₀ z| := by
  obtain ⟨Y, Yi, hYc, hYic, hinv, hΦY, hmp, hmpi, hrep⟩ := flow_rep hs hb hf hΦ
  refine ⟨Y, Yi, hYc, hYic, hinv, hΦY, hmp, hmpi, fun t ht w => ?_, fun t ht => ?_⟩
  · rw [hrep t ht w]; ring
  · have hYit : Continuous (Yi t) := hYic.comp (continuous_const.prodMk continuous_id)
    have hYt : Continuous (Y t) := hYc.comp (continuous_const.prodMk continuous_id)
    let e : Phase d ≃ₜ Phase d :=
      { toFun := Yi t, invFun := Y t, left_inv := (hinv t).2, right_inv := (hinv t).1,
        continuous_toFun := hYit, continuous_invFun := hYt }
    have hemb : MeasurableEmbedding (Yi t) := e.measurableEmbedding
    rw [← (hmpi t).integral_comp hemb (fun z => |B z * F₀ z / m - F₀ z|)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [hrep t ht w])

end KineticRiesz.Impl.LaneE.C4
