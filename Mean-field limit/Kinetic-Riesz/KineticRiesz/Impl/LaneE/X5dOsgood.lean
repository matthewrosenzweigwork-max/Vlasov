module

public import KineticRiesz.Impl.LaneE.X5dMass

/-!
# th:main approximation chain, X5d.3: the eq:osgood field inequality (source l.9225-9254)

At and below Coulomb (`s ≤ d - 2`, i.e. `α ≤ d - 1`): "a change of flow costs at most `C ω(D(t))`
... the two spatial arguments differ by at most `D(t)`" together with eq:mass for the change of
initial density. Here: the field of `f` pushed by `X` at `x` against the field of `F` pushed by `X'`
at `x'` is split as
`[f by X at x − f by X' at x']` (Lane A's `field_gap`, modulus `ω(D) = D (1 - log D)`) plus
`[f by X' − F by X' at x']` (X5d.1, `norm_rieszField_sub_le_mass`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The Riesz kernel centred at `x` is integrable against a nonnegative integrable density pushed by
a measurable position map with bounded spatial density. -/
theorem integrable_force_map (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {f : Phase d → ℝ} (hf : ∀ z, 0 ≤ f z) (hfi : Integrable f) {X : Phase d → Pos d}
    (hX : Measurable X) {R : ℝ≥0}
    (hρf : (volume.withDensity fun z => ENNReal.ofReal (f z)).map X ≤ (R : ℝ≥0∞) • volume)
    (x : Pos d) :
    Integrable (fun y => rieszForce s (x - y))
      ((volume.withDensity fun z => ENNReal.ofReal (f z)).map X) := by
  have hK : Measurable fun y : Pos d => rieszForce s (x - y) :=
    (LaneA.measurable_rieszForce s).comp (measurable_const.sub measurable_id)
  rw [integrable_map_measure hK.aestronglyMeasurable hX.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hfi.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_smul_force hd hs hsd hf hfi hX hρf x).congr
    (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hf w)]

/-- X5d.3, the eq:osgood field inequality (l.9225-9254), at and below Coulomb (`s ≤ d - 2`).
`f` is pushed by `X`, and `F` by `X'`; all three relevant spatial measures have density at most `R`,
`f` has mass at most `M`, `∫ |f - F| ≤ δ` with `δ > 0`, and the maps and the evaluation points are
`D`-close with `0 < D ≤ 1/6`. Then the two fields differ by at most
`gapConst d s R M · ω(D) + massConst d s R · δ^{1-(s+1)/d}`. -/
theorem norm_rieszField_sub_le_osgood (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    {f F : Phase d → ℝ} (hf : ∀ z, 0 ≤ f z) (hF : ∀ z, 0 ≤ F z) (hfi : Integrable f)
    (hFi : Integrable F) {X X' : Phase d → Pos d} (hX : Measurable X) (hX' : Measurable X')
    {R M : ℝ≥0} (hM : (volume.withDensity fun z => ENNReal.ofReal (f z)) univ ≤ M)
    (hρ : (volume.withDensity fun z => ENNReal.ofReal (f z)).map X ≤ (R : ℝ≥0∞) • volume)
    (hρ' : (volume.withDensity fun z => ENNReal.ofReal (f z)).map X' ≤ (R : ℝ≥0∞) • volume)
    (hρF : (volume.withDensity fun z => ENNReal.ofReal (F z)).map X' ≤ (R : ℝ≥0∞) • volume)
    {δ : ℝ} (hδ : 0 < δ) (hfF : ∫ z, |f z - F z| ≤ δ)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1 / 6) {x x' : Pos d} (hxx : ‖x - x'‖ ≤ D)
    (hXX : ∀ w, ‖X w - X' w‖ ≤ D) :
    ‖rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f z)).map X) x -
        rieszField s ((volume.withDensity fun z => ENNReal.ofReal (F z)).map X') x'‖ ≤
      LaneA.gapConst d s R M * LaneA.omegaLog D + massConst d s R * δ ^ (1 - (s + 1) / d) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f z)).map X') x') _).trans
    (add_le_add ?_ ?_)
  · exact LaneA.field_gap hd hs hsd hM hX hX' hρ hρ'
      (integrable_force_map hd1 hs hs1 hf hfi hX hρ x)
      (integrable_force_map hd1 hs hs1 hf hfi hX' hρ' x') hD0 hD1 hxx hXX
  · exact norm_rieszField_sub_le_mass hd1 hs hs1 hf hF hfi hFi hX' hρ' hρF hδ hfF x'

end KineticRiesz.Impl.LaneE.X5d
