module

public import KineticRiesz.Impl.LaneE.X5dMass

/-!
# th:main approximation chain, C4.1 node H1.lin: linear field-difference bound (source l.5326-5333, eq:unif)

For eq:unif the field of `U_t - F_t` must be bounded LINEARLY by `‖U_t - F_t‖_∞` (a sublinear power, as in eq:mass, does not
close Gronwall). Here: if `|f - F| ≤ b` pointwise with `b` integrable and its pushed spatial density bounded by `Rb`, then
`‖E[f] - E[F]‖ ≤ Rb · C_near + ∫ b` (kernel split at radius 1: near part through the spatial bound, far part through the mass).
With `b = S · 1_{ball}` both terms are `O(S)`. Route = X5d.norm_rieszField_sub_le_mass with the weight `f + F` replaced by `b`
and `ρ = 1`; reuses the staged X5dMass helpers.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {d : ℕ}

theorem norm_rieszField_sub_le_dom (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {f F : Phase d → ℝ} (hf : ∀ z, 0 ≤ f z) (hF : ∀ z, 0 ≤ F z) (hfi : Integrable f)
    (hFi : Integrable F) {X : Phase d → Pos d} (hX : Measurable X) {R : ℝ≥0}
    (hρf : (volume.withDensity fun z => ENNReal.ofReal (f z)).map X ≤ (R : ℝ≥0∞) • volume)
    (hρF : (volume.withDensity fun z => ENNReal.ofReal (F z)).map X ≤ (R : ℝ≥0∞) • volume)
    {b : Phase d → ℝ} (hb : ∀ z, |f z - F z| ≤ b z) (hbi : Integrable b) {Rb : ℝ≥0}
    (hρb : (volume.withDensity fun z => ENNReal.ofReal (b z)).map X ≤ (Rb : ℝ≥0∞) • volume)
    (x : Pos d) :
    ‖rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f z)).map X) x -
        rieszField s ((volume.withDensity fun z => ENNReal.ofReal (F z)).map X) x‖ ≤
      Rb * (LaneA.ballConst d * ((3 : ℝ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) +
        ∫ z, b z := by
  rw [X5d.rieszField_map_withDensity hf hfi.aemeasurable hX,
    X5d.rieszField_map_withDensity hF hFi.aemeasurable hX,
    ← integral_sub (X5d.integrable_smul_force hd hs hsd hf hfi hX hρf x)
      (X5d.integrable_smul_force hd hs hsd hF hFi hX hρF x)]
  have hsm : ∀ w, f w • rieszForce s (x - X w) - F w • rieszForce s (x - X w) =
      (f w - F w) • rieszForce s (x - X w) := fun w => (sub_smul _ _ _).symm
  simp only [hsm]
  have hb0 : ∀ w, 0 ≤ b w := fun w => (abs_nonneg _).trans (hb w)
  have hds : 0 < (d : ℝ) - (s + 1) := by linarith
  have hC0 : 0 ≤ (Rb : ℝ) * (LaneA.ballConst d * ((3 : ℝ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) :=
    mul_nonneg Rb.2 (mul_nonneg (LaneA.ballConst_nonneg d)
      (div_nonneg (Real.rpow_nonneg (by norm_num) _) hds.le))
  have hI0 : 0 ≤ ∫ z, b z := integral_nonneg hb0
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (add_nonneg hC0 hI0) ?_)
  have hn : ∀ w, ‖(f w - F w) • rieszForce s (x - X w)‖ =
      |f w - F w| * ‖rieszForce s (x - X w)‖ := fun w => by
    rw [norm_smul, Real.norm_eq_abs]
  simp only [hn]
  have h1 := X5d.lintegral_force_le hs one_pos hX x (a := fun w => |f w - F w|) (b := b)
    (fun w => abs_nonneg _) hb hbi.aemeasurable
  have hN := X5d.lintegral_density_nearK_le hd hsd one_pos hbi.aemeasurable hX hρb x
  rw [mul_one] at hN
  have h3 : ∫⁻ w, ENNReal.ofReal |f w - F w| ≤ ENNReal.ofReal (∫ z, b z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall hb0)]
    exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hb w)
  refine h1.trans ?_
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add hC0 hI0]
  exact add_le_add hN h3

end KineticRiesz.Impl.LaneE.C4
