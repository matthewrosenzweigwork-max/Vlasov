module

public import KineticRiesz.Impl.DensityGap

/-!
# th:main approximation chain, X5d.2: eq:densityP (source l.8756-8763)

"Transport gives `‖ρ_{F_t}‖_∞ ≤ ∫ sup_{x, |w-v| ≤ P(t)} F_0(x,w) dv ≤ C (1+P(t))^d`. Indeed each velocity
cube contributes its supremum times the volume of its `P(t)`-neighbourhood."

The pushed phase density is `F₀ ∘ Ψ`, where `Ψ` is a measurable inverse of the flow map (for a
Lipschitz field, `LaneA.pushDensity_eq_withDensity_inv`). If the velocity displacement of `Ψ` is at
most `P`, and `F₀ ≤ c g` with `g` having a finite first slab sum (eq:slabs), the position marginal
is bounded by `c · (∑_ν sup_{D_ν} g) · |B(0, √(∑_i (P+1)²))|` times Lebesgue measure. The bound depends
on `P` only through the ball, so a bound on `P` gives a bound on the density.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The constant of eq:densityP, in `ℝ≥0∞`. -/
noncomputable def densPConstE (g : Phase d → ℝ) (c P : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal c * (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) *
    volume (closedBall (0 : Pos d) (Real.sqrt (∑ _i : Fin d, (P + 1) ^ 2)))

/-- The constant of eq:densityP, in `ℝ≥0`. -/
noncomputable def densPConst (g : Phase d → ℝ) (c P : ℝ) : ℝ≥0 := (densPConstE g c P).toNNReal

theorem densPConstE_ne_top {g : Phase d → ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤) (c P : ℝ) :
    densPConstE g c P ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.ne) measure_closedBall_lt_top.ne

theorem coe_densPConst {g : Phase d → ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤) (c P : ℝ) :
    (densPConst g c P : ℝ≥0∞) = densPConstE g c P :=
  ENNReal.coe_toNNReal (densPConstE_ne_top hS c P)

/-- Velocity slices of the transported density (l.8759: each velocity cube contributes its
supremum times the volume of its `P`-neighbourhood). -/
theorem lintegral_slice_le {g F₀ : Phase d → ℝ} {c P : ℝ} (hc : 0 ≤ c)
    (hFg : ∀ z, F₀ z ≤ c * g z) {Ψ : Phase d → Phase d} (hP : ∀ y, ‖(Ψ y).2 - y.2‖ ≤ P)
    (x : Pos d) : ∫⁻ v, ENNReal.ofReal (F₀ (Ψ (x, v))) ≤ densPConstE g c P := by
  have hp : ∀ v, ENNReal.ofReal (F₀ (Ψ (x, v))) ≤ ENNReal.ofReal c *
      ∑' ν, (IntFlow.velBox (P + 1) ν).indicator
        (fun _ => ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) v := fun v => by
    have hz : Ψ (x, v) ∈ velocitySlab (IntFlow.roundIdx (Ψ (x, v))) := IntFlow.mem_slab_round _
    have hv : v ∈ IntFlow.velBox (P + 1) (IntFlow.roundIdx (Ψ (x, v))) := by
      refine IntFlow.mem_velBox_round ?_
      have := hP (x, v)
      simp only at this
      linarith
    have hg : ENNReal.ofReal (g (Ψ (x, v))) ≤ ∑' ν, (IntFlow.velBox (P + 1) ν).indicator
        (fun _ => ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) v :=
      calc ENNReal.ofReal (g (Ψ (x, v)))
          ≤ ⨆ z ∈ velocitySlab (IntFlow.roundIdx (Ψ (x, v))), ENNReal.ofReal (g z) :=
            le_iSup₂ (f := fun z (_ : z ∈ velocitySlab (IntFlow.roundIdx (Ψ (x, v)))) =>
              ENNReal.ofReal (g z)) _ hz
        _ = (IntFlow.velBox (P + 1) (IntFlow.roundIdx (Ψ (x, v)))).indicator
              (fun _ => ⨆ z ∈ velocitySlab (IntFlow.roundIdx (Ψ (x, v))), ENNReal.ofReal (g z)) v :=
            (indicator_of_mem hv (fun _ =>
              ⨆ z ∈ velocitySlab (IntFlow.roundIdx (Ψ (x, v))), ENNReal.ofReal (g z))).symm
        _ ≤ _ := ENNReal.le_tsum (f := fun ν => (IntFlow.velBox (P + 1) ν).indicator
              (fun _ => ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) v) _
    calc ENNReal.ofReal (F₀ (Ψ (x, v))) ≤ ENNReal.ofReal c * ENNReal.ofReal (g (Ψ (x, v))) := by
          rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hFg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hg zero_le
  calc ∫⁻ v, ENNReal.ofReal (F₀ (Ψ (x, v)))
      ≤ ∫⁻ v, ENNReal.ofReal c * ∑' ν, (IntFlow.velBox (P + 1) ν).indicator
          (fun _ => ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) v := lintegral_mono hp
    _ = ENNReal.ofReal c * ∫⁻ v, ∑' ν, (IntFlow.velBox (P + 1) ν).indicator
          (fun _ => ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) v :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ((∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) *
          volume (closedBall (0 : Pos d) (Real.sqrt (∑ _i : Fin d, (P + 1) ^ 2)))) :=
        mul_le_mul_of_nonneg_left (IntFlow.lintegral_velBox_tsum _ _) zero_le
    _ = densPConstE g c P := by rw [densPConstE, mul_assoc]

/-- X5d.2, eq:densityP (l.8756-8763). If the pushed phase density is `F₀ ∘ Ψ` with `Ψ` measurable and
of velocity displacement at most `P`, and `F₀ ≤ c g`, then its position marginal is at most
`densPConstE g c P` times Lebesgue measure. -/
theorem map_fst_withDensity_inv_le {g F₀ : Phase d → ℝ} {c P : ℝ} (hc : 0 ≤ c)
    (hF₀m : Measurable F₀) (hFg : ∀ z, F₀ z ≤ c * g z) {Ψ : Phase d → Phase d}
    (hΨm : Measurable Ψ) (hP : ∀ y, ‖(Ψ y).2 - y.2‖ ≤ P) :
    (volume.withDensity fun z => ENNReal.ofReal (F₀ (Ψ z))).map Prod.fst ≤
      densPConstE g c P • volume := by
  have hm : Measurable fun z => ENNReal.ofReal (F₀ (Ψ z)) :=
    ENNReal.measurable_ofReal.comp (hF₀m.comp hΨm)
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    ← Set.prod_univ, Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable,
    Measure.smul_apply, smul_eq_mul]
  simp only [Measure.restrict_univ]
  calc ∫⁻ x in A, ∫⁻ v, ENNReal.ofReal (F₀ (Ψ (x, v)))
      ≤ ∫⁻ _ in A, densPConstE g c P := lintegral_mono fun x => lintegral_slice_le hc hFg hP x
    _ = densPConstE g c P * volume A := setLIntegral_const _ _

/-- X5d.2 in the `ℝ≥0` form of `IsRieszCharSol.density_bound`. -/
theorem map_fst_withDensity_inv_le_nnreal {g F₀ : Phase d → ℝ} {c P : ℝ} (hc : 0 ≤ c)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hF₀m : Measurable F₀) (hFg : ∀ z, F₀ z ≤ c * g z) {Ψ : Phase d → Phase d}
    (hΨm : Measurable Ψ) (hP : ∀ y, ‖(Ψ y).2 - y.2‖ ≤ P) :
    (volume.withDensity fun z => ENNReal.ofReal (F₀ (Ψ z))).map Prod.fst ≤
      (densPConst g c P : ℝ≥0∞) • volume := by
  rw [coe_densPConst hS]
  exact map_fst_withDensity_inv_le hc hF₀m hFg hΨm hP

end KineticRiesz.Impl.LaneE.X5d
