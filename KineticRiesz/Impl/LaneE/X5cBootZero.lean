module

public import KineticRiesz.Impl.LaneE.X5cApriori
public import KineticRiesz.Impl.LaneE.X5dSuperDer

/-!
# th:main approximation chain, X5c.2 input: uniform unit-scale Lipschitz bound of the initial field

Above Coulomb, the field `E'_0` of a datum `μ` with mass `≤ 1`, spatial density `≤ R` and slab-Lipschitz sum
`≤ ΛF` is unit-scale Lipschitz with a constant `K` that depends only on `d, s, R, ΛF`. This is the base case of
the bootstrap (the starting value of the exit quantity `B`, source l.9400-9407).
Route: eq:lipV at horizon `0` (the constant `lipVBound d ΛF L B 0` does not depend on `L, B`), then the
Eulerian core `superder_core` with `ρ' = 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

theorem lipVBound_zero (Λ : ℝ≥0∞) (L B : ℝ≥0) : lipVBound d Λ L B 0 = lipVBound d Λ 0 0 0 := by
  simp only [lipVBound, mul_zero]

theorem rieszField_zero_dens {s : ℝ} (x : Pos d) :
    rieszField s (volume.withDensity fun _ : Pos d => ENNReal.ofReal 0) x = 0 := by
  simp [rieszField]

/-- Uniform unit-scale Lipschitz bound of the initial field (above Coulomb). -/
theorem unitLip_zero (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hsd2 : (d : ℝ) - 2 < s) (R : ℝ≥0) (ΛF : ℝ≥0∞) (hΛF : ΛF ≠ ⊤) :
    ∃ K : ℝ≥0, ∀ (μ : Phase d → ℝ) (T' : ℝ) (Φ' : ℝ → Phase d → Phase d), 0 ≤ T' →
      (∀ z, 0 ≤ μ z) → Integrable μ → Measurable μ →
      (volume.withDensity fun z => ENNReal.ofReal (μ z)) univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (μ z)) < ⊤ →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (μ z) (μ z') / edist z z') ≤ ΛF →
      IsRieszCharSol s μ T' Φ' →
      (pushDensity μ Φ' 0).map Prod.fst ≤ (R : ℝ≥0∞) • volume →
      ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
        ‖rieszField s ((pushDensity μ Φ' 0).map Prod.fst) x -
          rieszField s ((pushDensity μ Φ' 0).map Prod.fst) x'‖ ≤ K * ‖x - x'‖ := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hsd2' : (d : ℝ) < s + 2 := by linarith
  set Λρ := lipVBound d ΛF 0 0 0 with hΛρdef
  have hΛρ : 0 ≤ Λρ := lipVBound_nonneg _ _ _ _ _
  set c : ℝ := (Λρ + 0) * innerC d s 1 +
    (0 + interpConst d (Λρ + 0) * (1 + 1 ^ ((1 : ℝ) / (d + 1)))) * outerC d s 1 +
    8 * superB d s R 1 / 1 with hcdef
  refine ⟨c.toNNReal, fun μ T' Φ' hT' hμ0 hμi hμm hM hsupμ hlipμ h hR0 x x' hxx => ?_⟩
  have h0 : IsRieszCharSol s μ 0 Φ' := isRieszCharSol_mono h hT'
  have hR00 : ∀ t ∈ Icc (0 : ℝ) 0, (pushDensity μ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume :=
    fun t ht => by rw [le_antisymm ht.2 ht.1]; exact hR0
  have hB := field_bound_sol hd1 hs0 hs1 h0 hM hR00
  obtain ⟨L, hL⟩ := h0.lip_force hsd2
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h0 y
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  have hinv : Function.RightInverse (fun z : Phase d => z) (Φ' 0) := fun z =>
    KineticRiesz.Impl.IntFlow.flow_zero h0.field_integrable h0.flow_eq z le_rfl
  have hmapeq := LaneA.pushDensity_map_fst_eq hL hB hmeas h0.field_integrable h0.flow_eq h00 hinv
    hμm hμ0 hμi
  set ρ : Pos d → ℝ := fun y => ∫ v, μ (y, v) with hρdef
  have hlipρ : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ y - ρ y'| ≤ Λρ * ‖y - y'‖ := fun y y' hyy => by
    have h1 := X5d.abs_slice_sub_le_lipV hμ0 (ae_eq_refl μ) hsupμ (hlipμ.trans_lt hΛF.lt_top) hL hB
      h0.field_integrable h0.flow_eq h00 hinv hyy
    have h2 : lipVConst μ L ⟨superB d s R 1, superB_nonneg hs1 R 1⟩ 0 ≤ Λρ := by
      rw [hΛρdef, ← lipVBound_zero ΛF L]
      exact lipVConst_le_lipVBound hΛF hlipμ L _ 0
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => integral_nonneg fun v => hμ0 _
  have hρc : Continuous ρ := X5d.continuous_of_unitLip hlipρ
  have hρR : ∀ y, ρ y ≤ R := fun y =>
    N6.le_of_withDensity_le hρc (by rw [← hmapeq]; exact hR0) y
  have hU : volume.withDensity (fun y => ENNReal.ofReal (ρ y)) univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← hmapeq]
    exact X5d.pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h0 h00).measurable hM
  have hρi : Integrable ρ := X5d.integrable_of_withDensity_univ hρ0 hρc.measurable hU
  have hL1 : ∫ y, |ρ y - (fun _ : Pos d => (0 : ℝ)) y| ≤ 1 := by
    have e : (fun y => |ρ y - (fun _ : Pos d => (0 : ℝ)) y|) = ρ := by
      funext y; simp only [sub_zero, abs_of_nonneg (hρ0 y)]
    rw [e, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hρ0)
      hρc.measurable.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hU
    simpa using hU
  have hQ : ∀ z, ‖rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) z -
      rieszField s (volume.withDensity fun y => ENNReal.ofReal ((fun _ : Pos d => (0 : ℝ)) y)) z‖ ≤
        superB d s R 1 := fun z => by
    rw [rieszField_zero_dens, sub_zero, ← hmapeq]
    exact hB 0 h00 z
  have hmain := superder_core hd1 hs0 hs1 hsd2' (ρ := ρ) (ρ' := fun _ => 0) (ρ'' := ρ) hρ0
    (fun _ => le_rfl) hρc.measurable measurable_const hρi (integrable_zero _ _ _) hρR
    (fun _ => R.2) hΛρ le_rfl hlipρ hlipρ (fun y y' _ => by simp) (G := 0) (fun y => by simp)
    (hρi.sub (integrable_zero _ _ _)) hL1 hQ one_pos hxx
  rw [rieszField_zero_dens, rieszField_zero_dens, sub_zero, sub_zero] at hmain
  rw [hmapeq]
  exact hmain.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) (norm_nonneg _))

end KineticRiesz.Impl.LaneE.X5c
