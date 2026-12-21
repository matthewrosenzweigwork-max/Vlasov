module

public import KineticRiesz.Impl.LaneE.C4C1Dens
public import KineticRiesz.Impl.LaneE.C4TCut

/-!
# th:main approximation chain, C4.2 node H2.boot input: `1 − m_B = O(δ⁴)` (source l.5376)

For the transverse cutoff `B = transCut δ` and a probability density `F₀ ≤ M` supported in the phase ball of radius `R`,
the omitted mass `1 − ∫ B F₀` is at most `M q ((4δ)² (2R)^{d-2})²`: two position and two velocity components are `≤ 2δ`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open KineticRiesz.Impl.LaneA.LemEst

variable {d q : ℕ}

/-- Phase volume of `{‖z‖ ≤ R, ∃ k, |x^{(k)}|, |v^{(k)}| ≤ ε}`. -/
theorem volume_phase_slabs_le (hq : 2 * q ≤ d) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    volume {z : Phase d | ‖z‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k z.1‖ ≤ ε ∧ ‖pvec hq k z.2‖ ≤ ε} ≤
      q * ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) ^ 2 := by
  set S : Fin q → Set (Pos d) := fun k => {v : Pos d | ‖v‖ ≤ R ∧ ‖pvec hq k v‖ ≤ ε} with hS
  have hsub : {z : Phase d | ‖z‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k z.1‖ ≤ ε ∧ ‖pvec hq k z.2‖ ≤ ε} ⊆
      ⋃ k : Fin q, S k ×ˢ S k := by
    rintro z ⟨hz, k, h1, h2⟩
    exact mem_iUnion.2 ⟨k, ⟨(norm_fst_le z).trans hz, h1⟩, ⟨(norm_snd_le z).trans hz, h2⟩⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ k : Fin q, volume (S k ×ˢ S k)
      ≤ ∑ _k : Fin q, ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Measure.volume_eq_prod, Measure.prod_prod, sq]
        exact mul_le_mul' (volume_plane_slab_le hq k hR hε) (volume_plane_slab_le hq k hR hε)
    _ = q * ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- H2.boot input (l.5376, "`1 − m_B = O(δ⁴)`"). -/
theorem one_sub_cutMass_le (hq : 2 * q ≤ d) {F₀ : Phase d → ℝ} {R M δ : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hF0 : ∀ z, 0 ≤ F₀ z) (hM : ∀ z, F₀ z ≤ M) (hsupp : ∀ z, F₀ z ≠ 0 → ‖z‖ ≤ R)
    (hFi : Integrable F₀) (hint : ∫ z, F₀ z = 1) :
    1 - ∫ z, transCut q hq δ z * F₀ z ≤ M * (q * ((2 * (2 * δ)) ^ 2 * (2 * R) ^ (d - 2)) ^ 2) := by
  set C : Set (Phase d) := {z : Phase d | ‖z‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k z.1‖ ≤ 2 * δ ∧ ‖pvec hq k z.2‖ ≤ 2 * δ}
    with hCdef
  have hCc : IsClosed C := by
    have : C = {z : Phase d | ‖z‖ ≤ R} ∩ ⋃ k : Fin q,
        ({z : Phase d | ‖pvec hq k z.1‖ ≤ 2 * δ} ∩ {z : Phase d | ‖pvec hq k z.2‖ ≤ 2 * δ}) := by
      ext z; simp [hCdef]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iUnion_of_finite fun k =>
      (isClosed_le ((continuous_pvec hq k).comp continuous_fst).norm continuous_const).inter
        (isClosed_le ((continuous_pvec hq k).comp continuous_snd).norm continuous_const))
  have hvol := volume_phase_slabs_le hq hR (by linarith : (0 : ℝ) ≤ 2 * δ)
  have hCv : volume C ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hvol
  have hreal : volume.real C ≤ q * ((2 * (2 * δ)) ^ 2 * (2 * R) ^ (d - 2)) ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hvol.trans_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]
  have hBi : Integrable (fun z => transCut q hq δ z * F₀ z) := by
    refine hFi.bdd_mul (c := 1) ((contDiff_transCut hq δ).continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (transCut_nonneg hq δ z)]; exact transCut_le_one hq δ z
  have hIi : Integrable (C.indicator fun _ => M) :=
    (integrable_indicator_iff hCc.measurableSet).2 (integrableOn_const hCv)
  have e : 1 - ∫ z, transCut q hq δ z * F₀ z = ∫ z, (1 - transCut q hq δ z) * F₀ z := by
    have h' : ∫ z, (1 - transCut q hq δ z) * F₀ z = (∫ z, F₀ z) - ∫ z, transCut q hq δ z * F₀ z := by
      rw [show (fun z => (1 - transCut q hq δ z) * F₀ z) = fun z => F₀ z - transCut q hq δ z * F₀ z from
        funext fun z => by ring]
      exact integral_sub hFi hBi
    rw [h', hint]
  rw [e]
  have hM0 : 0 ≤ M := (hF0 0).trans (hM 0)
  calc ∫ z, (1 - transCut q hq δ z) * F₀ z ≤ ∫ z, C.indicator (fun _ => M) z := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
          mul_nonneg (by linarith [transCut_le_one hq δ z]) (hF0 z)) hIi
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ C
        · rw [indicator_of_mem hz]
          calc (1 - transCut q hq δ z) * F₀ z ≤ 1 * M :=
                mul_le_mul (by linarith [transCut_nonneg hq δ z]) (hM z) (hF0 z) zero_le_one
            _ = M := one_mul M
        · rw [indicator_of_notMem hz]
          show (1 - transCut q hq δ z) * F₀ z ≤ 0
          by_cases h1 : 1 - transCut q hq δ z = 0
          · rw [h1, zero_mul]
          · by_cases h2 : F₀ z = 0
            · rw [h2, mul_zero]
            · exact absurd ⟨hsupp z h2, exists_plane_small hq hδ h1⟩ hz
    _ = M * volume.real C := by rw [integral_indicator_const _ hCc.measurableSet, smul_eq_mul, mul_comm]
    _ ≤ M * (q * ((2 * (2 * δ)) ^ 2 * (2 * R) ^ (d - 2)) ^ 2) := mul_le_mul_of_nonneg_left hreal hM0

end KineticRiesz.Impl.LaneE.C4
