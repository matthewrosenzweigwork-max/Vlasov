module

public import KineticRiesz.Impl.LaneE.X5dStab
public import KineticRiesz.Impl.LaneE.X5dDensP
public import KineticRiesz.Impl.LaneA.Liouville
public import KineticRiesz.Frozen.Shared.IsProbDensity

/-!
# th:main approximation chain, X5c.1: a-priori quantities of a characteristic solution

Source l.9336-9340, l.8756-8763 and l.9400-9407 (the quantities `P` and `B` of the bootstrap).

* `pushDensity_congr_ae`, `isRieszCharSol_congr_ae`: the class depends on the datum only up to a.e.
  equality (so the rough flow of `f₀` is one of its lower semicontinuous representative).
* `isRieszCharSol_mono`: restriction to a shorter horizon.
* `mass_eq_one`: a probability density has unit mass.
* `snd_sub_le`: velocity increments are at most `B · (time)` for a field bounded by `B`.
* `map_fst_le_densP`: eq:densityP along a solution with a Lipschitz, bounded field: if the velocity
  increments are at most `P`, the spatial density of `F` with `F ≤ c g` is at most `densPConst g c P`.
* `lipschitzWith_of_unit`: a unit-scale Lipschitz bound plus a sup bound give a global one.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

theorem pushDensity_congr_ae {f g : Phase d → ℝ} (h : f =ᵐ[volume] g)
    (Φ : ℝ → Phase d → Phase d) (t : ℝ) : pushDensity f Φ t = pushDensity g Φ t := by
  unfold pushDensity
  congr 1
  exact withDensity_congr_ae (h.mono fun z hz => by simp only [hz])

theorem isRieszCharSol_congr_ae {s : ℝ} {f g : Phase d → ℝ} {T : ℝ}
    {Φ : ℝ → Phase d → Phase d} (h : f =ᵐ[volume] g) (hf : IsRieszCharSol s f T Φ) :
    IsRieszCharSol s g T Φ := by
  have hp : ∀ t, pushDensity f Φ t = pushDensity g Φ t := fun t => pushDensity_congr_ae h Φ t
  refine ⟨hf.flow_continuous, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x; rw [← hp]; exact hf.force_integrable t ht x
  · intro z t ht; simp only [← hp]; exact hf.field_integrable z t ht
  · intro z t ht; simp only [← hp]; exact hf.flow_eq z t ht
  · obtain ⟨R, hR⟩ := hf.density_bound
    exact ⟨R, fun t ht => by rw [← hp]; exact hR t ht⟩
  · intro hs
    obtain ⟨L, hL⟩ := hf.lip_force hs
    exact ⟨L, fun t ht => by rw [← hp]; exact hL t ht⟩

theorem isRieszCharSol_mono {s : ℝ} {f : Phase d → ℝ} {T T' : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsRieszCharSol s f T Φ) (hT : T' ≤ T) : IsRieszCharSol s f T' Φ := by
  have hsub : ∀ t ∈ Icc (0 : ℝ) T', t ∈ Icc (0 : ℝ) T := fun t ht => ⟨ht.1, ht.2.trans hT⟩
  refine ⟨hf.flow_continuous.mono (prod_mono (Icc_subset_Icc_right hT) subset_rfl), ?_, ?_, ?_,
    ?_, ?_⟩
  · intro t ht x; exact hf.force_integrable t (hsub t ht) x
  · intro z t ht; exact hf.field_integrable z t (hsub t ht)
  · intro z t ht; exact hf.flow_eq z t (hsub t ht)
  · obtain ⟨R, hR⟩ := hf.density_bound
    exact ⟨R, fun t ht => hR t (hsub t ht)⟩
  · intro hs
    obtain ⟨L, hL⟩ := hf.lip_force hs
    exact ⟨L, fun t ht => hL t (hsub t ht)⟩

theorem mass_eq_one {f : Phase d → ℝ} (hf : IsProbDensity f) :
    (volume.withDensity fun z => ENNReal.ofReal (f z)) univ = 1 := by
  obtain ⟨h0, hi, h1⟩ := hf
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]

theorem mass_le_one {f : Phase d → ℝ} (hf : IsProbDensity f) :
    (volume.withDensity fun z => ENNReal.ofReal (f z)) univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
  rw [mass_eq_one hf, ENNReal.coe_one]

theorem snd_sub_le {s : ℝ} {f : Phase d → ℝ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s f T Φ) {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszField s ((pushDensity f Φ t).map Prod.fst) x‖ ≤ B)
    (z : Phase d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖(Φ b z).2 - (Φ a z).2‖ ≤ B * (b - a) :=
  KineticRiesz.Impl.IntFlow.vel_sub h.field_integrable h.flow_eq hB z ha hab hb

theorem snd_sub_self_le {s : ℝ} {f : Phase d → ℝ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s f T Φ) {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszField s ((pushDensity f Φ t).map Prod.fst) x‖ ≤ B)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(Φ t z).2 - z.2‖ ≤ B * t := by
  have := snd_sub_le h hB z le_rfl ht.1 ht.2
  rwa [KineticRiesz.Impl.IntFlow.flow_zero h.field_integrable h.flow_eq z (ht.1.trans ht.2),
    sub_zero] at this

/-- eq:densityP along a solution with a Lipschitz, bounded field (X5c.1). -/
theorem map_fst_le_densP {s : ℝ} {F : Phase d → ℝ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s F T Φ) {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F Φ t).map Prod.fst)))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszField s ((pushDensity F Φ t).map Prod.fst) x‖ ≤ B)
    {g : Phase d → ℝ} {c P : ℝ} (hc : 0 ≤ c)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hFm : Measurable F) (hFg : ∀ z, F z ≤ c * g z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hP : ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) :
    (pushDensity F Φ t).map Prod.fst ≤ (densPConst g c P : ℝ≥0∞) • volume := by
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h y
  obtain ⟨Ψ, -, hr, -⟩ := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hB hmeas
    h.field_integrable h.flow_eq t ht
  obtain ⟨-, -, -, hΨm, -⟩ :=
    LaneA.flow_inv_props hLip hB hmeas h.field_integrable h.flow_eq ht hr
  rw [LaneA.pushDensity_eq_withDensity_inv hLip hB hmeas h.field_integrable h.flow_eq ht hr hFm]
  refine map_fst_withDensity_inv_le_nnreal hc hS hFm hFg hΨm (fun y => ?_)
  have := hP (Ψ y)
  rw [hr y] at this
  rwa [norm_sub_rev]

/-- A unit-scale Lipschitz bound and a sup bound give a global Lipschitz bound. -/
theorem lipschitzWith_of_unit {E : Pos d → Pos d} {Λ B : ℝ≥0}
    (hu : ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 → ‖E x - E x'‖ ≤ Λ * ‖x - x'‖)
    (hB : ∀ x, ‖E x‖ ≤ B) : LipschitzWith (max Λ (2 * B)) E := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hm1 : (Λ : ℝ) ≤ ((max Λ (2 * B) : ℝ≥0) : ℝ) := by exact_mod_cast le_max_left _ _
  have hm2 : (2 * B : ℝ) ≤ ((max Λ (2 * B) : ℝ≥0) : ℝ) := by
    exact_mod_cast le_max_right Λ (2 * B)
  by_cases hx : ‖x - x'‖ ≤ 1
  · exact (hu x x' hx).trans (mul_le_mul_of_nonneg_right hm1 (norm_nonneg _))
  · push Not at hx
    calc ‖E x - E x'‖ ≤ ‖E x‖ + ‖E x'‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hB x, hB x']
      _ ≤ 2 * B * ‖x - x'‖ := by
          have : (0 : ℝ) ≤ 2 * B := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)

end KineticRiesz.Impl.LaneE.X5c
