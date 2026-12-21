module

public import KineticRiesz.Impl.LaneG.FailEntCentral
public import KineticRiesz.Impl.LaneG.FailEntPair

/-!
# th:failure (iv), node Fiv2 (part d2b): Lebesgue bound for one pair (lane F)

Source: sec:jointentropy, l.6434-6440 (bounded factors per group, relative position at scale
`N^{-1/s}`); the pair is centre/boost `u = (C, P)` plus the antisymmetric central phase
`(z, -z)` (G's staged `PairOrbit.pair_antisymm`: the centre of mass stays at the origin).

`pairGrp_le`: if `cp ≤ c₁ · volume` on `U`, `θ`-a.e. internal phase `X` has `W X 0 = X` and
`X 1 = -X 0`, and `X 0` has, after rescaling positions by `L`, a density `ρ₀ ≤ M` vanishing off
`K₀` (the form delivered by I1-pos with `L = N^{1/s}`), then the law of one group's central phase
`grpPhase W` is at most `c₁ M L^d / 2^{2d} · volume` on an explicit carrier.

Proof-internal helper for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Fiv2d2b: per-pair Lebesgue bound for the central phase of one group. -/
theorem pairGrp_le {cp : Measure (Pos d × Pos d)} [IsFiniteMeasure cp] {θ : Measure (Config d 2)}
    [IsFiniteMeasure θ] {W : Config d 2 → ℝ → Config d 2} {U K₀ : Set (Phase d)}
    (hU : MeasurableSet U) (hK₀ : MeasurableSet K₀) {c₁ M L : ℝ} (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M)
    (hL : 0 < L) (hcp : ∀ A, MeasurableSet A → cp A ≤ ENNReal.ofReal c₁ * volume (A ∩ U))
    (hW : ∀ᵐ X ∂θ, W X 0 = X ∧ X 1 = -X 0) {ρ₀ : Phase d → ℝ} (hρM : ∀ z, ρ₀ z ≤ M)
    (hρK : ∀ z ∉ K₀, ρ₀ z = 0)
    (hθ : θ.map (fun X => (L • (X 0).1, (X 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)) :
    ∀ A, MeasurableSet A → (cp.prod θ).map (grpPhase W) A ≤
      ENNReal.ofReal (c₁ * (M * L ^ d) / 2 ^ (2 * d)) *
        volume (A ∩ MeasurableEquiv.finTwoArrow ⁻¹' (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K₀)))) := by
  intro A hA
  set θ₀ := θ.map (fun X : Config d 2 => X 0) with hθ₀def
  have hθ₀ : θ₀.map (smulFst L) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
    rw [hθ₀def, Measure.map_map (g := smulFst L) (f := fun X : Config d 2 => X 0)
      (measurable_smulFst L) (measurable_pi_apply 0)]
    exact hθ
  have hβ := le_of_map_smulFst_eq hL hM hK₀ hρM hρK hθ₀
  have hpair := prod_map_pm_le cp θ₀ hU (measurable_smulFst L hK₀) hc₁
    (mul_nonneg hM (pow_nonneg hL.le d)) hcp hβ
  set e := (MeasurableEquiv.finTwoArrow : (Fin 2 → Phase d) ≃ᵐ Phase d × Phase d)
  have hprod : cp.prod θ₀ = (cp.prod θ).map (Prod.map id fun X : Config d 2 => X 0) := by
    rw [hθ₀def, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id]
  have hae : grpPhase W =ᵐ[cp.prod θ]
      (e.symm ∘ pmMap) ∘ Prod.map id fun X : Config d 2 => X 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hW] with ω hω
    obtain ⟨h1, h2⟩ := hω
    funext a
    fin_cases a
    · refine Prod.ext ?_ ?_ <;> simp [grpPhase, pmMap, e, h1]
    · refine Prod.ext ?_ ?_ <;> simp [grpPhase, pmMap, e, h1, h2, sub_eq_add_neg]
  have hcongr : (cp.prod θ).map (grpPhase W) = ((cp.prod θ₀).map pmMap).map e.symm := by
    have hpr : Measurable (Prod.map id fun X : Config d 2 => X 0 : Phase d × Config d 2 → _) :=
      measurable_id.prodMap (measurable_pi_apply 0)
    rw [Measure.map_congr hae, hprod,
      Measure.map_map (g := pmMap) (f := Prod.map id fun X : Config d 2 => X 0) measurable_pmMap hpr,
      Measure.map_map (g := e.symm) (f := pmMap ∘ Prod.map id fun X : Config d 2 => X 0)
        e.symm.measurable (measurable_pmMap.comp hpr)]
    rfl
  have hS : MeasurableSet (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K₀)) : Set (Phase d × Phase d)) :=
    measurable_pmInv (hU.prod (measurable_smulFst L hK₀))
  rw [hcongr, Measure.map_apply e.symm.measurable hA]
  refine (hpair _ (e.symm.measurable hA)).trans (le_of_eq ?_)
  congr 1
  have hset : e.symm ⁻¹' A ∩ pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K₀)) =
      e.symm ⁻¹' (A ∩ e ⁻¹' (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K₀)))) := by
    ext p; simp
  rw [hset, ((MeasureTheory.volume_preserving_finTwoArrow (Phase d)).symm _).measure_preimage
    (hA.inter (e.measurable hS)).nullMeasurableSet]

end KineticRiesz.Impl.LaneG.FailEnt
