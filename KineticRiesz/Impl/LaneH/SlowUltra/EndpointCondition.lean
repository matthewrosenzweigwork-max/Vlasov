module
public import KineticRiesz.Impl.LaneH.SlowUltra.Conditioning
public import KineticRiesz.LaneE.ProdLaw
public import KineticRiesz.Impl.LaneH.SlowUltra.MixProduct
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ENNReal NNReal
variable {d : ℕ}

def everyLabel (N : ℕ) (K : Set (Phase d)) : Set (Config d N) :=
  {Z | ∀ i : Fin N, Z i ∈ K}

theorem measurable_everyLabel {K : Set (Phase d)} (hK : MeasurableSet K) (N : ℕ) :
    MeasurableSet (everyLabel N K) := by
  unfold everyLabel
  rw [show ({Z : Config d N | ∀ i, Z i ∈ K}) = ⋂ i : Fin N, (fun Z : Config d N => Z i) ⁻¹' K from
    by ext; simp]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hK

theorem prodLaw_miss_everyLabel {f : Phase d → ℝ} (hf : IsProbDensity f)
    {K : Set (Phase d)} (hK : MeasurableSet K) (h₀ : ∀ z ∉ K, f z = 0) (N : ℕ) :
    prodLaw f N (everyLabel N K)ᶜ = 0 := by
  have hq : densMeas f Kᶜ = 0 := by
    rw [densMeas,withDensity_apply _ hK.compl]
    refine setLIntegral_eq_zero hK.compl (fun z hz => ?_)
    simp [h₀ z hz]
  rw [show (everyLabel N K)ᶜ = ⋃ i : Fin N, (fun Z : Config d N => Z i) ⁻¹' Kᶜ from by
    ext Z; simp [everyLabel]]
  apply measure_iUnion_null
  intro i
  rw [← Measure.map_apply (measurable_pi_apply i) hK.compl]
  rw [prodLaw_eval N i hf]
  exact hq

/-- Fixed-center support conditioning is one event for both endpoints on the
same central configuration, not two independently sampled endpoint laws. -/
theorem joint_endpoint_condition {P : (N : ℕ) → Measure (Config d N)}
    (YMinus YPlus : (N : ℕ) → Config d N → Config d N)
    (hYMinus : ∀ N, Measurable (YMinus N)) (hYPlus : ∀ N, Measurable (YPlus N))
    {gMinus gPlus : Phase d → ℝ} (hgMinus : IsProbDensity gMinus) (hgPlus : IsProbDensity gPlus)
    {KMinus KPlus : Set (Phase d)} (hKMinus : MeasurableSet KMinus) (hKPlus : MeasurableSet KPlus)
    (h0Minus : ∀ z ∉ KMinus, gMinus z = 0) (h0Plus : ∀ z ∉ KPlus, gPlus z = 0)
    (hcMinus : ContiguousTo (fun N => (P N).map (YMinus N)) (prodLaw gMinus))
    (hcPlus : ContiguousTo (fun N => (P N).map (YPlus N)) (prodLaw gPlus)) :
    Tendsto (fun N => P N ((YMinus N ⁻¹' everyLabel N KMinus) ∩ (YPlus N ⁻¹' everyLabel N KPlus))ᶜ)
      atTop (𝓝 0) := by
  have hAMinus (N : ℕ) := (measurable_everyLabel hKMinus N).compl
  have hAPlus (N : ℕ) := (measurable_everyLabel hKPlus N).compl
  have hTMinus := hcMinus (fun N => (everyLabel N KMinus)ᶜ) hAMinus
    (by simpa only [prodLaw_miss_everyLabel hgMinus hKMinus h0Minus] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0)))
  have hTPlus := hcPlus (fun N => (everyLabel N KPlus)ᶜ) hAPlus
    (by simpa only [prodLaw_miss_everyLabel hgPlus hKPlus h0Plus] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0)))
  simp_rw [Measure.map_apply (hYMinus _) (hAMinus _)] at hTMinus
  simp_rw [Measure.map_apply (hYPlus _) (hAPlus _)] at hTPlus
  have hh := hTMinus.add hTPlus
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) ?_
  intro N
  dsimp only
  rw [compl_inter,← preimage_compl,← preimage_compl]
  exact measure_union_le _ _

end KineticRiesz.Impl.LaneH.SlowUltra
