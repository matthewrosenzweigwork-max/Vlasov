module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# th:main approximation chain, X5c.3 below Coulomb: inverse and volume preservation of a limit map

Source l.9386-9393. Generic statements on `Phase d` (no flow structure):
* `inv_limit`: if `φ` is continuous and is the uniform limit of bijections `φ_j` whose inverses `ψ_j` have a
  common modulus of continuity, then `φ` is a bijection, its inverse `ψ` is continuous, and `ψ_j → ψ`
  uniformly: `sup ‖φ - φ_j‖ ≤ a/2` gives `sup ‖ψ_j - ψ‖ ≤ ε` for a common modulus pair `(ε, a)`.
* `mp_of_unif_limit`: a homeomorphism `φ` (inverse `ψ`) such that `φ` and `ψ` are uniform limits of
  measure-preserving maps is measure preserving, and so is `ψ` (compact sets, `cthickening`, inner and
  outer regularity of Lebesgue measure).
* `map_withDensity_eq_inv`: then `(f dz) ∘ φ⁻¹ = (f ∘ ψ) dz`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- Two inverses with a common modulus are close when the maps are uniformly close. -/
theorem inv_close {φ φ' φ'' ψ' ψ'' : Phase d → Phase d}
    (hl' : Function.LeftInverse ψ' φ') (hr'' : Function.RightInverse ψ'' φ'')
    {a ε e : ℝ} (hmod : ∀ z z', ‖z - z'‖ ≤ a → ‖ψ' z - ψ' z'‖ ≤ ε) (he : 2 * e ≤ a)
    (h' : ∀ z, ‖φ z - φ' z‖ ≤ e) (h'' : ∀ z, ‖φ z - φ'' z‖ ≤ e) (z : Phase d) :
    ‖ψ' z - ψ'' z‖ ≤ ε := by
  set y := ψ'' z
  have hz : φ'' y = z := hr'' z
  have e1 : ψ' z - ψ'' z = ψ' (φ'' y) - ψ' (φ' y) := by rw [hz, hl' y]
  rw [e1]
  refine hmod _ _ ?_
  have e2 : φ'' y - φ' y = (φ y - φ' y) - (φ y - φ'' y) := by abel
  rw [e2]
  linarith [norm_sub_le (φ y - φ' y) (φ y - φ'' y), h' y, h'' y]

/-- X5c.3b: inverse of a uniform limit of bijections whose inverses have a common modulus. -/
theorem inv_limit {φ : Phase d → Phase d} (hφc : Continuous φ) {φj ψj : ℕ → Phase d → Phase d}
    {P : ℕ → Prop} (hP : ∀ᶠ j in atTop, P j)
    (hl : ∀ j, P j → Function.LeftInverse (ψj j) (φj j))
    (hr : ∀ j, P j → Function.RightInverse (ψj j) (φj j))
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ j, P j → ∀ z z', ‖z - z'‖ ≤ a →
      ‖ψj j z - ψj j z'‖ ≤ ε)
    (hconv : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ z, ‖φ z - φj j z‖ ≤ e) :
    ∃ ψ : Phase d → Phase d, Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧
      Continuous ψ ∧ ∀ ε a : ℝ, 0 < a →
        (∀ j, P j → ∀ z z', ‖z - z'‖ ≤ a → ‖ψj j z - ψj j z'‖ ≤ ε) → ∀ j, P j →
        (∀ z, ‖φ z - φj j z‖ ≤ a / 2) → ∀ z, ‖ψj j z - ψ z‖ ≤ ε := by
  -- eventual closeness of two inverses
  have hcl : ∀ ε : ℝ, 0 < ε → ∃ e : ℝ, 0 < e ∧ ∀ j k, P j → P k → (∀ z, ‖φ z - φj j z‖ ≤ e) →
      (∀ z, ‖φ z - φj k z‖ ≤ e) → ∀ z, ‖ψj j z - ψj k z‖ ≤ ε := by
    intro ε hε
    obtain ⟨a, ha, hm⟩ := hmod ε hε
    exact ⟨a / 2, half_pos ha, fun j k hj hk h1 h2 z =>
      inv_close (hl j hj) (hr k hk) (hm j hj) (by linarith) h1 h2 z⟩
  have hev : ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, P k ∧ ∀ z, ‖φ z - φj k z‖ ≤ e :=
    fun e he => hP.and (hconv e he)
  have hcauchy : ∀ z, CauchySeq fun k => ψj k z := by
    intro z
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨e, he, hce⟩ := hcl (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev e he)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have := hce n N (hN n hn).1 (hN N le_rfl).1 (hN n hn).2 (hN N le_rfl).2 z
    linarith
  set ψ : Phase d → Phase d := fun z => limUnder atTop fun k => ψj k z with hψ
  have hlim : ∀ z, Tendsto (fun k => ψj k z) atTop (𝓝 (ψ z)) := fun z => (hcauchy z).tendsto_limUnder
  -- quantitative convergence
  have hq : ∀ ε a : ℝ, 0 < a →
      (∀ j, P j → ∀ z z', ‖z - z'‖ ≤ a → ‖ψj j z - ψj j z'‖ ≤ ε) → ∀ j, P j →
      (∀ z, ‖φ z - φj j z‖ ≤ a / 2) → ∀ z, ‖ψj j z - ψ z‖ ≤ ε := by
    intro ε a ha hm j hj hjc z
    have ht : Tendsto (fun k => ‖ψj j z - ψj k z‖) atTop (𝓝 ‖ψj j z - ψ z‖) :=
      (tendsto_const_nhds.sub (hlim z)).norm
    exact le_of_tendsto ht ((hev (a / 2) (half_pos ha)).mono fun k hk =>
      inv_close (hl j hj) (hr k hk.1) (hm j hj) (by linarith) hjc hk.2 z)
  -- the modulus passes to the limit
  have hmodψ : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ z z', ‖z - z'‖ ≤ a → ‖ψ z - ψ z'‖ ≤ ε := by
    intro ε hε
    obtain ⟨a, ha, hm⟩ := hmod ε hε
    refine ⟨a, ha, fun z z' hzz => ?_⟩
    have ht : Tendsto (fun k => ‖ψj k z - ψj k z'‖) atTop (𝓝 ‖ψ z - ψ z'‖) :=
      ((hlim z).sub (hlim z')).norm
    exact le_of_tendsto ht (hP.mono fun k hk => hm k hk z z' hzz)
  have hψc : Continuous ψ := by
    refine (Metric.uniformContinuous_iff.2 fun ε hε => ?_).continuous
    obtain ⟨a, ha, hm⟩ := hmodψ (ε / 2) (half_pos hε)
    refine ⟨a, ha, fun {z z'} hzz => ?_⟩
    rw [dist_eq_norm] at hzz ⊢
    linarith [hm z z' hzz.le]
  refine ⟨ψ, fun y => ?_, fun z => ?_, hψc, hq⟩
  · -- `ψ (φ y) = y`
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨a, ha, hm⟩ := hmod ε hε
    rw [dist_eq_norm]
    have ht : Tendsto (fun k => ‖ψj k (φ y) - y‖) atTop (𝓝 ‖ψ (φ y) - y‖) :=
      ((hlim (φ y)).sub tendsto_const_nhds).norm
    refine le_of_tendsto ht ((hev a ha).mono fun k hk => ?_)
    have e1 : ψj k (φ y) - y = ψj k (φ y) - ψj k (φj k y) := by rw [hl k hk.1 y]
    rw [e1]
    exact hm k hk.1 _ _ (hk.2 y)
  · -- `φ (ψ z) = z`
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [dist_eq_norm]
    have ht : Tendsto (fun k => ‖φ (ψj k z) - z‖) atTop (𝓝 ‖φ (ψ z) - z‖) :=
      (((hφc.tendsto (ψ z)).comp (hlim z)).sub tendsto_const_nhds).norm
    refine le_of_tendsto ht ((hev ε hε).mono fun k hk => ?_)
    have e1 : φ (ψj k z) - z = φ (ψj k z) - φj k (ψj k z) := by rw [hr k hk.1 z]
    rw [e1]
    exact hk.2 _

/-- Preimages of compact sets under a uniform limit of measure-preserving maps. -/
theorem volume_preimage_compact_le {φ : Phase d → Phase d}
    (happ : ∀ e : ℝ, 0 < e → ∃ φ' : Phase d → Phase d, MeasurePreserving φ' volume volume ∧
      ∀ z, ‖φ z - φ' z‖ ≤ e) {K : Set (Phase d)} (hK : IsCompact K) :
    volume (φ ⁻¹' K) ≤ volume K := by
  have hb : ∀ e : ℝ, 0 < e → volume (φ ⁻¹' K) ≤ volume (cthickening e K) := by
    intro e he
    obtain ⟨φ', hmp, hφ'⟩ := happ e he
    calc volume (φ ⁻¹' K) ≤ volume (φ' ⁻¹' cthickening e K) := by
          refine measure_mono fun z hz => ?_
          refine mem_cthickening_of_dist_le (φ' z) (φ z) e K hz ?_
          rw [dist_eq_norm, norm_sub_rev]; exact hφ' z
      _ = volume (cthickening e K) :=
          hmp.measure_preimage isClosed_cthickening.measurableSet.nullMeasurableSet
  have ht : Tendsto (fun r => volume (cthickening r K)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (volume K)) :=
    (tendsto_measure_cthickening_of_isCompact hK).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun e (he : e ∈ Ioi (0 : ℝ)) => hb e he)

/-- From compact sets to all sets, for a continuous bijection. -/
theorem volume_preimage_le {φ ψ : Phase d → Phase d} (hφc : Continuous φ)
    (hl : Function.LeftInverse ψ φ)
    (hK : ∀ K : Set (Phase d), IsCompact K → volume (φ ⁻¹' K) ≤ volume K) (A : Set (Phase d)) :
    volume (φ ⁻¹' A) ≤ volume A := by
  have hopen : ∀ U : Set (Phase d), IsOpen U → volume (φ ⁻¹' U) ≤ volume U := by
    intro U hU
    rw [(hU.preimage hφc).measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKU => iSup_le fun hKc => ?_
    have e1 : φ ⁻¹' (φ '' K) = K := preimage_image_eq K hl.injective
    calc volume K = volume (φ ⁻¹' (φ '' K)) := by rw [e1]
      _ ≤ volume (φ '' K) := hK _ (hKc.image hφc)
      _ ≤ volume U := measure_mono (image_subset_iff.2 hKU)
  rw [Set.measure_eq_iInf_isOpen A]
  refine le_iInf₂ fun U hAU => le_iInf fun hU => ?_
  exact (measure_mono (preimage_mono hAU)).trans (hopen U hU)

/-- X5c.3b volume preservation of a limit homeomorphism. -/
theorem mp_of_unif_limit {φ ψ : Phase d → Phase d} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (hφ : ∀ e : ℝ, 0 < e → ∃ φ' : Phase d → Phase d, MeasurePreserving φ' volume volume ∧
      ∀ z, ‖φ z - φ' z‖ ≤ e)
    (hψ : ∀ e : ℝ, 0 < e → ∃ ψ' : Phase d → Phase d, MeasurePreserving ψ' volume volume ∧
      ∀ z, ‖ψ z - ψ' z‖ ≤ e) :
    MeasurePreserving φ volume volume ∧ MeasurePreserving ψ volume volume := by
  have h1 := volume_preimage_le hφc hl fun K hK => volume_preimage_compact_le hφ hK
  have h2 := volume_preimage_le hψc hr fun K hK => volume_preimage_compact_le hψ hK
  have hpre : ∀ A : Set (Phase d), ψ ⁻¹' (φ ⁻¹' A) = A := fun A => by
    ext z; simp only [mem_preimage, hr z]
  have hpre' : ∀ A : Set (Phase d), φ ⁻¹' (ψ ⁻¹' A) = A := fun A => by
    ext z; simp only [mem_preimage, hl z]
  refine ⟨⟨hφc.measurable, ?_⟩, ⟨hψc.measurable, ?_⟩⟩
  · ext A hA
    rw [Measure.map_apply hφc.measurable hA]
    refine le_antisymm (h1 A) ?_
    calc volume A = volume (ψ ⁻¹' (φ ⁻¹' A)) := by rw [hpre]
      _ ≤ volume (φ ⁻¹' A) := h2 _
  · ext A hA
    rw [Measure.map_apply hψc.measurable hA]
    refine le_antisymm (h2 A) ?_
    calc volume A = volume (φ ⁻¹' (ψ ⁻¹' A)) := by rw [hpre']
      _ ≤ volume (ψ ⁻¹' A) := h1 _

/-- The pushforward of `f dz` by a measure-preserving map with a measurable left inverse `ψ`
has density `f ∘ ψ`. -/
theorem map_withDensity_eq_inv {φ ψ : Phase d → Phase d} (hmp : MeasurePreserving φ volume volume)
    (hl : Function.LeftInverse ψ φ) (hψm : Measurable ψ) {f : Phase d → ℝ} (hfm : Measurable f) :
    (volume.withDensity fun z => ENNReal.ofReal (f z)).map φ =
      volume.withDensity fun z => ENNReal.ofReal (f (ψ z)) := by
  have hφm := hmp.measurable
  have hfm' : Measurable fun z => ENNReal.ofReal (f z) := ENNReal.measurable_ofReal.comp hfm
  ext A hA
  rw [Measure.map_apply hφm hA, withDensity_apply _ (hφm hA), withDensity_apply _ hA,
    ← lintegral_indicator (hφm hA), ← lintegral_indicator hA]
  have hg : Measurable (A.indicator fun z => ENNReal.ofReal (f (ψ z))) :=
    (hfm'.comp hψm).indicator hA
  rw [← hmp.lintegral_comp hg]
  congr 1; funext z
  by_cases hz : φ z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ φ ⁻¹' A from hz), hl z]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ φ ⁻¹' A from hz)]

end KineticRiesz.Impl.LaneE.X5c
