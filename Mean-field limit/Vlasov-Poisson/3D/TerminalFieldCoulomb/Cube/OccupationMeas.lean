import Mathlib
import TerminalFieldCoulomb.Cube.OccupationNet
import TerminalFieldCoulomb.Cube.OccupationTransition
import TerminalFieldCoulomb.Hierarchy.JLimitPresGrad
import TerminalFieldCoulomb.Prescribed.PresFlowJoint

/-!
# Occupation after propagation: measurability (item (e), the corresponding source passage, "all events are measurable")

* `occU_continuous_joint`: `(s, z) ↦ occU P' B' ν E s t θ a y z` is continuous on `ℝ × Phase1`
  (`continuous_presFlow_joint`, dominated convergence, with the measurable path version of the a.s.
  continuous Brownian motion `B'`).  Hence it is jointly measurable.
* `occU_self`: `occU … s s … z = θ_a(y - z.1)` (the case `s = t`, `A_{s,s} = θ_a * μ_s`).
* `occ_exists_measurable_mod`: for `Y` adapted-measurable with a.s. continuous paths on `[0,T]`
  there is a jointly measurable `Ỹ` (on `ℝ × Ω`) with `Ỹ s ω = Y s ω` for all `s ∈ [0,T]`, a.e. `ω`.
* `occ_exceptional_measure_le_ae`: the Fubini/Markov bound of `occ_exceptional_measure_le`, for a bad
  set that is only a.e. (in `ω`, uniformly over `s ∈ [0,t]`) equal to a jointly measurable one.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey

/-- Joint continuity of `(s, z) ↦ P_{s,t} φ (z)` for bounded continuous `φ`. -/
theorem occ_presTransition_continuous_joint {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') (ν : ℝ)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ}
    (hφb : ∀ z, |φ z| ≤ A) (t : ℝ) :
    Continuous fun p : ℝ × Phase => presTransition P' B' ν E p.1 t φ p.2 := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P') hB.1 hB.ae_continuous ν
  have e : (fun p : ℝ × Phase => presTransition P' B' ν E p.1 t φ p.2) =
      fun p => ∫ ω, φ (presFlow E (gp ω) p.1 p.2 t) ∂P' := by
    funext p
    rw [presTransition_eq_gp hgpe]
  rw [e]
  refine continuous_of_dominated (bound := fun _ => A) (fun p => ?_)
    (fun p => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _)
    (integrable_const _) (Eventually.of_forall fun ω => ?_)
  · exact ((hφ.comp (continuous_presFlow_path hE _ t _)).measurable.comp
      hgp).aestronglyMeasurable
  · exact hφ.comp (continuous_presFlow_joint hE (gp ω).continuous t)

/-- **Joint continuity of `occU` in `(s, z)`** (for a fixed centre `y`). -/
theorem occU_continuous_joint {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') (ν : ℝ)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {θ : Space → ℝ} (hθ : IsRadialMollifier θ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (y : Space) :
    Continuous fun p : ℝ × Phase1 => occU P' B' ν E p.1 t θ a y p.2 := by
  obtain ⟨M, hM⟩ := hθ.exists_bound_mollScale ha
  have hc : Continuous fun w : Phase => mollScale θ a (y - w.pos) :=
    (hθ.continuous_mollScale a).comp (continuous_const.sub continuous_pos)
  have h := occ_presTransition_continuous_joint P' B' hB ν hE hc
    (A := M) (fun w => by rw [← Real.norm_eq_abs]; exact hM _) t
  have hq : Continuous fun p : ℝ × Phase1 => ((p.1, (WithLp.toLp 2 p.2 : Phase)) : ℝ × Phase) :=
    continuous_fst.prodMk ((WithLp.prod_continuous_toLp 2 Space Space).comp continuous_snd)
  have := h.comp hq
  unfold occU
  exact this

theorem occU_measurable_joint {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') (ν : ℝ)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {θ : Space → ℝ} (hθ : IsRadialMollifier θ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (y : Space) :
    Measurable fun p : ℝ × Phase1 => occU P' B' ν E p.1 t θ a y p.2 :=
  (occU_continuous_joint P' B' hB ν hE hθ ha t y).measurable

/-- **`A_{s,s}`**: `P_{s,s}[θ_a(y - ·)](z) = θ_a(y - z.1)`. -/
theorem occU_self {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') (ν : ℝ) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) (s : ℝ) (θ : Space → ℝ) (a : ℝ) (y : Space) (z : Phase1) :
    occU P' B' ν E s s θ a y z = mollScale θ a (y - z.1) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P') hB.1 hB.ae_continuous ν
  unfold occU
  rw [presTransition_eq_gp hgpe]
  have : ∀ ω, presFlow E (gp ω) s (WithLp.toLp 2 z) s = WithLp.toLp 2 z := fun ω =>
    presFlow_self hE (gp ω).continuous s _
  simp only [this]
  simp [Phase.pos]

/-- **Measurable modification** of a process with a.s. continuous paths on `[0,T]`. -/
theorem occ_exists_measurable_mod {Ω β : Type*} [MeasurableSpace Ω] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β] (P : Measure Ω)
    {Y : ℝ → Ω → β} (hY : ∀ s, Measurable (Y s)) {T : ℝ}
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Icc 0 T)) (hT : 0 ≤ T) :
    ∃ Yt : ℝ → Ω → β, Measurable (fun p : ℝ × Ω => Yt p.1 p.2) ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T, Yt s ω = Y s ω := by
  classical
  set S := toMeasurable P {ω | ¬ ContinuousOn (fun s => Y s ω) (Icc 0 T)} with hSdef
  have hS0 : P S = 0 := by rw [measure_toMeasurable]; exact hc
  have hG : MeasurableSet Sᶜ := (measurableSet_toMeasurable _ _).compl
  have hcl : ∀ s : ℝ, max 0 (min s T) ∈ Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hclc : Continuous fun s : ℝ => max 0 (min s T) :=
    continuous_const.max (continuous_id.min continuous_const)
  let u : ℝ → Ω → β := fun s => Sᶜ.indicator (Y (max 0 (min s T)))
  have hu : Measurable (uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) (fun s => ?_)
    · by_cases hω : ω ∈ Sᶜ
      · have hco : ContinuousOn (fun s => Y s ω) (Icc 0 T) := by
          by_contra hne; exact hω (subset_toMeasurable _ _ hne)
        simp only [u, indicator_of_mem hω]
        exact hco.comp_continuous hclc hcl
      · simp only [u, indicator_of_notMem hω]; exact continuous_const
    · exact (hY _).indicator hG
  refine ⟨u, hu, ?_⟩
  have : ∀ᵐ ω ∂P, ω ∈ Sᶜ := by rw [ae_iff]; simpa using hS0
  filter_upwards [this] with ω hω s hs
  simp only [u, indicator_of_mem hω]
  have : max 0 (min s T) = s := by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  rw [this]

/-- **Exceptional-time bound for an a.e.-modified bad set** (the corresponding source passage--the corresponding source passage). -/
theorem occ_exceptional_measure_le_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {bad bad' : ℝ → Ω → Prop} (hm : MeasurableSet {p : ℝ × Ω | bad' p.1 p.2}) {t : ℝ} (ht : 0 ≤ t)
    (hae : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) t, (bad s ω ↔ bad' s ω)) {ε : ℝ≥0∞}
    (hP : ∀ s ∈ Icc (0 : ℝ) t, P {ω | bad s ω} ≤ ε) (η : ℝ≥0∞) :
    η * P {ω | η < volume {s ∈ Icc (0 : ℝ) t | bad s ω}} ≤ ENNReal.ofReal t * ε := by
  have hP' : ∀ s ∈ Icc (0 : ℝ) t, P {ω | bad' s ω} ≤ ε := by
    intro s hs
    refine le_trans (le_of_eq (measure_congr ?_)) (hP s hs)
    filter_upwards [hae] with ω hω
    exact propext (hω s hs).symm |> fun h => by simp [h]
  have h1 := occ_exceptional_measure_le P hm ht hP' η
  have h2 : {ω | η < volume {s ∈ Icc (0 : ℝ) t | bad s ω}} =ᵐ[P]
      {ω | η < volume {s ∈ Icc (0 : ℝ) t | bad' s ω}} := by
    filter_upwards [hae] with ω hω
    have : {s ∈ Icc (0 : ℝ) t | bad s ω} = {s ∈ Icc (0 : ℝ) t | bad' s ω} := by
      ext s
      constructor
      · rintro ⟨hs, h⟩; exact ⟨hs, (hω s hs).1 h⟩
      · rintro ⟨hs, h⟩; exact ⟨hs, (hω s hs).2 h⟩
    simp only [eq_iff_iff]
    rw [this]
  rw [measure_congr h2]
  exact h1

end TerminalFieldCoulomb.Cube
