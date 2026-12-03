import Mathlib
import TerminalFieldCoulomb.Recovery.ClipTransfer

/-!
# Measurability of the no-clip good event (A44(a); nodes `rec_noclip`, `rec_original_transfer`)

Source the corresponding source passage, the corresponding source passage: the good event `G = {T < τ'} ∩ {no clip on [0, T]}` of the auxiliary
path. `rec_transfer_generic_ord` needs `MeasurableSet G`. The no-clip condition quantifies over
the uncountable `[0, T]`; by continuity of the auxiliary path before its lifetime it reduces to a
countable dense set of times.

* `exists_countable_dense_Icc`: a countable `D ⊆ [0, T]` with `[0, T] ⊆ closure D`.
* `continuous_clipArg`: the unclipped argument `‖(K_a * μ^x)(xᵢ) − E(s, xᵢ)‖` is jointly continuous.
* `noClipOn_iff_countable`: on a path continuous on `[0, T]`, `NoClipOn` holds iff it holds at the
  times of `D`.
* `measurableSet_noClip_good`: `{ω' | T < τ'(ω') ∧ NoClipOn (Y'(·, ω')) T}` is measurable when
  `{T < τ'}` is measurable, every `Y'(s, ·)` is measurable, and `s ↦ Y'(s, ω')` is continuous on
  `[0, T]` wherever `T < τ'(ω')`.
-/

namespace TerminalFieldCoulomb.Recovery

open Set MeasureTheory Function Topology
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy

theorem exists_countable_dense_Icc (T : ℝ) :
    ∃ D : Set ℝ, D ⊆ Icc 0 T ∧ D.Countable ∧ Icc 0 T ⊆ closure D :=
  (TopologicalSpace.IsSeparable.of_separableSpace (Icc (0 : ℝ) T)).exists_countable_dense_subset

variable {ψ : Space → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {N : ℕ}

theorem continuous_clipArg (hψ : IsRadialMollifier ψ) (ha : 0 < a) (hE : Continuous (uncurry E))
    (i : Fin N) :
    Continuous fun p : ℝ × PS N =>
      ‖empSmoothField ψ a N p.2.1 (p.2.1 i) - E p.1 (p.2.1 i)‖ := by
  have h1 : Continuous fun p : ℝ × PS N => empSmoothField ψ a N p.2.1 (p.2.1 i) :=
    (continuous_apply i).comp
      ((contDiff_empSmoothField hψ ha (n := 0) N).continuous.comp
        (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun p : ℝ × PS N => E p.1 (p.2.1 i) :=
    hE.comp (continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  exact continuous_norm.comp (h1.sub h2)

/-- **No clipping on `[0, T]` reduces to a countable dense set of times** for a path continuous on
`[0, T]` (`b` and `E` continuous). -/
theorem noClipOn_iff_countable (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hE : Continuous (uncurry E)) (hb : Continuous b) {T : ℝ} {D : Set ℝ} (hD : D ⊆ Icc 0 T)
    (hDc : Icc 0 T ⊆ closure D) {y : ℝ → PS N} (hy : ContinuousOn y (Icc 0 T)) :
    NoClipOn ψ a b E N y T ↔
      ∀ s ∈ D, ∀ i, ‖empSmoothField ψ a N (y s).1 ((y s).1 i) - E s ((y s).1 i)‖ ≤ b s := by
  constructor
  · intro h s hs i
    exact h s (hD hs) i
  · intro h s hs i
    have hc := continuous_clipArg hψ ha hE i
    have hf : ContinuousOn (fun s => ‖empSmoothField ψ a N (y s).1 ((y s).1 i) -
        E s ((y s).1 i)‖) (Icc 0 T) := by
      have := hc.comp_continuousOn (continuousOn_id.prodMk hy)
      exact this
    exact ContinuousWithinAt.closure_le (hDc hs) ((hf s hs).mono hD) hb.continuousWithinAt
      fun s' hs' => h s' hs' i

/-- **`G = {T < τ'} ∩ {no clip on [0, T]}` is measurable** (A44(a)). -/
theorem measurableSet_noClip_good (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hE : Continuous (uncurry E)) (hb : Continuous b) {T : ℝ} {Ω' : Type*} [MeasurableSpace Ω']
    {τ' : Ω' → WithTop ℝ} (hτ : MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω'})
    {Y' : ℝ → Ω' → PS N} (hYm : ∀ s, Measurable (Y' s))
    (hYc : ∀ ω', (T : WithTop ℝ) < τ' ω' → ContinuousOn (fun s => Y' s ω') (Icc 0 T)) :
    MeasurableSet {ω' | (T : WithTop ℝ) < τ' ω' ∧ NoClipOn ψ a b E N (fun s => Y' s ω') T} := by
  obtain ⟨D, hD, hDc, hDcl⟩ := exists_countable_dense_Icc T
  have e : {ω' | (T : WithTop ℝ) < τ' ω' ∧ NoClipOn ψ a b E N (fun s => Y' s ω') T} =
      {ω' | (T : WithTop ℝ) < τ' ω'} ∩ ⋂ s ∈ D, ⋂ i : Fin N,
        {ω' | ‖empSmoothField ψ a N (Y' s ω').1 ((Y' s ω').1 i) - E s ((Y' s ω').1 i)‖ ≤ b s} := by
    ext ω'
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      simp only [mem_iInter]
      intro s hs i
      exact h2 s (hD hs) i
    · rintro ⟨h1, h2⟩
      simp only [mem_iInter] at h2
      exact ⟨h1, (noClipOn_iff_countable hψ ha hE hb hD hDcl (hYc ω' h1)).2 fun s hs i =>
        h2 s hs i⟩
  rw [e]
  refine hτ.inter (MeasurableSet.biInter hDc fun s _ => MeasurableSet.iInter fun i => ?_)
  have hc0 := continuous_clipArg hψ ha hE i
  have hc : Continuous fun y : PS N => ‖empSmoothField ψ a N y.1 (y.1 i) - E s (y.1 i)‖ := by
    have := hc0.comp (continuous_const.prodMk continuous_id : Continuous fun y : PS N => (s, y))
    exact this
  have hm : Measurable fun ω' =>
      ‖empSmoothField ψ a N (Y' s ω').1 ((Y' s ω').1 i) - E s ((Y' s ω').1 i)‖ :=
    hc.measurable.comp (hYm s)
  exact measurableSet_le hm measurable_const

end TerminalFieldCoulomb.Recovery
