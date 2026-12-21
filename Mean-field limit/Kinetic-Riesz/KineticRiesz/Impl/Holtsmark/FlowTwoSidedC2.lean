module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.FlowDiff2M
public import KineticRiesz.Impl.Holtsmark.FlowJointC1

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowTwoSidedC2.lean, source sha256 f83dedb2d78626d7f4da65d472379dc9b9c7642003523397f4a4cc18662b9121.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: two-sided flows of a `C¹` field: existence, time reversal, and order-2 bounds in both
time directions

For `IsC1FieldM H D L` (global Lipschitz constant `L`):
* `IsC1FieldM.exists_flow`: the two-sided flow `IsFlowOf H T Y` exists (Picard forward and
  backward from every base point);
* `IsC1FieldM.reverse`, `IsC2DerivM.reverse`, `IsFlowOf.reverse`: the time-reversed field
  `r ↦ -H (T - r)` has the flow `(a, b) ↦ Y (T - a) (T - b)`;
* `IsC1FieldM.flow_c2_two_sided`: with `IsC2DerivM D D2 L2`, `Y s t` is `C²` and
  `‖D² Y s t z‖ ≤ L2 |t - s| exp (3 L |t - s|)` for all `s, t ∈ [0,T]` (either order).
All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B] [CompleteSpace B] {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}
  {D2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)} {L2 : ℝ}

/-- **Existence of the two-sided flow** of a globally Lipschitz continuous field. -/
theorem IsC1FieldM.exists_flow (hF : IsC1FieldM H D L) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ Y : ℝ → ℝ → B → B, IsFlowOf H T Y := by
  have hL := hF.L_nonneg
  have hex : ∀ (s : ℝ) (z : B), ∃ y : ℝ → B, s ∈ Icc (0 : ℝ) T →
      ContinuousOn y (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T, y t = z + ∫ r in s..t, H r (y r) := by
    intro s z
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · obtain ⟨up, -, hcp, hep⟩ := exists_volterra_solution (G := fun τ y => H (s + τ) y)
        (a := fun _ => z) (L := L) (T := T - s) hL (sub_nonneg.2 hs.2) continuous_const
        (hF.cont.comp (by fun_prop : Continuous fun p : ℝ × B => (s + p.1, p.2)))
        (fun τ y y' => hF.lipschitz _ y y')
      obtain ⟨um, -, hcm, hem⟩ := exists_volterra_solution (G := fun τ y => -H (s - τ) y)
        (a := fun _ => z) (L := L) (T := s) hL hs.1 continuous_const
        (hF.cont.comp (by fun_prop : Continuous fun p : ℝ × B => (s - p.1, p.2))).neg
        (fun τ y y' => by rw [← neg_sub, norm_neg]; exact (by
          have := hF.lipschitz (s - τ) y y'
          rwa [neg_sub_neg, norm_sub_rev] at *))
      have hp0 : up 0 = z := by simpa using hep 0 ⟨le_rfl, sub_nonneg.2 hs.2⟩
      have hm0 : um 0 = z := by simpa using hem 0 ⟨le_rfl, hs.1⟩
      refine ⟨fun t => up (max (t - s) 0) + um (max (s - t) 0) - z, fun _ => ⟨?_, fun t ht => ?_⟩⟩
      · refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
        · exact hcp.comp (by fun_prop : Continuous fun t : ℝ => max (t - s) 0).continuousOn
            (fun t ht => ⟨le_max_right _ _, max_le (by linarith [ht.2]) (sub_nonneg.2 hs.2)⟩)
        · exact hcm.comp (by fun_prop : Continuous fun t : ℝ => max (s - t) 0).continuousOn
            (fun t ht => ⟨le_max_right _ _, max_le (by linarith [ht.1]) hs.1⟩)
      · show up (max (t - s) 0) + um (max (s - t) 0) - z =
          z + ∫ r in s..t, H r (up (max (r - s) 0) + um (max (s - r) 0) - z)
        rcases le_total s t with hst | hst
        · have e1 : max (t - s) 0 = t - s := max_eq_left (by linarith)
          have e2 : max (s - t) 0 = 0 := max_eq_right (by linarith)
          rw [e1, e2, hm0, add_sub_cancel_right, hep (t - s) ⟨by linarith, by linarith [ht.2]⟩]
          congr 1
          have hcongr : ∫ r in s..t, H r (up (max (r - s) 0) + um (max (s - r) 0) - z) =
              ∫ r in s..t, H r (up (r - s)) := by
            refine intervalIntegral.integral_congr fun r hr => ?_
            rw [uIcc_of_le hst] at hr
            simp only [max_eq_left (sub_nonneg.2 hr.1),
              max_eq_right (by linarith [hr.1] : s - r ≤ 0), hm0, add_sub_cancel_right]
          rw [hcongr]
          have := intervalIntegral.integral_comp_add_left (fun r => H r (up (r - s)))
            (a := 0) (b := t - s) s
          simpa using this
        · have e1 : max (t - s) 0 = 0 := max_eq_right (by linarith)
          have e2 : max (s - t) 0 = s - t := max_eq_left (by linarith)
          rw [e1, e2, hp0, add_sub_cancel_left,
            hem (s - t) ⟨by linarith, by linarith [ht.1]⟩, intervalIntegral.integral_symm t s]
          congr 1
          have hcongr : ∫ r in t..s, H r (up (max (r - s) 0) + um (max (s - r) 0) - z) =
              ∫ r in t..s, H r (um (s - r)) := by
            refine intervalIntegral.integral_congr fun r hr => ?_
            rw [uIcc_of_le hst] at hr
            simp only [max_eq_right (by linarith [hr.2] : r - s ≤ 0),
              max_eq_left (sub_nonneg.2 hr.2), hp0, add_sub_cancel_left]
          rw [hcongr]
          have := intervalIntegral.integral_comp_sub_left (fun r => H r (um (s - r)))
            (a := 0) (b := s - t) s
          simp only [sub_sub_cancel, sub_zero] at this
          rw [intervalIntegral.integral_neg, this]
    · exact ⟨fun _ => 0, fun h => absurd h hs⟩
  choose Y' hY' using hex
  exact ⟨fun s t z => Y' s z t, fun s hs z => hY' s z hs⟩


/-- Time reversal of a `C¹` field. -/
theorem IsC1FieldM.reverse (hF : IsC1FieldM H D L) (T : ℝ) :
    IsC1FieldM (fun r y => -H (T - r) y) (fun r y => -D (T - r) y) L where
  cont := (hF.cont.comp (by fun_prop : Continuous fun p : ℝ × B => (T - p.1, p.2))).neg
  hasDeriv := fun r y => (hF.hasDeriv (T - r) y).neg
  dmeas := (hF.dmeas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).neg
  dcont_y := fun r => (hF.dcont_y (T - r)).neg
  bound := fun r y => by rw [norm_neg]; exact hF.bound _ _

/-- Time reversal of the second-derivative data. -/
theorem IsC2DerivM.reverse (h2 : IsC2DerivM D D2 L2) (T : ℝ) :
    IsC2DerivM (fun r y => -D (T - r) y) (fun r y => -D2 (T - r) y) L2 where
  hasDeriv := fun r y => (h2.hasDeriv (T - r) y).neg
  meas := (h2.meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).neg
  cont_y := fun r => (h2.cont_y (T - r)).neg
  bound := fun r y => (norm_neg (D2 (T - r) y)).le.trans (h2.bound _ _)

/-- The flow of the reversed field is the reversed flow. -/
theorem IsFlowOf.reverse {T : ℝ} {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) :
    IsFlowOf (fun r y => -H (T - r) y) T (fun a b => Y (T - a) (T - b)) := by
  intro a ha z
  have hTa : T - a ∈ Icc (0 : ℝ) T := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  refine ⟨?_, fun b hb => ?_⟩
  · exact (hY (T - a) hTa z).1.comp (by fun_prop : Continuous fun b : ℝ => T - b).continuousOn
      (fun b hb => ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  · show Y (T - a) (T - b) z = z + ∫ r in a..b, -H (T - r) (Y (T - a) (T - r) z)
    rw [(hY (T - a) hTa z).2 (T - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩]
    congr 1
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun r => H r (Y (T - a) r z)) T,
      intervalIntegral.integral_symm]

/-- **Forward order 2 for a two-sided flow**: `C²` and the sup-in-time bound, `0 ≤ s ≤ t ≤ T`. -/
theorem IsC1FieldM.flow_c2_forward (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (_hT : 0 ≤ T) {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) :
    ContDiff ℝ 2 (Y s t) ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ (Y s t)) z‖ ≤
      L2 * (t - s) * Real.exp (3 * L * (t - s)) := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have hF' : IsC1FieldM (fun ρ y => H (s + ρ) y) (fun ρ y => D (s + ρ) y) L :=
    ⟨hF.cont.comp (by fun_prop : Continuous fun p : ℝ × B => (s + p.1, p.2)),
      fun ρ y => hF.hasDeriv (s + ρ) y,
      hF.dmeas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd),
      fun ρ => hF.dcont_y (s + ρ), fun ρ y => hF.bound _ _⟩
  have h2' : IsC2DerivM (fun ρ y => D (s + ρ) y) (fun ρ y => D2 (s + ρ) y) L2 :=
    ⟨fun ρ y => h2.hasDeriv (s + ρ) y,
      h2.meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd),
      fun ρ => h2.cont_y (s + ρ), fun ρ y => h2.bound _ _⟩
  have hTs : 0 ≤ T - s := sub_nonneg.2 hsT.2
  set u : B → ℝ → B := fun z τ => Y s (s + τ) z with hu
  have huv : ∀ z, ContinuousOn (u z) (Icc 0 (T - s)) ∧ ∀ τ ∈ Icc (0 : ℝ) (T - s),
      u z τ = z + ∫ ρ in (0 : ℝ)..τ, (fun ρ y => H (s + ρ) y) ρ (u z ρ) := by
    intro z
    refine ⟨(hY s hsT z).1.comp (by fun_prop : Continuous fun τ : ℝ => s + τ).continuousOn
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩), fun τ hτ => ?_⟩
    have hmem : s + τ ∈ Icc (0 : ℝ) T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    show Y s (s + τ) z = z + ∫ ρ in (0 : ℝ)..τ, H (s + ρ) (Y s (s + ρ) z)
    rw [(hY s hsT z).2 (s + τ) hmem]
    congr 1
    have := intervalIntegral.integral_comp_add_left (fun r => H r (Y s r z)) (a := 0) (b := τ) s
    simpa using this.symm
  obtain ⟨Φ, Ψ, -, -, hmain⟩ := hF'.flow_c2 h2' hTs huv
  have hτ : t - s ∈ Icc (0 : ℝ) (T - s) := ⟨by linarith, by linarith⟩
  obtain ⟨hd, hdΦ, -, -, hc2, -, hb⟩ := hmain (t - s) hτ
  have hYt : Y s t = fun z => u z (t - s) := by funext z; simp [hu]
  have hfd : fderiv ℝ (Y s t) = fun z => Φ z (t - s) := by
    rw [hYt]; funext z; exact (hd z).fderiv
  refine ⟨by rw [hYt]; exact hc2, fun z => ?_⟩
  rw [hfd]
  exact ((hdΦ z).fderiv ▸ hb z)

/-- **Two-sided order 2**: for `s, t ∈ [0,T]` in either order, `Y s t` is `C²` and
`‖D² Y s t z‖ ≤ L2 |t - s| exp (3 L |t - s|)`. -/
theorem IsC1FieldM.flow_c2_two_sided (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiff ℝ 2 (Y s t) ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ (Y s t)) z‖ ≤
      L2 * |t - s| * Real.exp (3 * L * |t - s|) := by
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact hF.flow_c2_forward h2 hT hY hs.1 hst ht.2
  · rw [abs_of_nonpos (sub_nonpos.2 hst)]
    have := (hF.reverse T).flow_c2_forward (h2.reverse T) hT hY.reverse
      (s := T - s) (t := T - t) (by linarith [hs.2]) (by linarith) (by linarith [ht.1])
    simp only [sub_sub_cancel] at this
    have e : (T - t) - (T - s) = -(t - s) := by ring
    rw [e] at this
    exact this

end KineticRiesz.Impl.Holtsmark
