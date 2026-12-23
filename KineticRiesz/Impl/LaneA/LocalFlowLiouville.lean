module

public import KineticRiesz.Impl.IntFlow
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A, L1c (lem:local): Liouville for kinetic flows

`kinFlow_measurePreserving`: if a continuous-in-time family `Y` solves `Y t z = z + ∫₀ᵗ ((Y u z).2,
F u (Y u z).1)` for all `t`, with `F` jointly continuous and locally (in time) bounded and Lipschitz,
then every `Y t` preserves Lebesgue measure.

Reuse (provenance): `t ≥ 0` is B's staged `KineticRiesz.Impl.IntFlow.intFlow_measurePreserving`,
the integral-form Liouville used by PRD-17 N1b. `t < 0` reduces to it by the velocity flip
`R (x, v) = (x, -v)`: `s ↦ R (Y (-s) (R z))` is the kinetic flow of `F' s x = F (-s) x`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set MeasureTheory Filter Topology
open scoped NNReal

section Liouville

variable {d : ℕ}

/-- The velocity flip `(x, v) ↦ (x, -v)`. -/
@[expose] def vflip (z : Phase d) : Phase d := (z.1, -z.2)

theorem vflip_vflip (z : Phase d) : vflip (vflip z) = z := by simp [vflip]

theorem vflip_mp : MeasurePreserving (vflip (d := d)) volume volume :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

theorem kinFlow_mp_nonneg {F : ℝ → Pos d → Pos d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hLip : ∀ T : ℝ, ∃ L : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith L (F t))
    (hB : ∀ T : ℝ, ∃ B : ℝ≥0, ∀ t ∈ Icc (-T) T, ∀ x, ‖F t x‖ ≤ B)
    {Y : ℝ → Phase d → Phase d} (hYc : ∀ z, Continuous (fun t => Y t z))
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, ((Y u z).2, F u (Y u z).1))
    {t : ℝ} (ht : 0 ≤ t) : MeasurePreserving (Y t) volume volume := by
  obtain ⟨L, hL⟩ := hLip t
  obtain ⟨B, hBd⟩ := hB t
  have hsub : Icc (0 : ℝ) t ⊆ Icc (-t) t := Icc_subset_Icc (by linarith) le_rfl
  have hint : ∀ z, ∀ s ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun u => ((Y u z).2, F u (Y u z).1)) volume 0 s := fun z s _ =>
    ((continuous_snd.comp (hYc z)).prodMk
      (hFc.comp (continuous_id.prodMk (continuous_fst.comp (hYc z))))).intervalIntegrable 0 s
  exact (KineticRiesz.Impl.IntFlow.intFlow_measurePreserving (T := t) (L := L) (B := B)
    (fun s hs => hL s (hsub hs)) (fun s hs => hBd s (hsub hs))
    (fun x => (hFc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    hint (fun z s _ => hY s z) t ⟨ht, le_rfl⟩).2.2

/-- L1c: Liouville for kinetic flows, all times. -/
theorem kinFlow_measurePreserving {F : ℝ → Pos d → Pos d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hLip : ∀ T : ℝ, ∃ L : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith L (F t))
    (hB : ∀ T : ℝ, ∃ B : ℝ≥0, ∀ t ∈ Icc (-T) T, ∀ x, ‖F t x‖ ≤ B)
    {Y : ℝ → Phase d → Phase d} (hYc : ∀ z, Continuous (fun t => Y t z))
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, ((Y u z).2, F u (Y u z).1)) (t : ℝ) :
    MeasurePreserving (Y t) volume volume := by
  rcases le_total 0 t with ht | ht
  · exact kinFlow_mp_nonneg hFc hLip hB hYc hY ht
  -- the flipped, time-reversed family
  set F' : ℝ → Pos d → Pos d := fun s x => F (-s) x with hF'
  set Y' : ℝ → Phase d → Phase d := fun s z => vflip (Y (-s) (vflip z)) with hY'
  have hF'c : Continuous (fun p : ℝ × Pos d => F' p.1 p.2) :=
    hFc.comp (continuous_fst.neg.prodMk continuous_snd)
  have hLip' : ∀ T : ℝ, ∃ L : ℝ≥0, ∀ s ∈ Icc (-T) T, LipschitzWith L (F' s) := fun T => by
    obtain ⟨L, hL⟩ := hLip T
    exact ⟨L, fun s hs => hL (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have hB' : ∀ T : ℝ, ∃ B : ℝ≥0, ∀ s ∈ Icc (-T) T, ∀ x, ‖F' s x‖ ≤ B := fun T => by
    obtain ⟨B, hBd⟩ := hB T
    exact ⟨B, fun s hs => hBd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have hY'c : ∀ z, Continuous (fun s => Y' s z) := fun z => by
    have h := (hYc (vflip z)).comp continuous_neg
    exact (continuous_fst.comp h).prodMk (continuous_snd.comp h).neg
  have hY'eq : ∀ s z, Y' s z = z + ∫ u in (0 : ℝ)..s, ((Y' u z).2, F' u (Y' u z).1) := by
    intro s z
    set w := vflip z with hw
    set g : ℝ → Phase d := fun u => ((Y u w).2, F u (Y u w).1) with hg
    have hgc : Continuous g :=
      (continuous_snd.comp (hYc w)).prodMk
        (hFc.comp (continuous_id.prodMk (continuous_fst.comp (hYc w))))
    have hrefl : ∫ u in (0 : ℝ)..(-s), g u = -∫ r in (0 : ℝ)..s, g (-r) := by
      rw [intervalIntegral.integral_comp_neg (f := g), neg_zero, intervalIntegral.integral_symm]
    let Rl : Phase d →L[ℝ] Phase d :=
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod (-ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
    have hRl : ∀ p, Rl p = vflip p := fun p => rfl
    have hgi : IntervalIntegrable (fun r => g (-r)) volume 0 s :=
      (hgc.comp continuous_neg).intervalIntegrable 0 s
    have e1 : Y' s z = z - Rl (∫ r in (0 : ℝ)..s, g (-r)) := by
      show vflip (Y (-s) w) = _
      rw [hY (-s) w, hrefl, ← hRl, map_add, map_neg, hRl, vflip_vflip, sub_eq_add_neg]
    rw [e1, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hgi, sub_eq_add_neg,
      ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp [Rl, hg, hY', hF', hw, vflip]
  have hmp := kinFlow_mp_nonneg hF'c hLip' hB' hY'c hY'eq (t := -t) (by linarith)
  have e : Y t = vflip ∘ Y' (-t) ∘ vflip := by
    funext z
    simp [hY', vflip_vflip]
  rw [e]
  exact vflip_mp.comp (hmp.comp vflip_mp)

end Liouville

end KineticRiesz.LaneA.LocalFlow
