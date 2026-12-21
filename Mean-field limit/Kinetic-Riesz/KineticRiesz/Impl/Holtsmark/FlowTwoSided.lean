module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.FlowJoint
public import KineticRiesz.Impl.Holtsmark.Volterra
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowTwoSided.lean, source sha256 6f261b5e34eb642a6cd4067dc247b311b43c39302d08c44959ff473bf1be06f7.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: two-sided flows of a jointly continuous `C¹` field, base-point theory and group law

`IsFlowOf H T Y`: for `s ∈ [0,T]`, `t ↦ Y s t z` is continuous on `[0,T]` and
`Y s t z = z + ∫_s^t H r (Y s r z) dr` (oriented integral, both `t ≥ s` and `t ≤ s`).
For each base point `s`, the forward and backward flows are the forward flows of the fields
`r ↦ ±H (s ± r)` (`IsC1FieldM.reparam`), which gives `C¹` dependence on `z`, bounds, and joint
continuity of the Jacobian in `(t, z)` (`base_theory`); the group law follows from uniqueness.
All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B] [CompleteSpace B] {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}

/-- Two-sided flow data. -/
@[expose] def IsFlowOf (H : ℝ → B → B) (T : ℝ) (Y : ℝ → ℝ → B → B) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) T, ∀ z, ContinuousOn (fun t => Y s t z) (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, Y s t z = z + ∫ r in s..t, H r (Y s r z)

/-- Rebasing the integral equation to another base point. -/
lemma IsC1FieldM.rebase (hF : IsC1FieldM H D L) {T : ℝ} {y : ℝ → B} {c : B} {s a : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hs : s ∈ Icc (0 : ℝ) T) (ha : a ∈ Icc (0 : ℝ) T)
    (he : ∀ t ∈ Icc (0 : ℝ) T, y t = c + ∫ r in s..t, H r (y r)) :
    ∀ t ∈ Icc (0 : ℝ) T, y t = y a + ∫ r in a..t, H r (y r) := by
  intro t ht
  have hcont : ContinuousOn (fun r => H r (y r)) (Icc 0 T) :=
    hF.cont.comp_continuousOn (continuousOn_id.prodMk hy)
  have h1 : IntervalIntegrable (fun r => H r (y r)) volume s t :=
    (hcont.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have h2 : IntervalIntegrable (fun r => H r (y r)) volume s a :=
    (hcont.mono (uIcc_subset_Icc hs ha)).intervalIntegrable
  rw [he t ht, he a ha, add_assoc, ← intervalIntegral.integral_interval_sub_left h1 h2]
  abel

/-- The solution seen from base point `a` along the direction `σ = ±1`. -/
lemma IsC1FieldM.reparam_solution (hF : IsC1FieldM H D L) {T : ℝ} {y : ℝ → B} {c : B} {s a σ Tσ : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hs : s ∈ Icc (0 : ℝ) T) (ha : a ∈ Icc (0 : ℝ) T)
    (he : ∀ t ∈ Icc (0 : ℝ) T, y t = c + ∫ r in s..t, H r (y r))
    (hr : ∀ τ ∈ Icc (0 : ℝ) Tσ, a + σ * τ ∈ Icc (0 : ℝ) T) :
    ContinuousOn (fun τ => y (a + σ * τ)) (Icc 0 Tσ) ∧ ∀ τ ∈ Icc (0 : ℝ) Tσ,
      y (a + σ * τ) = y a + ∫ ρ in (0 : ℝ)..τ, σ • H (a + σ * ρ) (y (a + σ * ρ)) := by
  have hcont : ContinuousOn (fun r => H r (y r)) (Icc 0 T) :=
    hF.cont.comp_continuousOn (continuousOn_id.prodMk hy)
  refine ⟨hy.comp (by fun_prop : Continuous fun τ : ℝ => a + σ * τ).continuousOn
    (fun τ hτ => hr τ hτ), fun τ hτ => ?_⟩
  have hreb := hF.rebase hy hs ha he (a + σ * τ) (hr τ hτ)
  rw [hreb]
  congr 1
  rw [intervalIntegral.integral_smul]
  have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := τ)
    (f := fun r => H r (y r)) σ a
  simp only [mul_zero, zero_add] at h
  rw [show a + σ * τ = σ * τ + a by ring, ← h]
  congr 1
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  simp only [add_comm a (σ * ρ)]

lemma IsFlowOf.self_eq {T : ℝ} {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (z : B) : Y s s z = z := by
  rw [(hY s hs z).2 s hs]; simp

/-- One side (`σ = ±1`) of the base-point theory: forward flow of the reparametrised field. -/
lemma IsC1FieldM.side (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) {s σ Tσ : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hσ : σ = 1 ∨ σ = -1)
    (hTσ : 0 ≤ Tσ) (hr : ∀ τ ∈ Icc (0 : ℝ) Tσ, s + σ * τ ∈ Icc (0 : ℝ) T) :
    ∃ Φ : B → ℝ → (B →L[ℝ] B),
      (∀ z, ∀ τ ∈ Icc (0 : ℝ) Tσ, HasFDerivAt (fun z => Y s (s + σ * τ) z) (Φ z τ) z) ∧
      (∀ z, ∀ τ ∈ Icc (0 : ℝ) Tσ, ‖Φ z τ‖ ≤ Real.exp (L * τ)) ∧
      (∀ z, ∀ τ ∈ Icc (0 : ℝ) Tσ,
        ‖Φ z τ - ContinuousLinearMap.id ℝ B‖ ≤ L * τ * Real.exp (L * τ)) ∧
      ContinuousOn (fun p : ℝ × B => Φ p.2 p.1) (Icc 0 Tσ ×ˢ univ) := by
  have hR := hF.reparam s σ hσ
  have hu : ∀ z, ContinuousOn (fun τ => Y s (s + σ * τ) z) (Icc 0 Tσ) ∧
      ∀ τ ∈ Icc (0 : ℝ) Tσ, Y s (s + σ * τ) z =
        z + ∫ ρ in (0 : ℝ)..τ, σ • H (s + σ * ρ) (Y s (s + σ * ρ) z) := by
    intro z
    obtain ⟨h1, h2⟩ := hF.reparam_solution (y := fun t => Y s t z) (c := z) (s := s) (a := s)
      (σ := σ) (Tσ := Tσ) (hY s hs z).1 hs hs (hY s hs z).2 hr
    refine ⟨h1, fun τ hτ => ?_⟩
    have := h2 τ hτ
    rwa [hY.self_eq hs z] at this
  exact hR.flow_c1_joint hTσ hu

/-- **Base-point theory.** For `s ∈ [0,T]`: `Y s t` is differentiable in `z` (`t ∈ [0,T]`), with
`‖D Y s t z‖ ≤ exp (L |t - s|)`, `‖D Y s t z - 1‖ ≤ L |t - s| exp (L |t - s|)` and `(t, z) ↦ D Y s t z`
jointly continuous on `[0,T] × B`. -/
theorem IsC1FieldM.base_theory (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z, HasFDerivAt (Y s t) (fderiv ℝ (Y s t) z) z) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖fderiv ℝ (Y s t) z‖ ≤ Real.exp (L * |t - s|)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖fderiv ℝ (Y s t) z - ContinuousLinearMap.id ℝ B‖ ≤
      L * |t - s| * Real.exp (L * |t - s|)) ∧
    ContinuousOn (fun p : ℝ × B => fderiv ℝ (Y s p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hsT := hs.2
  have hs0 := hs.1
  obtain ⟨Φp, hp1, hp2, hp3, hp4⟩ := hF.side hY (σ := 1) (Tσ := T - s) hs (Or.inl rfl)
    (by linarith) (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  obtain ⟨Φm, hm1, hm2, hm3, hm4⟩ := hF.side hY (σ := -1) (Tσ := s) hs (Or.inr rfl)
    hs0 (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  -- derivative identification on each side
  have hfp : ∀ t ∈ Icc s T, ∀ z, fderiv ℝ (Y s t) z = Φp z (t - s) ∧
      HasFDerivAt (Y s t) (Φp z (t - s)) z := fun t ht z => by
    have := hp1 z (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [one_mul, add_sub_cancel] at this
    exact ⟨this.fderiv, this⟩
  have hfm : ∀ t ∈ Icc 0 s, ∀ z, fderiv ℝ (Y s t) z = Φm z (s - t) ∧
      HasFDerivAt (Y s t) (Φm z (s - t)) z := fun t ht z => by
    have := hm1 z (s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e : s + -1 * (s - t) = t := by ring
    simp only [e] at this
    exact ⟨this.fderiv, this⟩
  have hTcase : ∀ t ∈ Icc (0 : ℝ) T, t ∈ Icc s T ∨ t ∈ Icc 0 s := fun t ht => by
    rcases le_total s t with h | h
    · exact Or.inl ⟨h, ht.2⟩
    · exact Or.inr ⟨ht.1, h⟩
  refine ⟨fun t ht z => ?_, fun t ht z => ?_, fun t ht z => ?_, ?_⟩
  · rcases hTcase t ht with h | h
    · rw [(hfp t h z).1]; exact (hfp t h z).2
    · rw [(hfm t h z).1]; exact (hfm t h z).2
  · rcases hTcase t ht with h | h
    · rw [(hfp t h z).1, abs_of_nonneg (by linarith [h.1])]
      exact hp2 z (t - s) ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [(hfm t h z).1, abs_of_nonpos (by linarith [h.2]), neg_sub]
      exact hm2 z (s - t) ⟨by linarith [h.2], by linarith [h.1]⟩
  · rcases hTcase t ht with h | h
    · rw [(hfp t h z).1, abs_of_nonneg (by linarith [h.1])]
      exact hp3 z (t - s) ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [(hfm t h z).1, abs_of_nonpos (by linarith [h.2]), neg_sub]
      exact hm3 z (s - t) ⟨by linarith [h.2], by linarith [h.1]⟩
  · have hset : Icc (0 : ℝ) T ×ˢ (univ : Set B) = (Icc s T ×ˢ univ) ∪ (Icc 0 s ×ˢ univ) := by
      ext ⟨t, z⟩
      simp only [mem_prod, mem_Icc, mem_univ, and_true, mem_union]
      constructor
      · intro h; rcases le_total s t with h' | h'
        · exact Or.inl ⟨h', h.2⟩
        · exact Or.inr ⟨h.1, h'⟩
      · rintro (h | h)
        · exact ⟨by linarith [h.1], h.2⟩
        · exact ⟨h.1, by linarith [h.2]⟩
    rw [hset]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
    · have hc : ContinuousOn (fun p : ℝ × B => Φp p.2 (p.1 - s)) (Icc s T ×ˢ univ) :=
        hp4.comp (by fun_prop : Continuous fun p : ℝ × B => (p.1 - s, p.2)).continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩)
      exact hc.congr fun p hp => (hfp p.1 hp.1 p.2).1
    · have hc : ContinuousOn (fun p : ℝ × B => Φm p.2 (s - p.1)) (Icc 0 s ×ˢ univ) :=
        hm4.comp (by fun_prop : Continuous fun p : ℝ × B => (s - p.1, p.2)).continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩)
      exact hc.congr fun p hp => (hfm p.1 hp.1 p.2).1

/-- Uniqueness of solutions along a direction `σ = ±1` from a common base point. -/
lemma IsC1FieldM.uniq_side (hF : IsC1FieldM H D L) {T : ℝ} {y₁ y₂ : ℝ → B} {c₁ c₂ : B}
    {s₁ s₂ a σ Tσ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hy₁ : ContinuousOn y₁ (Icc 0 T)) (hy₂ : ContinuousOn y₂ (Icc 0 T))
    (hs₁ : s₁ ∈ Icc (0 : ℝ) T) (hs₂ : s₂ ∈ Icc (0 : ℝ) T) (ha : a ∈ Icc (0 : ℝ) T)
    (he₁ : ∀ t ∈ Icc (0 : ℝ) T, y₁ t = c₁ + ∫ r in s₁..t, H r (y₁ r))
    (he₂ : ∀ t ∈ Icc (0 : ℝ) T, y₂ t = c₂ + ∫ r in s₂..t, H r (y₂ r))
    (hr : ∀ τ ∈ Icc (0 : ℝ) Tσ, a + σ * τ ∈ Icc (0 : ℝ) T) (hya : y₁ a = y₂ a) :
    ∀ τ ∈ Icc (0 : ℝ) Tσ, y₁ (a + σ * τ) = y₂ (a + σ * τ) := by
  have hR := hF.reparam a σ hσ
  obtain ⟨h1, h1e⟩ := hF.reparam_solution hy₁ hs₁ ha he₁ hr
  obtain ⟨h2, h2e⟩ := hF.reparam_solution hy₂ hs₂ ha he₂ hr
  refine volterra_unique (G := fun ρ y => σ • H (a + σ * ρ) y) (a := fun _ => y₁ a)
    (L := L) (T := Tσ) hF.L_nonneg hR.cont (fun s y y' => hR.lipschitz s y y') h1 h2
    (fun τ hτ => h1e τ hτ) (fun τ hτ => by rw [h2e τ hτ, hya]) 

/-- **Group law** of the two-sided flow. -/
theorem IsC1FieldM.group_law (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) {s r t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hr : r ∈ Icc (0 : ℝ) T)
    (ht : t ∈ Icc (0 : ℝ) T) (z : B) : Y s t z = Y r t (Y s r z) := by
  set w := Y s r z with hw
  have hy₁ := (hY s hs z).1
  have hy₂ := (hY r hr w).1
  have he₁ := (hY s hs z).2
  have he₂ := (hY r hr w).2
  have hya : Y s r z = Y r r w := by rw [hY.self_eq hr w]
  rcases le_total r t with h | h
  · have := hF.uniq_side (σ := 1) (Tσ := T - r) (a := r) (Or.inl rfl) hy₁ hy₂ hs hr hr he₁ he₂
      (fun τ hτ => ⟨by linarith [hτ.1, hr.1], by linarith [hτ.2]⟩) hya (t - r)
      ⟨by linarith, by linarith [ht.2]⟩
    simpa using this
  · have := hF.uniq_side (σ := -1) (Tσ := r) (a := r) (Or.inr rfl) hy₁ hy₂ hs hr hr he₁ he₂
      (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1, hr.2]⟩) hya (r - t)
      ⟨by linarith, by linarith [ht.1]⟩
    have e : r + -1 * (r - t) = t := by ring
    simpa [e] using this

end KineticRiesz.Impl.Holtsmark
