module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftHits
public import KineticRiesz.Impl.LaneC.ShiftsWeight

/-!
# S6 (sec:geometry#forest), Lipschitz bounds across the integrated labels

eq:UD / eq:ED give pointwise calm constants (`CalmX`/`CalmV`) for every label at every good
configuration. Moving all integrated labels at once (the source's joint change of variables), we
telescope over the labels: `calm_telescope`. The good event persists along the way because the
integrated labels are not exterior and each shift adds at most ten sources (`goodEvent_mono` after
`good_add_sources`).

Reuse (provenance): `LemFieldderAux.lipschitz_of_calm` (lane C, staged LemFieldderFiber) converts the
pointwise calm bounds into one-variable Lipschitz bounds.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

theorem calmX_mono {N : ℕ} {V : Type*} [NormedAddCommGroup V] {F : Config d N → V}
    {Z : Config d N} {k : Fin N} {L L' : ℝ} (h : CalmX F Z k L) (hL : L ≤ L') : CalmX F Z k L' := by
  unfold CalmX at *
  filter_upwards [h] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

theorem calmV_mono {N : ℕ} {V : Type*} [NormedAddCommGroup V] {F : Config d N → V}
    {Z : Config d N} {k : Fin N} {L L' : ℝ} (h : CalmV F Z k L) (hL : L ≤ L') : CalmV F Z k L' := by
  unfold CalmV at *
  filter_upwards [h] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- One label moved: calm bounds along the whole fiber give a Lipschitz bound. -/
theorem calm_step {N : ℕ} {V : Type*} [NormedAddCommGroup V] (F : Config d N → V)
    (G : Set (Config d N)) (c : Fin N) (hG : ∀ Y ∈ G, ∀ p : Phase d, Function.update Y c p ∈ G)
    {A B : ℝ} (hcalm : ∀ Y ∈ G, CalmX F Y c A ∧ CalmV F Y c B) (Y : Config d N) (hY : Y ∈ G)
    (p : Phase d) :
    ‖F (Function.update Y c p) - F Y‖ ≤ A * ‖p.1 - (Y c).1‖ + B * ‖p.2 - (Y c).2‖ := by
  have hX : ∀ a b : Pos d, ‖F (updX Y c b) - F (updX Y c a)‖ ≤ A * ‖b - a‖ := by
    intro a b
    refine LemFieldderAux.lipschitz_of_calm (F := fun x => F (updX Y c x)) (fun x₀ => ?_) a b
    have h := (hcalm (updX Y c x₀) (hG Y hY _)).1
    unfold CalmX at h
    have e1 : (updX Y c x₀ c).1 = x₀ := by simp [updX]
    have e2 : ∀ x, updX (updX Y c x₀) c x = updX Y c x := by
      intro x; simp [updX, Function.update_idem]
    rw [e1] at h
    simpa only [e2] using h
  set Y1 := updX Y c p.1 with hY1
  have hY1G : Y1 ∈ G := hG Y hY _
  have hV : ∀ a b : Pos d, ‖F (updV Y1 c b) - F (updV Y1 c a)‖ ≤ B * ‖b - a‖ := by
    intro a b
    refine LemFieldderAux.lipschitz_of_calm (F := fun v => F (updV Y1 c v)) (fun v₀ => ?_) a b
    have h := (hcalm (updV Y1 c v₀) (hG Y1 hY1G _)).2
    unfold CalmV at h
    have e1 : (updV Y1 c v₀ c).2 = v₀ := by simp [updV]
    have e2 : ∀ v, updV (updV Y1 c v₀) c v = updV Y1 c v := by
      intro v; simp [updV, Function.update_idem]
    rw [e1] at h
    simpa only [e2] using h
  have eY : updX Y c (Y c).1 = Y := by simp [updX]
  have eY1 : updV Y1 c (Y1 c).2 = Y1 := by simp [updV]
  have eY1c : (Y1 c).2 = (Y c).2 := by simp [hY1, updX]
  have efin : updV Y1 c p.2 = Function.update Y c p := by
    simp [hY1, updV, updX, Function.update_idem]
  have h1 := hX (Y c).1 p.1
  rw [eY] at h1
  have h2 := hV (Y1 c).2 p.2
  rw [eY1, efin, eY1c] at h2
  calc ‖F (Function.update Y c p) - F Y‖ ≤ ‖F (Function.update Y c p) - F Y1‖ + ‖F Y1 - F Y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B * ‖p.2 - (Y c).2‖ + A * ‖p.1 - (Y c).1‖ := add_le_add h2 h1
    _ = _ := by ring

/-- **Telescoping over the integrated labels.** If `F` has calm constants `A` (positions) and `B`
(velocities) at every label of `s`, at every configuration agreeing with `Z` off `s`, then
`|F Y' - F Y| ≤ Σ_{c ∈ s} (A |Δx_c| + B |Δv_c|)` for any two such configurations. -/
theorem calm_telescope {N : ℕ} {V : Type*} [NormedAddCommGroup V] (F : Config d N → V)
    (Z : Config d N) (s : Finset (Fin N)) {A B : ℝ}
    (hcalm : ∀ Y : Config d N, (∀ k ∉ s, Y k = Z k) → ∀ c ∈ s, CalmX F Y c A ∧ CalmV F Y c B)
    (Y Y' : Config d N) (hY : ∀ k ∉ s, Y k = Z k) (hY' : ∀ k ∉ s, Y' k = Z k) :
    ‖F Y' - F Y‖ ≤ ∑ c ∈ s, (A * ‖(Y' c).1 - (Y c).1‖ + B * ‖(Y' c).2 - (Y c).2‖) := by
  set G : Set (Config d N) := {Y | ∀ k ∉ s, Y k = Z k} with hGdef
  have hYG : Y ∈ G := hY
  have key : ∀ t : Finset (Fin N), t ⊆ s → ∀ Y' : Config d N, (∀ k ∉ t, Y' k = Y k) →
      ‖F Y' - F Y‖ ≤ ∑ c ∈ t, (A * ‖(Y' c).1 - (Y c).1‖ + B * ‖(Y' c).2 - (Y c).2‖) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ Y' hY'
      have : Y' = Y := funext fun k => hY' k (Finset.notMem_empty k)
      simp [this]
    | insert a t hat ih =>
      intro hts Y' hY'
      have has : a ∈ s := hts (Finset.mem_insert_self a t)
      have hts' : t ⊆ s := (Finset.subset_insert a t).trans hts
      set Y'' := Function.update Y' a (Y a) with hY''
      have hY''t : ∀ k ∉ t, Y'' k = Y k := by
        intro k hk
        by_cases hka : k = a
        · subst hka; simp [hY'']
        · rw [hY'', Function.update_of_ne hka]
          exact hY' k (by simp [hka, hk])
      have hY''G : Y'' ∈ G := by
        intro k hk
        have hka : k ≠ a := fun h => hk (h ▸ has)
        rw [hY'', Function.update_of_ne hka, hY' k (fun h => hk (hts h))]
        exact hY k hk
      have hIH := ih hts' Y'' hY''t
      have hsum : ∑ c ∈ t, (A * ‖(Y'' c).1 - (Y c).1‖ + B * ‖(Y'' c).2 - (Y c).2‖) =
          ∑ c ∈ t, (A * ‖(Y' c).1 - (Y c).1‖ + B * ‖(Y' c).2 - (Y c).2‖) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hca : c ≠ a := fun h => hat (h ▸ hc)
        rw [hY'', Function.update_of_ne hca]
      rw [hsum] at hIH
      have hGup : ∀ W ∈ G, ∀ p : Phase d, Function.update W a p ∈ G := by
        intro W hW p k hk
        have hka : k ≠ a := fun h => hk (h ▸ has)
        rw [Function.update_of_ne hka]; exact hW k hk
      have hstep := calm_step F G a hGup (fun W hW => hcalm W hW a has) Y'' hY''G (Y' a)
      have eY' : Function.update Y'' a (Y' a) = Y' := by
        rw [hY'', Function.update_idem, Function.update_eq_self]
      have eYa : Y'' a = Y a := by simp [hY'']
      rw [eY', eYa] at hstep
      rw [Finset.sum_insert hat]
      calc ‖F Y' - F Y‖ ≤ ‖F Y' - F Y''‖ + ‖F Y'' - F Y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add hstep hIH
  exact key s le_rfl Y' fun k hk => (hY' k hk).trans (hY k hk).symm

/-- The good event is monotone in the source set. -/
theorem goodEvent_mono {a e r₀ δ H M : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {t : ℝ} {N : ℕ}
    {src src' : Finset (Fin N)} {Z : Config d N} (hN : 2 ≤ N) (hH : 0 ≤ H) (hM : 0 < M)
    (ht : 0 ≤ t) (hsub : src ⊆ src') (h : GoodEvent a e r₀ δ H M Zf t src' Z) :
    GoodEvent a e r₀ δ H M Zf t src Z := by
  have hN1 : 0 ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  have hNpos : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                 linarith
  have hlo : max (t - H) 0 ≤ t := max_le (by linarith) ht
  refine ⟨fun z => le_trans ?_ (h.1 z), fun z => le_trans ?_ (h.2 z)⟩
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => ?_) hN1
    exact intervalIntegral.integral_nonneg hlo fun w _ => gMaj_nonneg hNpos hH hM _ _
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => ?_) hN1
    exact intervalIntegral.integral_nonneg hlo fun w _ => gFar_nonneg _ _ _ _ _

end KineticRiesz.Impl.LaneC.PropGradientAux
