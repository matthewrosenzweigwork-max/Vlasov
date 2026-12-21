module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.FlowTwoSided

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowJointC1.lean, source sha256 3aeff53a46ebc65d5d7d96dd8b3548bb46de8a9770b394d8a8663c21ec8dd150.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: joint continuity of the two-sided flow and of its Jacobian

Using only the group law, the base-point theory and the Lipschitz bound.  No continuity of `D`
in time is used.  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B] [CompleteSpace B] {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}

/-- Uniform Lipschitz dependence on the initial phase. -/
lemma IsC1FieldM.flow_lip (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (z z' : B) :
    ‖Y s t z - Y s t z'‖ ≤ Real.exp (L * T) * ‖z - z'‖ := by
  obtain ⟨h1, h2, -, -⟩ := hF.base_theory hY hs
  have hL := hF.L_nonneg
  have hb : ∀ x ∈ (univ : Set B), ‖fderiv ℝ (Y s t) x‖ ≤ Real.exp (L * T) := fun x _ =>
    (h2 t ht x).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]) hL))
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := Y s t)
    (f' := fun x => fderiv ℝ (Y s t) x) (s := univ) (C := Real.exp (L * T))
    (fun x _ => (h1 t ht x).hasFDerivWithinAt) hb convex_univ (mem_univ z') (mem_univ z)

/-- Joint continuity of the flow in `(s, t, z)`. -/
theorem IsC1FieldM.flow_continuousOn (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) :
    ContinuousOn (fun q : ℝ × ℝ × B => Y q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
  intro q₀ hq₀
  obtain ⟨s₀, t₀, z₀⟩ := q₀
  have hs₀ : s₀ ∈ Icc (0 : ℝ) T := hq₀.1
  have ht₀ : t₀ ∈ Icc (0 : ℝ) T := hq₀.2.1
  set C := Real.exp (L * T) with hC
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc1 : ContinuousWithinAt (fun t => Y s₀ t z₀) (Icc 0 T) t₀ := (hY s₀ hs₀ z₀).1 t₀ ht₀
  have hc2 : ContinuousWithinAt (fun t => Y s₀ t z₀) (Icc 0 T) s₀ := (hY s₀ hs₀ z₀).1 s₀ hs₀
  have hmap1 : Tendsto (fun q : ℝ × ℝ × B => q.2.1)
      (𝓝[Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)] (s₀, t₀, z₀)) (𝓝[Icc 0 T] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.comp continuous_snd).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_iff.2 (Eventually.of_forall fun q hq => hq.2.1)⟩
  have hmap2 : Tendsto (fun q : ℝ × ℝ × B => q.1)
      (𝓝[Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)] (s₀, t₀, z₀)) (𝓝[Icc 0 T] s₀) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun q hq => hq.1)⟩
  have hz : Tendsto (fun q : ℝ × ℝ × B => ‖q.2.2 - z₀‖)
      (𝓝[Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)] (s₀, t₀, z₀)) (𝓝 0) := by
    have : Continuous (fun q : ℝ × ℝ × B => ‖q.2.2 - z₀‖) := by fun_prop
    simpa using (this.tendsto (s₀, t₀, z₀)).mono_left nhdsWithin_le_nhds
  have hb1 : Tendsto (fun q : ℝ × ℝ × B => ‖Y s₀ q.1 z₀ - z₀‖)
      (𝓝[Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)] (s₀, t₀, z₀)) (𝓝 0) := by
    have := (hc2.tendsto.comp hmap2).sub_const z₀ |>.norm
    simpa [hY.self_eq hs₀] using this
  have hb2 : Tendsto (fun q : ℝ × ℝ × B => ‖Y s₀ q.2.1 z₀ - Y s₀ t₀ z₀‖)
      (𝓝[Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)] (s₀, t₀, z₀)) (𝓝 0) := by
    have := (hc1.tendsto.comp hmap1).sub_const (Y s₀ t₀ z₀) |>.norm
    simpa using this
  refine squeeze_zero' (g := fun q : ℝ × ℝ × B =>
      C * ‖q.2.2 - z₀‖ + C * ‖Y s₀ q.1 z₀ - z₀‖ + ‖Y s₀ q.2.1 z₀ - Y s₀ t₀ z₀‖)
    (Eventually.of_forall fun q => norm_nonneg _) ?_ ?_
  · rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun q hq => ?_
    obtain ⟨s, t, z⟩ := q
    have hs : s ∈ Icc (0 : ℝ) T := hq.1
    have ht : t ∈ Icc (0 : ℝ) T := hq.2.1
    have g1 := hF.group_law hY hs₀ hs ht z₀
    have g0 : Y s₀ t z₀ = Y s t (Y s₀ s z₀) := g1
    have l1 := hF.flow_lip hY hs ht z z₀
    have l2 := hF.flow_lip hY hs ht z₀ (Y s₀ s z₀)
    simp only []
    calc ‖Y s t z - Y s₀ t₀ z₀‖
        ≤ ‖Y s t z - Y s t z₀‖ + ‖Y s t z₀ - Y s₀ t z₀‖ + ‖Y s₀ t z₀ - Y s₀ t₀ z₀‖ := by
          have := norm_add₃_le (a := Y s t z - Y s t z₀) (b := Y s t z₀ - Y s₀ t z₀)
            (c := Y s₀ t z₀ - Y s₀ t₀ z₀)
          simpa using this
      _ ≤ C * ‖z - z₀‖ + C * ‖Y s₀ s z₀ - z₀‖ + ‖Y s₀ t z₀ - Y s₀ t₀ z₀‖ := by
          refine add_le_add (add_le_add l1 ?_) le_rfl
          rw [g0]
          calc ‖Y s t z₀ - Y s t (Y s₀ s z₀)‖ ≤ C * ‖z₀ - Y s₀ s z₀‖ := l2
            _ = C * ‖Y s₀ s z₀ - z₀‖ := by rw [norm_sub_rev]
  · have := (hz.const_mul C).add (hb1.const_mul C) |>.add hb2
    simpa using this

/-- Chain rule for the Jacobian from the group law. -/
lemma IsC1FieldM.jac_chain (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) {s r t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hr : r ∈ Icc (0 : ℝ) T)
    (ht : t ∈ Icc (0 : ℝ) T) (z : B) :
    fderiv ℝ (Y s t) z = (fderiv ℝ (Y r t) (Y s r z)).comp (fderiv ℝ (Y s r) z) := by
  have h1 := (hF.base_theory hY hs).1 r hr z
  have h2 := (hF.base_theory hY hr).1 t ht (Y s r z)
  have h3 := h2.comp z h1
  have : Y s t = fun z => Y r t (Y s r z) := funext fun z => hF.group_law hY hs hr ht z
  rw [this]
  exact h3.fderiv

/-- The Jacobian of the flow is jointly continuous in `(s, t, z)`. -/
theorem IsC1FieldM.jac_continuousOn (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) :
    ContinuousOn (fun q : ℝ × ℝ × B => fderiv ℝ (Y q.1 q.2.1) q.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
  intro q₀ hq₀
  obtain ⟨s₀, t₀, z₀⟩ := q₀
  have hs₀ : s₀ ∈ Icc (0 : ℝ) T := hq₀.1
  have hfc := hF.flow_continuousOn hY
  set S : Set (ℝ × ℝ × B) := Icc 0 T ×ˢ (Icc 0 T ×ˢ univ) with hS
  -- first factor
  have hP := (hF.base_theory hY hs₀).2.2.2
  have hβ : ContinuousOn (fun q : ℝ × ℝ × B => Y q.1 s₀ q.2.2) S :=
    hfc.comp (by fun_prop : Continuous fun q : ℝ × ℝ × B => (q.1, s₀, q.2.2)).continuousOn
      (fun q hq => ⟨hq.1, hs₀, mem_univ _⟩)
  have hg1 : ContinuousOn (fun q : ℝ × ℝ × B => fderiv ℝ (Y s₀ q.2.1) (Y q.1 s₀ q.2.2)) S :=
    hP.comp ((continuous_fst.comp continuous_snd).continuousOn.prodMk hβ)
      (fun q hq => ⟨hq.2.1, mem_univ _⟩)
  -- second factor
  have hg2 : ContinuousWithinAt (fun q : ℝ × ℝ × B => fderiv ℝ (Y q.1 s₀) q.2.2) S (s₀, t₀, z₀) := by
    have hid : fderiv ℝ (Y s₀ s₀) z₀ = ContinuousLinearMap.id ℝ B := by
      have : Y s₀ s₀ = fun z => z := funext fun z => hY.self_eq hs₀ z
      rw [this]; exact fderiv_fun_id
    rw [ContinuousWithinAt, hid, tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun q : ℝ × ℝ × B => L * |s₀ - q.1| * Real.exp (L * |s₀ - q.1|))
        (𝓝[S] (s₀, t₀, z₀)) (𝓝 0) := by
      have : Continuous (fun q : ℝ × ℝ × B => L * |s₀ - q.1| * Real.exp (L * |s₀ - q.1|)) := by
        fun_prop
      simpa using (this.tendsto (s₀, t₀, z₀)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ hb
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun q hq => ?_
    have := (hF.base_theory hY hq.1).2.2.1 s₀ hs₀ q.2.2
    exact this
  have hmul : ContinuousWithinAt (fun q : ℝ × ℝ × B =>
      (fderiv ℝ (Y s₀ q.2.1) (Y q.1 s₀ q.2.2)).comp (fderiv ℝ (Y q.1 s₀) q.2.2)) S (s₀, t₀, z₀) :=
    (continuous_fst.clm_comp continuous_snd : Continuous fun p : (B →L[ℝ] B) × (B →L[ℝ] B) =>
      p.1.comp p.2).continuousAt.comp_continuousWithinAt ((hg1 _ hq₀).prodMk hg2)
  refine hmul.congr (fun q hq => ?_) ?_
  · exact hF.jac_chain hY hq.1 hs₀ hq.2.1 q.2.2
  · exact hF.jac_chain hY hs₀ hs₀ hq₀.2.1 z₀

end KineticRiesz.Impl.Holtsmark
