module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.FlowDiffM

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowJoint.lean, source sha256 422c40eb74bcaf6074506277278f6570819aa4d6051fa670a7f9f0df7836a76f.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: joint continuity of the first variation, and reflected / shifted fields

Ingredients for the two-sided joint `C¹` flow theorem (lane F's `FlowC1Premise`):
* `IsC1FieldM.reparam`: the field `r ↦ σ H (a + σ r)`, `σ = ±1`, is again an `IsC1FieldM`
  (forward flow from a base point `a` in either time direction);
* `IsC1FieldM.flow_c1_joint`: `flow_c1` together with joint continuity of `(t, z) ↦ Φ z t`
  and the bound `‖Φ z t - 1‖ ≤ L t exp (L t)`.
Only `IsC1FieldM` machinery is used (no continuity of `D` in time).  Unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B] [CompleteSpace B] {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}

lemma IsC1FieldM.reparam (hF : IsC1FieldM H D L) (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsC1FieldM (fun r y => σ • H (a + σ * r) y) (fun r y => σ • D (a + σ * r) y) L := by
  have hσ' : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hmap : Measurable (fun p : ℝ × B => (a + σ * p.1, p.2)) := by fun_prop
  refine ⟨?_, fun r y => ?_, ?_, fun r => ?_, fun r y => ?_⟩
  · have : Continuous (fun p : ℝ × B => (a + σ * p.1, p.2)) := by fun_prop
    exact (hF.cont.comp this).const_smul σ
  · exact (hF.hasDeriv (a + σ * r) y).const_smul σ
  · have h1 : Measurable (fun p : ℝ × B => D (a + σ * p.1) p.2) := hF.dmeas.comp hmap
    exact (continuous_const_smul σ).measurable.comp h1
  · exact (hF.dcont_y (a + σ * r)).const_smul σ
  · rw [norm_smul, hσ', one_mul]; exact hF.bound _ _

/-- `flow_c1` with joint continuity of the first variation in `(t, z)`, the bound
`‖Φ z t - 1‖ ≤ L t exp (L t)`, and the pointwise derivative statement. -/
theorem IsC1FieldM.flow_c1_joint (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s)) :
    ∃ Φ : B → ℝ → (B →L[ℝ] B),
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasFDerivAt (fun z => u z t) (Φ z t) z) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, ‖Φ z t‖ ≤ Real.exp (L * t)) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T,
        ‖Φ z t - ContinuousLinearMap.id ℝ B‖ ≤ L * t * Real.exp (L * t)) ∧
      ContinuousOn (fun p : ℝ × B => Φ p.2 p.1) (Icc 0 T ×ˢ univ) := by
  have hL := hF.L_nonneg
  set ũ : B → ℝ → B := fun z s => u z (max 0 (min s T)) with hũ
  have hũc : ∀ z, Continuous (ũ z) := fun z =>
    (hu z).1.comp_continuous (by fun_prop) (clamp_mem hT)
  have hũe : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ũ z t = z + ∫ s in (0 : ℝ)..t, H s (ũ z s) := by
    intro z t ht
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    simp only [hũ, clamp_eq ht]
    rw [(hu z).2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [clamp_eq (hsub hs)]
  have hũu : ∀ z, ∀ s ∈ Icc (0 : ℝ) T, ũ z s = u z s := fun z s hs => by
    simp only [hũ, clamp_eq hs]
  have hũ' : ∀ z, Continuous (ũ z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ũ z t = z + ∫ s in (0 : ℝ)..t, H s (ũ z s) :=
    fun z => ⟨hũc z, hũe z⟩
  have hex : ∀ z, ∃ Φ : ℝ → (B →L[ℝ] B), Continuous Φ ∧ (∀ t, ‖Φ t‖ ≤ Real.exp (L * T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (ũ z s)).comp (Φ s) :=
    fun z => hF.exists_linearized hT (hũc z)
  choose Φ hΦc hΦb hΦ using hex
  refine ⟨Φ, fun z t ht => ?_, fun z t ht => hF.linearized_bound (hΦc z) (hΦ z) t ht,
    fun z t ht => ?_, ?_⟩
  · have hd := hF.hasFDerivAt_flow hT hũ' hΦc hΦ z ht
    have hfun : (fun z => ũ z t) = fun z => u z t := funext fun z => hũu z t ht
    rwa [hfun] at hd
  · have hn := hF.linearized_bound (hΦc z) (hΦ z)
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
    have heq : Φ z t - ContinuousLinearMap.id ℝ B =
        ∫ s in (0 : ℝ)..t, (D s (ũ z s)).comp (Φ z s) := by
      rw [hΦ z t ht]; abel
    rw [heq]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => (D s (ũ z s)).comp (Φ z s)) (C := L * Real.exp (L * t)) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
        calc ‖(D s (ũ z s)).comp (Φ z s)‖ ≤ ‖D s (ũ z s)‖ * ‖Φ z s‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ L * Real.exp (L * t) := by
              refine mul_le_mul (hF.bound _ _) ((hn s (hsub hs')).trans
                (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL))) (norm_nonneg _) hL)
    refine this.trans (le_of_eq ?_)
    rw [sub_zero, abs_of_nonneg ht.1]; ring
  · intro p hp
    obtain ⟨t₀, z₀⟩ := p
    obtain ⟨ε, hε, hb⟩ := hF.linearized_unif hT hũ' hΦc hΦb hΦ z₀
    have hc0 : Continuous (Φ z₀) := hΦc z₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun p : ℝ × B => ε p.2 + ‖Φ z₀ p.1 - Φ z₀ t₀‖)
      (Eventually.of_forall fun p => norm_nonneg _) ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun p hp' => ?_
      calc ‖Φ p.2 p.1 - Φ z₀ t₀‖ ≤ ‖Φ p.2 p.1 - Φ z₀ p.1‖ + ‖Φ z₀ p.1 - Φ z₀ t₀‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε p.2 + ‖Φ z₀ p.1 - Φ z₀ t₀‖ := add_le_add (hb p.2 p.1 hp'.1) le_rfl
    · have h1 : Tendsto (fun p : ℝ × B => ε p.2) (𝓝[Icc 0 T ×ˢ univ] (t₀, z₀)) (𝓝 0) :=
        (hε.comp (continuous_snd.tendsto (t₀, z₀))).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun p : ℝ × B => ‖Φ z₀ p.1 - Φ z₀ t₀‖)
          (𝓝[Icc 0 T ×ˢ univ] (t₀, z₀)) (𝓝 0) := by
        have : Continuous (fun p : ℝ × B => ‖Φ z₀ p.1 - Φ z₀ t₀‖) := by
          have := hc0; fun_prop
        simpa using (this.tendsto (t₀, z₀)).mono_left nhdsWithin_le_nhds
      simpa using h1.add h2

end KineticRiesz.Impl.Holtsmark
