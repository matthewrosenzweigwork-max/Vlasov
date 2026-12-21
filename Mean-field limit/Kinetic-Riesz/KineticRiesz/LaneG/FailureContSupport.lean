module

public import KineticRiesz.Impl.LaneA.LocalSupport
public import KineticRiesz.Impl.LaneA.LocalFlowLiouville
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.freeFlow
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# th:failure, node F19a: the continuum test integral at time one (source l.6152-6158)

"for sufficiently small `λ` the continuum solution from eq:fixed at time one is supported in
position in a fixed small neighborhood of the first set ... Choose `φ ∈ C_c^∞` ... equal to one
there", and l.6808 "The continuum expectation is one by the choice following eq:fixed."

For a solution `f` on `[0,1]` from `fc` and a characteristic flow `Φ` within `ε` of the free flow
at time one (lem:local clause (3b) provides both), every bounded measurable `φ₀` that equals one on
the `ε`-neighbourhood of the free-flight time-one positions `x + v`, `(x, v) ∈ supp fc`, has
`∫ φ₀ ρ_{f 1} = 1`.

Route (reuse, provenance: lane A staged `LocalSupport` L9 setup, `const_along`, `kin_isSmoothBddField`,
`flow_smooth`, `kinFlow_measurePreserving`; lane D staged `FieldPackage`, `TimeCont`): the kinetic
flow `Y` of the extended field is measure preserving (Liouville), `f 1 ∘ Y 1 = fc` (transport), and
`Y = Φ` on `[0,1]` (ODE uniqueness, Lipschitz field). Then change variables by `Y 1` and use Fubini.
Proof-internal helper; no frozen statement; no lem:local input.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set MeasureTheory Filter Topology
open scoped ContDiff NNReal
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- F19a: the continuum test integral at time one equals one. -/
theorem integral_test_spatialDensity_eq_one {s κ ε : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsProbDensity fc) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ fc 0 1 f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f 0 1 Φ) (hclose : ∀ z, ‖Φ 1 z - freeFlow 1 z‖ < ε)
    {φ₀ : Pos d → ℝ} (hφm : Measurable φ₀) (hφb : ∀ x, |φ₀ x| ≤ 1)
    (hφ1 : ∀ z, fc z ≠ 0 → ∀ x, ‖x - (z.1 + z.2)‖ < ε → φ₀ x = 1) :
    ∫ x, φ₀ x * spatialDensity (f 1) x = 1 := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) fc 0 1 f := hf
  have hab : (0 : ℝ) < 1 := one_pos
  have hsl : ∀ i : Icc (0 : ℝ) 1, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i =>
    KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) 1) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  set F : ℝ → Pos d → Pos d := fun t => rieszFieldSmooth s (f (projIcc 0 1 hab.le t)) with hFdef
  have hFs : ∀ t, ContDiff ℝ ∞ (F t) := fun t =>
    KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs hsl hdec
      (projIcc 0 1 hab.le t)
  have hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C := fun j => by
    obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth
      hs hsl hdec j
    exact ⟨B, fun t x => hB _ x⟩
  have hFJ : IsJC F := ⟨hFs, fun j =>
    KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hab
      hf'.smooth hf'.decay j⟩
  have hFt : ∀ t ∈ Icc (0 : ℝ) 1, F t = rieszFieldSmooth s (f t) := fun t ht => by
    simp only [hFdef, projIcc_of_mem hab.le ht]
  set H : ℝ → Phase d → Phase d := fun t p => (p.2, κ • F t p.1) with hHdef
  have hH : IsSmoothBddField H := kin_isSmoothBddField hFJ hFb κ
  obtain ⟨Y, Yi, hYeq, -, hinv, hYs, hYc, -, -, -, -⟩ := flow_smooth hH
  have hYJ : IsJC Y := ⟨fun t => (hYs t).1, hYc⟩
  have hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) := hH.isJC.continuous
  have hcurv : ∀ w, Continuous (fun u => H u (Y u w)) := fun w =>
    hHc.comp (continuous_id.prodMk (hYJ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hderiv : ∀ w u, HasDerivAt (fun u => Y u w) (H u (Y u w)) u := fun w u => by
    have h := ((hcurv w).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add w
    have e : (fun u => Y u w) = fun u => w + ∫ r in (0 : ℝ)..u, H r (Y r w) :=
      funext fun u => hYeq u w
    rw [e]
    exact h
  have hY0 : ∀ w, Y 0 w = w := fun w => by
    rw [hYeq 0 w, intervalIntegral.integral_same, add_zero]
  -- transport: `f 1 ∘ Y 1 = fc`
  have hEq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z', HasDerivWithinAt (fun u' => f u' z')
      (-(fderiv ℝ (f u) z' (H u z'))) (Icc 0 1) u := fun u hu z' => by
    have h := hf'.equation u hu z'
    simpa [H, hFt u hu] using h
  have htr : ∀ w, f 1 (Y 1 w) = fc w := fun w => by
    have h1 := const_along hab hf'.smooth hEq (hderiv w) 1 ⟨zero_le_one, le_rfl⟩
    rw [h1, hY0, hf'.initial]
  -- bounds and Lipschitz constants of the force
  obtain ⟨C0, hC0⟩ := hFb 0
  obtain ⟨C1, hC1⟩ := hFb 1
  have hFbd : ∀ t x, ‖F t x‖ ≤ C0 := fun t x => by
    simpa only [norm_iteratedFDeriv_zero] using hC0 t x
  have hFlip : ∀ t, LipschitzWith (Real.toNNReal C1) (F t) := fun t =>
    lipschitzWith_of_nnnorm_fderiv_le ((hFs t).differentiable (by simp)) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      rw [← norm_iteratedFDeriv_one]
      exact (hC1 t x).trans (Real.le_coe_toNNReal C1)
  have hκLip : ∀ t, LipschitzWith (‖κ‖₊ * Real.toNNReal C1) (fun x => κ • F t x) := fun t =>
    (lipschitzWith_smul κ).comp (hFlip t)
  have hHLip : ∀ t, LipschitzWith (max 1 (‖κ‖₊ * Real.toNNReal C1)) (H t) := fun t => by
    have h1 : LipschitzWith 1 (fun p : Phase d => p.2) := LipschitzWith.prod_snd
    have h2 : LipschitzWith (‖κ‖₊ * Real.toNNReal C1) (fun p : Phase d => κ • F t p.1) := by
      have := (hκLip t).comp (LipschitzWith.prod_fst (α := Pos d) (β := Pos d))
      rw [mul_one] at this
      exact this
    exact h1.prodMk h2
  -- `Y = Φ` on `[0,1]`
  have hYΦ : ∀ w, Y 1 w = Φ 1 w := fun w => by
    have hΦd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => Φ u w) (H t (Φ t w)) (Icc 0 1) t :=
      fun t ht => by
        have h := hΦ.2 w t ht
        simpa [H, hFt t ht] using h
    have hEqOn := ODE_solution_unique_of_mem_Icc_right (v := H) (s := fun _ => univ)
      (K := max 1 (‖κ‖₊ * Real.toNNReal C1)) (f := fun u => Y u w) (g := fun u => Φ u w)
      (fun t _ => (hHLip t).lipschitzOnWith)
      (fun t _ => (hderiv w t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv w t).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      (fun t ht => (hΦd t ht).continuousWithinAt)
      (fun t ht => (hΦd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun _ _ => mem_univ _)
      (by simp only [hY0, hΦ.1 w])
    exact hEqOn ⟨zero_le_one, le_rfl⟩
  -- Liouville for `Y 1`
  have hMP : MeasurePreserving (Y 1) volume volume := by
    refine kinFlow_measurePreserving (F := fun t x => κ • F t x)
      ((continuous_const (y := κ)).smul hFJ.continuous)
      (fun _ => ⟨‖κ‖₊ * Real.toNNReal C1, fun t _ => hκLip t⟩)
      (fun _ => ⟨‖κ‖₊ * Real.toNNReal C0, fun t _ x => ?_⟩)
      (fun z => hYJ.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t z => hYeq t z) 1
    rw [norm_smul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((hFbd t x).trans (Real.le_coe_toNNReal C0)) (norm_nonneg _)
  let e : Phase d ≃ᵐ Phase d :=
    { toFun := Y 1
      invFun := Yi 1
      left_inv := (hinv 1).1
      right_inv := (hinv 1).2
      measurable_toFun := (hYs 1).1.continuous.measurable
      measurable_invFun := (hYs 1).2.continuous.measurable }
  have he : (e : Phase d → Phase d) = Y 1 := rfl
  have hmp : MeasurePreserving e volume volume := by rw [he]; exact hMP
  -- integrability of `f 1`
  have hf1c : Continuous (f 1) := (hsl ⟨1, zero_le_one, le_rfl⟩).continuous
  have hcomp : (f 1 ∘ e) = fc := funext fun w => htr w
  have hf1i : Integrable (f 1) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding, hcomp]
    exact hfc.2.1
  have hint : Integrable (fun z : Phase d => φ₀ z.1 * f 1 z) :=
    hf1i.bdd_mul (c := 1) (hφm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hφb _)
  -- the chain of integrals
  have h1 : ∫ x, φ₀ x * spatialDensity (f 1) x = ∫ z : Phase d, φ₀ z.1 * f 1 z := by
    rw [Measure.volume_eq_prod, integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [spatialDensity]
    rw [integral_const_mul]
  have h2 : ∫ z : Phase d, φ₀ z.1 * f 1 z = ∫ w : Phase d, φ₀ (e w).1 * f 1 (e w) :=
    (hmp.integral_comp' (fun z : Phase d => φ₀ z.1 * f 1 z)).symm
  have h3 : ∫ w : Phase d, φ₀ (e w).1 * f 1 (e w) = ∫ w : Phase d, fc w := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show φ₀ (Y 1 w).1 * f 1 (Y 1 w) = fc w
    rw [htr w]
    by_cases hw : fc w = 0
    · rw [hw, mul_zero]
    · have hlt : ‖(Y 1 w).1 - (w.1 + w.2)‖ < ε := by
        have hfst : (Y 1 w).1 - (w.1 + w.2) = (Φ 1 w - freeFlow 1 w).1 := by
          rw [hYΦ w]; simp [freeFlow]
        rw [hfst]
        exact lt_of_le_of_lt (norm_fst_le _) (hclose w)
      rw [hφ1 w hw _ hlt, one_mul]
  rw [h1, h2, h3]
  exact hfc.2.2

end KineticRiesz.Impl.LaneG.Failure
