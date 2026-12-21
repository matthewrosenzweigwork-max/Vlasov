module

public import KineticRiesz.Impl.LaneH.RemStab.FieldTime
public import KineticRiesz.Impl.LaneH.RemStab.PhaseField
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Lane H checked helper: rem:stability node RS4, part c0 (the cut-off external field is `JC`)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: D (N1 of Workers/D/REVIEW_H_RS4ab.md), C (rem:stability).
Source: rem:stability l.9840-9845, l.9884 (an external field given on a neighborhood of the reference support, cut off
smoothly there). Consumer: RS4-c2 (`StepMember`), which feeds `l4_step_ext` the hypotheses `JC X` and the global bounds
of `X` for `X t x = χ x • G t x` (clamped in time).
* `continuousOn_iteratedFDeriv_of_bdd_vec`: the vector-valued version of RS3b-i `continuousOn_iteratedFDeriv_of_bdd`
  (scalar), by components in an orthonormal basis (`x = ∑ ⟪b i, x⟫ b i`).
* `cutoff_smul_contDiff`: `χ • G t` is `C^∞` on the whole space when `G t ∈ C^∞(U)` and `tsupport χ ⊆ U`.
* `cutoff_smul_bdd`: uniform bounds of all derivatives of `χ • G t` (Leibniz inside `U`, zero outside).
* `cutoff_smul_continuousOn`: joint continuity of `(t, x) ↦ χ x • G t x` on `Icc a b × univ`, from the pointwise-in-`t`
  continuity (rem:stability `hGt`) and the uniform Lipschitz bound in `x` (staged `cutoff_smul_lipschitz`).
* `cutoff_smul_jc`: joint continuity of every derivative on `Icc a b × univ`.
The hypotheses are those of `rem_stability_cutoff` v5 (`hGx`, `hGt`, `hGbd`) at one index `j`.
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Filter Topology KineticRiesz
open scoped NNReal

section Vec

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem eq_sum_toSpanSingleton_inner (v : V) :
    v = ∑ i, ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ V i)
      (innerSL ℝ (stdOrthonormalBasis ℝ V i) v) := by
  simp only [ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply]
  exact ((stdOrthonormalBasis ℝ V).sum_repr' v).symm

/-- Vector-valued version of `continuousOn_iteratedFDeriv_of_bdd`. -/
theorem continuousOn_iteratedFDeriv_of_bdd_vec {a b : ℝ} {X : ℝ → E → V}
    (hsm : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t))
    (hcont : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ univ))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ‖iteratedFDeriv ℝ j (X t) z‖ ≤ C) (m : ℕ) :
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ m (X p.1) p.2) (Icc a b ×ˢ univ) := by
  set B := stdOrthonormalBasis ℝ V with hBdef
  set P : Fin (Module.finrank ℝ V) → (V →L[ℝ] ℝ) := fun i => innerSL ℝ (B i) with hP
  set L : Fin (Module.finrank ℝ V) → (ℝ →L[ℝ] V) :=
    fun i => ContinuousLinearMap.toSpanSingleton ℝ (B i) with hL
  have hm : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n =>
    WithTop.coe_le_coe.2 le_top
  -- scalar components
  have hcomp : ∀ i, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ m (fun y => P i (X p.1 y)) p.2)
      (Icc a b ×ˢ univ) := fun i =>
    continuousOn_iteratedFDeriv_of_bdd (F := fun t y => P i (X t y))
      (fun t ht => (P i).contDiff.comp (hsm t ht)) ((P i).continuous.comp_continuousOn hcont)
      (fun j => by
        obtain ⟨C, hC⟩ := hb j
        refine ⟨‖P i‖ * C, fun t ht z => ?_⟩
        have h := (P i).norm_iteratedFDeriv_comp_left (f := X t) (x := z) (n := j)
          ((hsm t ht).contDiffAt) (hm j)
        exact h.trans (mul_le_mul_of_nonneg_left (hC t ht z) (norm_nonneg _))) m
  have heq : ∀ p ∈ Icc a b ×ˢ (univ : Set E), iteratedFDeriv ℝ m (X p.1) p.2 =
      ∑ i, ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => E) ℝ V (L i)
        (iteratedFDeriv ℝ m (fun y => P i (X p.1 y)) p.2) := by
    intro p hp
    have hs := hsm p.1 hp.1
    have e : X p.1 = fun y => ∑ i, L i (P i (X p.1 y)) := funext fun y => eq_sum_toSpanSingleton_inner _
    conv_lhs => rw [e]
    rw [iteratedFDeriv_sum (f := fun i y => L i (P i (X p.1 y))) (u := Finset.univ) (fun i _ => ((L i).contDiff.comp ((P i).contDiff.comp hs)).of_le (hm m))]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.compContinuousMultilinearMapL_apply]
    exact (L i).iteratedFDeriv_comp_left ((P i).contDiff.comp hs).contDiffAt (hm m)
  refine ContinuousOn.congr ?_ heq
  exact continuousOn_finsetSum _ fun i _ => (ContinuousLinearMap.continuous _).comp_continuousOn (hcomp i)

end Vec

variable {d : ℕ}

theorem cutoff_smul_contDiff {U : Set (Pos d)} (hU : IsOpen U) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχU : tsupport χ ⊆ U) {g : Pos d → Pos d}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => χ x • g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hg x hx).contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (hχU h)
    have hev : (fun x => χ x • g x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      simp only [Pi.zero_apply] at hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Uniform bounds of every derivative of `χ • G t` (`G t` bounded with all derivatives on `U`). -/
theorem cutoff_smul_bdd {U : Set (Pos d)} (hU : IsOpen U) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {S : Set ℝ} {G : ℝ → Pos d → Pos d} (hGx : ∀ t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G t) U)
    (hGbd : ∀ k : ℕ, ∃ C : ℝ, ∀ t ∈ S, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G t) x‖ ≤ C) (n : ℕ) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ x, ‖iteratedFDeriv ℝ n (fun x => χ x • G t x) x‖ ≤ C := by
  have hm : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  choose Cg hCg using hGbd
  have hA : ∀ i : ℕ, ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ A := fun i =>
    (hχ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv i)
  choose A hAx using hA
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |A i| * |Cg (n - i)|, fun t ht x => ?_⟩
  by_cases hx : x ∈ U
  · have hu : UniqueDiffOn ℝ U := hU.uniqueDiffOn
    have h := norm_iteratedFDerivWithin_smul_le (hχ.contDiffOn (s := U)) (hGx t) hu hx hm
    rw [iteratedFDerivWithin_of_isOpen n hU hx] at h
    refine h.trans (Finset.sum_le_sum fun i hi => ?_)
    rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (n - i) hU hx]
    gcongr
    · exact (hAx i x).trans (le_abs_self _)
    · exact (hCg (n - i) t ht x hx).trans (le_abs_self _)
  · have hx' : x ∉ tsupport χ := fun h => hx (hχU h)
    have hev : (fun x => χ x • G t x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      simp only [Pi.zero_apply] at hy
      simp [hy]
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact Finset.sum_nonneg fun i _ => by positivity

/-- Joint continuity of `(t, x) ↦ χ x • G t x` from continuity in `t` and the uniform Lipschitz bound in `x`. -/
theorem cutoff_smul_continuousOn {U : Set (Pos d)} (hU : IsOpen U) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {a b : ℝ} {G : ℝ → Pos d → Pos d} (hGx : ∀ t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G t) U)
    (hGt : ∀ x ∈ U, Continuous (fun t => G t x))
    (hGbd : ∀ k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G t) x‖ ≤ C) :
    ContinuousOn (Function.uncurry fun t x => χ x • G t x) (Icc a b ×ˢ univ) := by
  obtain ⟨A, B, hA, hB, hlip⟩ := cutoff_smul_lipschitz hU hχ hχc hχU
  obtain ⟨C0, hC0⟩ := hGbd 0
  obtain ⟨C1, hC1⟩ := hGbd 1
  set K : ℝ≥0 := (A * |C1| + B * |C0|).toNNReal with hK
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith'
    (fun p : ℝ × Pos d => χ p.2 • G p.1 p.2) K (fun t ht => ?_) (fun x _ => ?_)
  · refine (hlip (G t) |C0| |C1| (abs_nonneg _) (abs_nonneg _) (hGx t) (fun x hx => ?_)
      (fun x hx => ?_)).lipschitzOnWith
    · have := hC0 t ht x hx
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_abs_self _)
    · rw [← norm_iteratedFDeriv_one]
      exact (hC1 t ht x hx).trans (le_abs_self _)
  · by_cases hx : x ∈ U
    · exact ((hGt x hx).const_smul (χ x)).continuousOn
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)
      simp only [hχx, zero_smul]
      exact continuousOn_const

/-- **RS4-c0.** Every derivative of the cut-off external field is jointly continuous on `Icc a b × univ`. -/
theorem cutoff_smul_jc {U : Set (Pos d)} (hU : IsOpen U) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {a b : ℝ} {G : ℝ → Pos d → Pos d} (hGx : ∀ t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G t) U)
    (hGt : ∀ x ∈ U, Continuous (fun t => G t x))
    (hGbd : ∀ k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G t) x‖ ≤ C) (m : ℕ) :
    ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ m (fun x => χ x • G p.1 x) p.2)
      (Icc a b ×ˢ univ) :=
  continuousOn_iteratedFDeriv_of_bdd_vec (X := fun t x => χ x • G t x)
    (fun t _ => cutoff_smul_contDiff hU hχ hχU (hGx t))
    (cutoff_smul_continuousOn hU hχ hχc hχU hGx hGt hGbd)
    (cutoff_smul_bdd hU hχ hχc hχU hGx hGbd) m

end KineticRiesz.Impl.LaneH.RemStab
