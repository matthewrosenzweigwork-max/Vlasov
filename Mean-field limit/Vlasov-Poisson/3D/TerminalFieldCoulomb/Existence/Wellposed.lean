import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.Phase
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.DensityLaw
import TerminalFieldCoulomb.Frozen.PairForce
import TerminalFieldCoulomb.Frozen.NullSetsSigma
import TerminalFieldCoulomb.Frozen.LaunchFiltration
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Frozen.IsGlobalCollisionFreeSolution
import TerminalFieldCoulomb.Frozen.PathwiseUnique
import TerminalFieldCoulomb.Existence.NonExplosion
import TerminalFieldCoulomb.Existence.InitialData
import TerminalFieldCoulomb.Existence.Bridge
import TerminalFieldCoulomb.Existence.Uniqueness

/-!
# Global collision-free well-posedness of `eq:system` (supporting estimate `wellposed_full`)

Source: manuscript the corresponding source passage (`eq:system`), the corresponding source passage (energy identity, global collision-free strong
existence, local pathwise uniqueness off the diagonals).

Assembly: D4 bridge (`exists_brownianFiltration`) → collision-free initial datum
(`ae_noColl_init`, modified on a null set) → maximal strong solution on the collision-free set
(`HRS.exists_sde_solution_maximal`) → a.s. infinite lifetime (`ae_lifetime_eq_top`, energy
identity) → frozen solution (paths replaced by `0` on the null set where the lifetime is finite)
→ pathwise uniqueness (`pathwiseUnique_of_ae_continuous`).
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- A collision-free reference phase point. -/
noncomputable def refPoint (N : ℕ) : PS N := (fun i => EuclideanSpace.single 0 (i : ℝ), 0)

theorem refPoint_mem (N : ℕ) : refPoint N ∈ noColl N := by
  intro i j hij heq
  have := congrArg (fun x : Space => x 0) heq
  simp only [refPoint, PiLp.single_apply, ite_true] at this
  exact hij (Fin.ext (by exact_mod_cast this))

theorem setOf_eq_top_eq {Ω : Type*} (τ : Ω → WithTop ℝ) :
    {ω | τ ω = ⊤} = ⋂ n : ℕ, {ω | τ ω ≤ ((n : ℝ) : WithTop ℝ)}ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  constructor
  · intro h n hn
    rw [h] at hn
    exact WithTop.coe_ne_top (top_le_iff.1 hn)
  · intro h
    by_contra hne
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hne
    exact h ⌈c⌉₊ (by rw [← hc]; exact WithTop.coe_le_coe.2 (Nat.le_ceil c))

/-- Existence half of the well-posedness conjunct. -/
theorem exists_globalCollisionFreeSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) (ν : ℝ) (hν : 0 < ν) (f₀ : Phase → ℝ)
    (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
    (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    ∃ X V, IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V := by
  classical
  obtain ⟨W', hW'm, hae, hBF, hle⟩ := exists_brownianFiltration hL
  set ℱ := HRS.generatedFiltration P (fun ω => ((X₀ ω, V₀ ω) : PS N)) hL.1 W' hW'm with hℱ
  set Y0 : Ω → PS N := fun ω => (X₀ ω, V₀ ω) with hY0def
  have hY0 : ∀ t : ℝ, Measurable[ℱ t] Y0 :=
    HRS.generatedFiltration_measurable_init P _ hL.1 W' hW'm
  set Y₀ : Ω → PS N := fun ω => if Y0 ω ∈ noColl N then Y0 ω else refPoint N with hY₀def
  have hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀ := fun t =>
    Measurable.ite (hY0 t (isOpen_noColl N).measurableSet) (hY0 t) measurable_const
  have hY₀U : ∀ ω, Y₀ ω ∈ noColl N := fun ω => by
    show (if Y0 ω ∈ noColl N then Y0 ω else refPoint N) ∈ noColl N
    by_cases h : Y0 ω ∈ noColl N
    · simp [h]
    · simp [h, refPoint_mem N]
  have hY₀ae : ∀ᵐ ω ∂P, Y₀ ω = Y0 ω := by
    filter_upwards [ae_noColl_init hL] with ω h
    simp only [hY₀def, hY0def] at h ⊢
    simp [h]
  obtain ⟨τ, Y, hτ, -, hsol, hYU, -, hmax⟩ := HRS.exists_sde_solution_maximal hBF (noColl N)
    (isOpen_noColl N) (drift N) (isLocLipschitzDrift_drift N) (noiseVec N ν) Y₀ hY₀ hY₀U
  have hτtop : ∀ᵐ ω ∂P, τ ω = ⊤ := ae_lifetime_eq_top hBF hν.le hY₀ hY₀U hmax
  set G : Set Ω := {ω | τ ω = ⊤} with hGdef
  have hGm : MeasurableSet G := by
    rw [hGdef, setOf_eq_top_eq]
    exact MeasurableSet.iInter fun n => (ℱ.le _ _ (hτ n)).compl
  have hGc : P Gᶜ = 0 := ae_iff.1 hτtop
  have hGl : ∀ t : ℝ≥0, MeasurableSet[launchFiltration P X₀ V₀ W t] G := by
    intro t
    have h1 : MeasurableSet[nullSetsSigma P] Gᶜ := nullSetsSigma_measurableSet P hGm.compl hGc
    have h2 : MeasurableSet[launchFiltration P X₀ V₀ W t] Gᶜ :=
      (le_sup_right : nullSetsSigma P ≤ launchFiltration P X₀ V₀ W t) _ h1
    exact compl_compl G ▸ h2.compl
  have hYcont : ∀ ω ∈ G, Continuous fun t : ℝ≥0 => Y t ω := by
    intro ω hω
    refine continuous_of_continuousOn_Icc fun t ht => hsol.cont ω t ht ?_
    rw [show τ ω = ⊤ from hω]; exact WithTop.coe_lt_top t
  refine ⟨fun t ω => if ω ∈ G then (Y t ω).1 else 0, fun t ω => if ω ∈ G then (Y t ω).2 else 0,
    fun t => ?_, fun ω i => ?_, ?_, ?_, ?_⟩
  · -- adaptedness
    have e : (fun ω => ((if ω ∈ G then (Y t ω).1 else 0 : Cfg N),
        (if ω ∈ G then (Y t ω).2 else 0 : Cfg N))) = fun ω => if ω ∈ G then Y t ω else 0 := by
      funext ω; by_cases h : ω ∈ G <;> simp [h]
    rw [e]
    exact Measurable.ite (hGl t) ((hsol.adapted (t : ℝ)).mono (hle t) le_rfl) measurable_const
  · -- continuity of every path
    by_cases h : ω ∈ G
    · simp only [h, ite_true]
      exact ⟨(continuous_apply i).comp (continuous_fst.comp (hYcont ω h)),
        (continuous_apply i).comp (continuous_snd.comp (hYcont ω h))⟩
    · simp only [h, ite_false]
      exact ⟨continuous_const, continuous_const⟩
  · -- initial values
    filter_upwards [hτtop, hY₀ae] with ω h1 h2
    have h : ω ∈ G := h1
    simp only [h, ite_true, NNReal.coe_zero, hsol.init ω, h2, hY0def, and_self]
  · -- no collision
    filter_upwards [hτtop] with ω h1
    have h : ω ∈ G := h1
    intro t i j hij
    simp only [h, ite_true]
    exact hYU ω t t.2 (by rw [h1]; exact WithTop.coe_lt_top _) i j hij
  · -- the equation
    filter_upwards [hτtop, hsol.isPathSolution, hae] with ω h1 h2 h3
    have h : ω ∈ G := h1
    have ew : (fun t => W' t ω) = noisePath (fun t i => W i t ω) := funext h3
    rw [h1, ew] at h2
    have hF := frozenEq_of_isPathSolution h2
    have eX : (fun t : ℝ≥0 => if ω ∈ G then (Y t ω).1 else 0) = fun t : ℝ≥0 => (Y t ω).1 := by
      funext t; simp [h]
    have eV : (fun t : ℝ≥0 => if ω ∈ G then (Y t ω).2 else 0) = fun t : ℝ≥0 => (Y t ω).2 := by
      funext t; simp [h]
    show FrozenEq N ν (fun t : ℝ≥0 => if ω ∈ G then (Y t ω).1 else 0)
      (fun t : ℝ≥0 => if ω ∈ G then (Y t ω).2 else 0) (fun t i => W i t ω)
    rw [eX, eV]
    exact hF

/-- **Well-posedness of `eq:system`** (supporting estimate `wellposed_full`): global collision-free strong
existence and pathwise uniqueness, for every `N ≥ 1` and every `ν > 0`, under the standard launch. -/
theorem wellposed_eqSystem {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (N : ℕ) (hN : 1 ≤ N) (ν : ℝ) (hν : 0 < ν)
    (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) (X₀ V₀ : Ω → Fin N → Space)
    (W : Fin N → ℝ≥0 → Ω → Space) (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    (∃ X V, IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) ∧ PathwiseUnique P N ν X₀ V₀ W := by
  -- `N ≥ 1` and the `C¹_c` regularity of `f₀` are not needed for well-posedness: only `ν > 0`
  -- (in fact `ν ≥ 0`), the law `densityLaw f₀` and the independence structure of the launch.
  refine ⟨exists_globalCollisionFreeSolution P N ν hν f₀ X₀ V₀ W hL,
    pathwiseUnique_of_ae_continuous P N ν X₀ V₀ W ?_⟩
  obtain ⟨W', hW'm, hae, hBF, -⟩ := exists_brownianFiltration hL
  filter_upwards [hae] with ω hω
  have e : (fun t => noisePath (fun t i => W i t ω) t) = fun t => W' t ω :=
    funext fun t => (hω t).symm
  rw [e]
  exact hBF.cont ω

end TerminalFieldCoulomb.Existence
