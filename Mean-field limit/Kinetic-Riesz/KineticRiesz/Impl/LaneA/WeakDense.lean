module
public import KineticRiesz.Impl.LaneA.WeakStability
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

open Metric TopologicalSpace

theorem countable_ball (R : ℕ) :
    ∃ U : ℕ → X → X, (∀ n, ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n)) ∧
    ∀ f : X → X, ContDiff ℝ ∞ f → Function.support f ⊆ closedBall (0 : X) R →
    ∀ ε : ℝ, 0 < ε → ∃ n, ∀ z, dist (U n z) (f z) < ε := by
  let B := closedBall (0 : X) R
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S := { g : C(B,X) | ∃ f : X → X, ContDiff ℝ ∞ f ∧
    Function.support f ⊆ B ∧ ∀ x : B, g x = f x }
  have : Nonempty S := ⟨⟨0,fun _ => (0 : X),contDiff_const,by simp,fun _ => rfl⟩⟩
  let D := denseSeq S
  choose U hc hs he using fun n => (D n).property
  have hu (n) : HasCompactSupport (U n) :=
    exists_compact_iff_hasCompactSupport.mp ⟨B,isCompact_closedBall _ _,fun z hz =>
      Classical.byContradiction fun h => hz (hs n h)⟩
  refine ⟨U,fun n => ⟨hc n,hu n⟩,?_⟩
  intro f hf hsupp ε hε
  let g : S := ⟨⟨_,hf.continuous.comp continuous_subtype_val⟩,f,hf,hsupp,fun _ => rfl⟩
  obtain ⟨n,hn⟩ := (denseRange_denseSeq S).exists_dist_lt g hε
  refine ⟨n,fun z => ?_⟩
  by_cases hz : z ∈ B
  · have h := ContinuousMap.dist_apply_le_dist (f := g.val) (g := (D n).val) (⟨z,hz⟩ : B)
    rw [he] at h
    rw [dist_comm]
    exact h.trans_lt hn
  have h1 : U n z = 0 := Classical.byContradiction fun h => hz (hs n h)
  have h2 : f z = 0 := Classical.byContradiction fun h => hz (hsupp h)
  rwa [h1,h2,dist_self]

theorem countable_approx :
    ∃ U : ℕ → X → X, (∀ n, ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n)) ∧
    ∀ f : X → X, Continuous f → HasCompactSupport f →
    ∀ ε : ℝ, 0 < ε → ∃ n, ∀ z, dist (U n z) (f z) < ε := by
  choose U hu hd using fun n => countable_ball (X := X) n
  refine ⟨fun k => U k.unpair.1 k.unpair.2,fun k => hu _ _,?_⟩
  intro f hf hc ε hε
  obtain ⟨g,hg,hgf,hgs⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ => ε/2)
    continuous_const (fun _ => half_pos hε)
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨m,hm⟩ := exists_nat_ge R
  have hs := hgs.trans ((subset_tsupport f).trans (hR.trans (closedBall_subset_closedBall hm)))
  obtain ⟨n,hn⟩ := hd m g hg hs _ (half_pos hε)
  refine ⟨Nat.pair m n,fun z => ?_⟩
  simp only [Nat.unpair_pair]
  exact (dist_triangle _ (g z) _).trans_lt
    ((add_lt_add (hn z) (hgf z)).trans_eq (add_halves ε))

variable [MeasureSpace X] [BorelSpace X]

theorem countable_smooth : ∃ U : ℕ → X → X, SmoothFamily U := by
  obtain ⟨U,hu,hd⟩ := countable_approx (X := X)
  refine ⟨U,hu,?_⟩
  intro ρ hρ V hv ε hε
  obtain ⟨g,hc,herr,hg,hi⟩ := hv.exists_hasCompactSupport_integral_sub_le (show 0 < ε/2 from half_pos hε)
  let δ := ε/2 / (ρ.real univ + 1)
  have hp : 0 < δ := by unfold δ;positivity
  obtain ⟨n,hn⟩ := hd g hg hc δ hp
  refine ⟨n,?_⟩
  have hbound : (∫ z, dist (U n z) (V z) ∂ρ) ≤ ∫ z, δ + ‖V z - g z‖ ∂ρ := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => dist_nonneg)
      ((integrable_const _).add (hv.sub hi).norm)
    filter_upwards with z
    simp only [Pi.add_apply,Pi.sub_apply]
    exact (dist_triangle _ (g z) _).trans
      (add_le_add (hn z).le (by rw [dist_comm,dist_eq_norm_sub]))
  apply hbound.trans_lt
  rw [integral_add (integrable_const _) (show Integrable (fun z => ‖V z - g z‖) ρ from
      (hv.sub hi).norm),integral_const,smul_eq_mul]
  have hm : (ρ.real univ + 1) * δ = ε/2 := by unfold δ;field_simp
  linarith

end KineticRiesz.Impl.LaneA.WeakEnvelope
