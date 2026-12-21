module

public import KineticRiesz.Pro.ThMainVelocity
public import KineticRiesz.Pro.ThMainPush
public import KineticRiesz.Pro.ThMainPosition
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

theorem mesh (hs : 0 ≤ s) (hR : 0 < R) (hε : 0 < ε)
    (hK : ∀ t : Icc (0:ℝ) T, ∀ z, f z ≠ 0 → ‖Φ t z‖ ≤ R)
    (hU : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t u : Icc (0:ℝ) T,
        dist t u < δ → ∀ z, f z ≠ 0 → ‖Φ t z - Φ u z‖ ≤ η)
    {E : ℝ} (htr : ∀ t : Icc (0:ℝ) T, ∃ r, 0 < r ∧ r ≤ 2*R ∧
      Tendsto (fun N => P N {Z | trEnergy s r (2*R) (Φ t ∘ Z) < E - ε})
        atTop (𝓝 0))
    (ha : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun N => P N {Z | η ≤ avgPath s T Φ Z})
      atTop (𝓝 0)) :
    ∃ A : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (A N)) ∧
      Tendsto (fun N => P N (A N)) atTop (𝓝 0) ∧
      ∀ N, 0 < N → ∀ Z : Config d N, NoCollision Z → (∀ i, f (Z i) ≠ 0) →
        Z ∉ A N → ∀ t : Icc (0:ℝ) T,
          velAt s T Φ Z t ≤ 4 * |particleEnergy s Z - E| + 5 * ε := by
  classical
  choose ρ hρ hρ' ht using htr
  have hsmall (t : Icc (0:ℝ) T) :
      ∃ δ : ℝ, 0 < δ ∧ 4*(2*R + 4*ρ t^(-s-1))*δ + 2*δ^2 ≤ ε := by
    have hc : Continuous (fun δ : ℝ => 4*(2*R + 4*ρ t^(-s-1))*δ + 2*δ^2) := by fun_prop
    have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), 4*(2*R + 4*ρ t^(-s-1))*δ + 2*δ^2 < ε :=
      (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and hh).exists
    exact ⟨δ,hδ,h.le⟩
  choose δ hδ hδ' using hsmall
  choose r hr hr' using fun t => hU (δ t) (hδ t)
  let U := fun t : Icc (0:ℝ) T => Metric.ball t (r t)
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun t _ => mem_iUnion.2 ⟨t,Metric.mem_ball_self (hr t)⟩)
  let B := fun t : Icc (0:ℝ) T => fun N =>
    {Z : Config d N | ENNReal.ofReal (δ t) ≤ avgPath s T Φ Z} ∪
    {Z : Config d N | trEnergy s (ρ t) (2*R) (Φ t ∘ Z) < E - ε}
  have hB (t : Icc (0:ℝ) T) : Tendsto (fun N => P N (B t N)) atTop (𝓝 0) := by
    have hh := (ha _ (ENNReal.ofReal_pos.mpr (hδ t))).add (ht t)
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
      (fun N => measure_union_le _ _)


  let C (N) := ⋃ t ∈ J, B t N
  refine ⟨fun N => toMeasurable (P N) (C N), fun _ => measurableSet_toMeasurable _ _, ?_, ?_⟩
  · have hsum := tendsto_finsetSum J (fun t _ => hB t)
    simp only [Finset.sum_const_zero] at hsum
    simp only [measure_toMeasurable]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      (fun N => measure_biUnion_finset_le J _)
  intro N hN Z hZ hpos hnot u
  obtain ⟨t, htJ, hut⟩ := mem_iUnion₂.mp (hJ (mem_univ u))
  have hh : Z ∉ B t N := fun h => hnot
    (subset_toMeasurable _ _ (mem_iUnion₂.mpr ⟨t, htJ,h⟩))
  have h1 : avgPath s T Φ Z < ENNReal.ofReal (δ t) := lt_of_not_ge (fun h => hh (Or.inl h))
  have h2 : E - ε ≤ trEnergy s (ρ t) (2*R) (Φ t ∘ Z) := le_of_not_gt (fun h => hh (Or.inr h))
  exact vel_good (t:=t) (u:=u) hs hR (hρ t) (hρ' t) hN hZ
    (fun i => hK t _ (hpos i)) (fun i => hr' t u t hut _ (hpos i))
    (hδ' t) h1 h2

#print axioms mesh

