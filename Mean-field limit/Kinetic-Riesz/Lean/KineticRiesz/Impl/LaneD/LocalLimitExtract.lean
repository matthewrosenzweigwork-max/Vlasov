module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# lem:local, node L5 (ε → 0), part F: extraction of a locally uniformly convergent subsequence (lane F)

Source: proof of lem:local, l.9776-9779 ("a subsequence converges locally uniformly").

`exists_subseq_tendstoUniformlyOn`: on a separable metric space, a sequence of real functions that is
uniformly bounded and uniformly Lipschitz has a subsequence that converges uniformly on every compact set.
Proof:
- on a countable dense set, sequential compactness of a countable product of compact intervals;
- everywhere, a Cauchy argument from the uniform Lipschitz bound;
- uniformly on compacts, through a finite net.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

/-- Uniformly bounded, uniformly Lipschitz sequences have a locally uniformly convergent subsequence. -/
theorem exists_subseq_tendstoUniformlyOn {u : ℕ → X → ℝ} {C Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hb : ∀ n x, |u n x| ≤ C) (hL : ∀ n x y, |u n x - u n y| ≤ Λ * dist x y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : X → ℝ,
      (∀ x y, |w x - w y| ≤ Λ * dist x y) ∧
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun n => u (φ n)) w atTop K := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDc.to_subtype
  let s : ℕ → (D → Icc (-C) C) := fun n i => ⟨u n i, abs_le.1 (hb n i)⟩
  obtain ⟨a, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq s
  have hD : ∀ i : D, Tendsto (fun n => u (φ n) i) atTop (𝓝 (a i : ℝ)) := fun i =>
    (continuous_subtype_val.tendsto _).comp ((continuous_apply i).tendsto _ |>.comp hlim)
  -- Cauchy everywhere
  have hcauchy : ∀ x, CauchySeq (fun n => u (φ n) x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.1 hDd x (ε / (4 * (Λ + 1))) (by positivity)
    have hc := (hD ⟨y, hyD⟩).cauchySeq
    rw [Metric.cauchySeq_iff'] at hc
    obtain ⟨N, hN⟩ := hc (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    simp only at h1
    rw [Real.dist_eq] at h1 ⊢
    have hxy : dist x y < ε / (4 * (Λ + 1)) := by rw [dist_comm]; exact Metric.mem_ball.1 hy
    have h2 := hL (φ n) x y
    have h3 := hL (φ N) y x
    rw [dist_comm] at h3
    have h4 : Λ * dist x y ≤ ε / 4 := by
      calc Λ * dist x y ≤ (Λ + 1) * (ε / (4 * (Λ + 1))) :=
            mul_le_mul (by linarith) hxy.le dist_nonneg (by linarith)
        _ = ε / 4 := by field_simp
    calc |u (φ n) x - u (φ N) x|
        ≤ |u (φ n) x - u (φ n) y| + |u (φ n) y - u (φ N) y| + |u (φ N) y - u (φ N) x| := by
          have := abs_add_three (u (φ n) x - u (φ n) y) (u (φ n) y - u (φ N) y)
            (u (φ N) y - u (φ N) x)
          ring_nf at this ⊢
          linarith [this]
      _ < ε := by linarith
  choose w hw using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have hwL : ∀ x y, |w x - w y| ≤ Λ * dist x y := fun x y =>
    le_of_tendsto (((hw x).sub (hw y)).abs) (Eventually.of_forall fun n => hL (φ n) x y)
  refine ⟨φ, hφ, w, hwL, fun K hK => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK
    (show 0 < ε / (4 * (Λ + 1)) by positivity)
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, dist (w y) (u (φ n) y) < ε / 2 :=
    (eventually_all_finite htf).2 fun y _ =>
      (Metric.tendsto_nhds.1 (hw y) (ε / 2) (by linarith)).mono fun n hn => by
        rw [dist_comm]; exact hn
  refine hev.mono fun n hn x hx => ?_
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  have hxy' : dist x y < ε / (4 * (Λ + 1)) := Metric.mem_ball.1 hxy
  have h4 : Λ * dist x y ≤ ε / 4 := by
    calc Λ * dist x y ≤ (Λ + 1) * (ε / (4 * (Λ + 1))) :=
          mul_le_mul (by linarith) hxy'.le dist_nonneg (by linarith)
      _ = ε / 4 := by field_simp
  have h1 := hn y hyt
  rw [Real.dist_eq] at h1 ⊢
  have h2 := hwL x y
  have h3 := hL (φ n) y x
  rw [dist_comm] at h3
  calc |w x - u (φ n) x| ≤ |w x - w y| + |w y - u (φ n) y| + |u (φ n) y - u (φ n) x| := by
        have := abs_add_three (w x - w y) (w y - u (φ n) y) (u (φ n) y - u (φ n) x)
        ring_nf at this ⊢
        linarith [this]
    _ < ε := by linarith

end KineticRiesz.Impl.LaneD.LocalLimit
