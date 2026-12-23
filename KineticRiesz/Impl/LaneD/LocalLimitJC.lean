module

public import KineticRiesz.Impl.LaneD.LocalLimitDeriv
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.Sequences

/-!
# lem:local, node L5 (ε → 0), part F: joint continuity of the limit (lane F)

Source: proof of lem:local, l.9776-9786 (the limit `f` is Lipschitz in time with all state
derivatives bounded, hence all state derivatives are jointly continuous).

`continuous_iteratedFDeriv_of_lip`: if every slice `w t` is `C^∞` with all derivatives bounded
uniformly in `t`, and `|w t z - w t' z| ≤ Λ |t - t'|`, then every `(t, z) ↦ D^j (w t) z` is
continuous. The proof applies `tendstoUniformlyOn_iteratedFDeriv` along sequences `t_n → t`.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity of all state derivatives of a function Lipschitz in time. -/
theorem continuous_iteratedFDeriv_of_lip {w : ℝ → E → ℝ}
    (hs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w t))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ t z, ‖iteratedFDeriv ℝ j (w t) z‖ ≤ C) {Λ : ℝ}
    (hL : ∀ t t' z, |w t z - w t' z| ≤ Λ * |t - t'|) (j : ℕ) :
    Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (w p.1) p.2) := by
  refine continuous_iff_seqContinuous.2 fun {x} {p} hp => ?_
  have h0 : ∀ R : ℝ, TendstoUniformlyOn (fun n (q : ℝ × E) => (fun _ : ℝ => w (x n).1) q.1 q.2)
      (fun q => (fun _ : ℝ => w p.1) q.1 q.2) atTop (univ ×ˢ closedBall 0 R) := by
    intro R
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have hpos : 0 < ε / (|Λ| + 1) := div_pos hε (by positivity)
    have ht : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
    filter_upwards [Metric.tendsto_nhds.1 ht _ hpos] with n hn q _
    rw [Real.dist_eq] at hn ⊢
    have h1 := hL p.1 (x n).1 q.2
    rw [abs_sub_comm p.1] at h1
    calc |w p.1 q.2 - w (x n).1 q.2| ≤ Λ * |(x n).1 - p.1| := h1
      _ ≤ |Λ| * |(x n).1 - p.1| := mul_le_mul_of_nonneg_right (le_abs_self Λ) (abs_nonneg _)
      _ ≤ (|Λ| + 1) * |(x n).1 - p.1| := by nlinarith [abs_nonneg ((x n).1 - p.1)]
      _ < (|Λ| + 1) * (ε / (|Λ| + 1)) := by
          exact mul_lt_mul_of_pos_left hn (by positivity)
      _ = ε := by field_simp
  have hres := tendstoUniformlyOn_iteratedFDeriv (I := univ) (f := fun n (_ : ℝ) => w (x n).1)
    (w := fun _ => w p.1) (fun n t _ => hs _)
    (fun j => by obtain ⟨C, hC⟩ := hb j; exact ⟨C, fun n t _ z => hC _ z⟩) h0
  have hU := hres.2 j (‖p.2‖ + 1)
  have hcont : ContinuousWithinAt (fun q : ℝ × E => iteratedFDeriv ℝ j (w p.1) q.2)
      (univ ×ˢ closedBall 0 (‖p.2‖ + 1)) p :=
    (((hs p.1).continuous_iteratedFDeriv (by exact_mod_cast WithTop.coe_le_coe.2 le_top)).comp
      continuous_snd).continuousWithinAt
  have hin : ∀ᶠ n in atTop, x n ∈ univ ×ˢ closedBall (0 : E) (‖p.2‖ + 1) := by
    have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
    filter_upwards [Metric.tendsto_nhds.1 h2 1 one_pos] with n hn
    refine ⟨trivial, ?_⟩
    rw [mem_closedBall_zero_iff]
    rw [dist_eq_norm] at hn
    have := norm_le_norm_add_norm_sub' (x n).2 p.2
    linarith
  exact hU.tendsto_comp hcont (tendsto_nhdsWithin_iff.2 ⟨hp, hin⟩)

end KineticRiesz.Impl.LaneD.LocalLimit
