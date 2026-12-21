module
public import KineticRiesz.Pro.MainCScoreSum
public import KineticRiesz.Pro.MainCBounded
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Group.Tannery


set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem mem_two_of_limit {u : ℕ → X → ℝ} {v : X → ℝ}
    (hu : ∀ᶠ n in atTop, MemLp (u n) 2 μ)
    (ht : Tendsto (fun n => eLpNorm (u n - v) 2 μ) atTop (𝓝 0)) : MemLp v 2 μ := by
  obtain ⟨n,hn,hn'⟩ := (hu.and (ht.eventually (gt_mem_nhds
    (show (0:ℝ≥0∞) < ⊤ by simp)))).exists
  have hd : MemLp (u n - v) 2 μ := hn'
  simpa only [sub_sub_cancel] using hn.sub hd

theorem sum_two_limit (S : ℕ → Finset ℕ) (u : ℕ → ℕ → X → ℝ) {v : ℕ → ℝ}
    (hv : Summable v) (hn : ∀ j, 0 ≤ v j)
    (hU : ∀ N j, eLpNorm (u N j) 2 μ ≤ ENNReal.ofReal (v j))
    (hs : ∀ N j, j ∉ S N → u N j = 0)
    (hl : ∀ j, ∃ q, Tendsto (fun N => eLpNorm (u N j - q) 2 μ) atTop (𝓝 0)) :
    ∃ g : X → ℝ, AEStronglyMeasurable g μ ∧
      Tendsto (fun N => eLpNorm ((∑ j ∈ S N, u N j) - g) 2 μ) atTop (𝓝 0) ∧
      eLpNorm g 2 μ ≤ ENNReal.ofReal (∑' j, v j) ∧
      ∀ N, eLpNorm (∑ j ∈ S N, u N j) 2 μ ≤ ENNReal.ofReal (∑' j, v j) := by
  choose q hq using hl
  have hu (N j) : MemLp (u N j) 2 μ := (hU N j).trans_lt ENNReal.ofReal_lt_top
  have hm (j) : MemLp (q j) 2 μ :=
    mem_two_of_limit (Eventually.of_forall fun n => hu n j) (hq j)
  let U := fun N j => (hu N j).toLp (u N j)
  let V := fun j => (hm j).toLp (q j)
  have hlim (j) : Tendsto (fun N => U N j) atTop (𝓝 (V j)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun N => hu N j) _ (hm j)).2 (hq j)
  have hbd (N j) : ‖U N j‖ ≤ v j := by
    unfold U
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hU N j)).trans_eq (ENNReal.toReal_ofReal (hn j))
  let H := fun N => ∑ j ∈ S N, U N j
  have hlim' : Tendsto H atTop (𝓝 (∑' j, V j)) := by
    refine (tendsto_tsum_of_dominated_convergence (f := U) (g := V) hv hlim
      (Eventually.of_forall hbd)).congr' ?_
    filter_upwards with N
    apply tsum_eq_sum
    intro j hj
    apply Lp.ext
    exact ((hu N j).coeFn_toLp.trans (EventuallyEq.of_eq (hs N j hj))).trans (Lp.coeFn_zero ℝ 2 μ).symm
  have hsum (N) : ⇑(H N) =ᵐ[μ] ∑ j ∈ S N, u N j := by
    refine (Lp.coeFn_fun_finsetSum (S N) (U N)).trans ?_
    filter_upwards [(Filter.eventually_all_finset (S N)).2
      (fun j _ => (hu N j).coeFn_toLp)] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl hx
  have hb (N) : ‖H N‖ ≤ ∑' j, v j := by
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hbd N j).trans
      (hv.sum_le_tsum _ fun j _ => hn j))
  let Z := ∑' j, V j
  refine ⟨Z,Lp.aestronglyMeasurable Z,?_,?_,?_⟩
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' H Z).1 hlim').congr' ?_
    filter_upwards with N
    exact eLpNorm_congr_ae ((hsum N).sub (EventuallyEq.rfl : ⇑Z =ᵐ[μ] ⇑Z))
  · rw [← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto hlim'.norm (Eventually.of_forall hb))
  · intro N
    rw [eLpNorm_congr_ae (hsum N).symm,← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb N)

end

#print axioms sum_two_limit
end KineticRiesz.Pro.MainC
