module
public import KineticRiesz.Pro.MainCCanon
public import KineticRiesz.Pro.MainCCanonLimit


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
variable {μ : Measure (Phase d)} [IsProbabilityMeasure μ]

theorem canon_geometric {D δ : ℝ} (hδ : 0 < δ) :
    Summable (fun j : ℕ => D * ((2:ℝ)^(-(j:ℝ)))^δ) := by
  have h : Summable (fun j : ℕ => ((2:ℝ)^(-δ))^j) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  refine (h.mul_left D).congr fun j => ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

theorem canon_aggregate (S : ℕ → Finset ℕ) {U : ℕ → ℕ → Phase d → Phase d → ℝ}
    {V : Phase d → Phase d → ℝ} {L D δ : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hV : IsCentered μ μ V ∧ eLpNorm (Function.uncurry V) 2 (μ.prod μ) ≤ ENNReal.ofReal L)
    (hU : ∀ N j, IsCentered μ μ (U N j) ∧ eLpNorm (Function.uncurry (U N j)) 2
      (μ.prod μ) ≤ ENNReal.ofReal (D * ((2:ℝ)^(-(j:ℝ)))^δ))
    (hs : ∀ N j, j ∉ S N → U N j = 0)
    (hl : ∀ j, ∃ q, Tendsto (fun N => eLpNorm (Function.uncurry (U N j) - q) 2
      (μ.prod μ)) atTop (𝓝 0)) :
    let W := fun N x y => V x y + ∑ j ∈ S N, U N j x y
    let B := L + ∑' j : ℕ, D * ((2:ℝ)^(-(j:ℝ)))^δ
    ∃ g : Phase d → Phase d → ℝ,
      (∀ N, IsCentered μ μ (W N) ∧
        eLpNorm (Function.uncurry (W N)) 2 (μ.prod μ) ≤ ENNReal.ofReal B) ∧
      AEStronglyMeasurable (Function.uncurry g) (μ.prod μ) ∧
      Tendsto (fun N => eLpNorm (Function.uncurry (W N) - Function.uncurry g) 2
        (μ.prod μ)) atTop (𝓝 0) ∧
      eLpNorm (Function.uncurry g) 2 (μ.prod μ) ≤ ENNReal.ofReal B := by
  intro W B
  let v := fun j : ℕ => D * ((2:ℝ)^(-(j:ℝ)))^δ
  let u := fun N j => Function.uncurry (U N j)
  have hv (j) : 0 ≤ v j := by unfold v; positivity
  obtain ⟨g,hm,ht,hg,hN⟩ := sum_two_limit S u (canon_geometric hδ) hv
    (fun N j => (hU N j).2) (fun N j hj => by unfold u; rw [hs N j hj]; rfl) hl
  have hw (N) : Function.uncurry (W N) = Function.uncurry V + ∑ j ∈ S N, u N j := by
    funext p
    simp only [W,u,Function.uncurry,Pi.add_apply,Finset.sum_apply]
  have hb : ENNReal.ofReal B = ENNReal.ofReal L + ENNReal.ofReal (∑' j, v j) :=
    ENNReal.ofReal_add hL (tsum_nonneg hv)
  refine ⟨fun x y => V x y + g (x,y),fun N => ⟨center_add hV.1
    (center_sum fun j _ => (hU N j).1),?_⟩,hV.1.1.aestronglyMeasurable.add hm,?_,?_⟩
  · rw [hw,hb]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hV.2 (hN N))
  · refine ht.congr' ?_
    filter_upwards with N
    rw [hw]
    change _ = eLpNorm (_ - (Function.uncurry V + g)) _ _
    rw [add_sub_add_left_eq_sub]
  · rw [hb]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hV.2 hg)

end

#print axioms canon_aggregate
end KineticRiesz.Pro.MainC
