module
public import KineticRiesz.Pro.MainCCanon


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

variable {Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {h₀ C : ℝ} {Cp : ℝ → ℝ} {N₀ i : ℕ}

theorem kept_eventually {n : ℕ} (hi : i ≤ n) (hc : 0 < c₁) (N₀ : ℕ) :
    ∀ᶠ N in atTop, n ∈ kept i N₀ N c₁ := by
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(-c₁)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds
    (show (0:ℝ) < 2^(-(n:ℝ)) by positivity)),eventually_ge_atTop 2,
      eventually_ge_atTop N₀] with N h hN hN₀
  exact mem_kept.mpr ⟨hN,hN₀,hi,h.le⟩

theorem beta_of_windows {ε : ℝ} (hc : 0 < c₁)
    (hQ : ∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f a T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^ε) C Cp (Q' N n)) :
    0 ≤ beta e := by
  obtain ⟨N,hN⟩ := (kept_eventually (le_refl i) hc N₀).exists
  let r := (2 : ℝ) ^ (-(i : ℝ))
  have h1 : r^beta e ≤ 1 := (le_max_left _ _).trans (hQ N i hN).hb1
  have hr : r < 1 := (hQ N i hN).hr1.trans_lt (by norm_num)
  have h0 : 0 < r := (hQ N i hN).hr
  by_contra! hneg
  have h : r^(-beta e) < 1 := Real.rpow_lt_one h0.le hr (by linarith)
  rw [Real.rpow_neg h0.le] at h
  exact not_lt_of_ge (one_le_inv₀ (Real.rpow_pos_of_pos h0 _)|>.2 h1) h

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem combination_limit {U : X → ℝ} {W J : ℕ → X → ℝ} {V H : X → ℝ}
    {B : ℝ} (hJ : ∀ᶠ N in atTop, eLpNorm (J N) 2 μ ≤ ENNReal.ofReal B)
    (hW : Tendsto (fun N => eLpNorm (W N - V) 2 μ) atTop (𝓝 0))
    (hj : Tendsto (fun N => eLpNorm (J N - H) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm ((U + W N - (((N:ℝ)-2)/((N:ℝ)-1)) • J N) -
      (U + V - H)) 2 μ) atTop (𝓝 0) := by
  let r := fun N : ℕ => ((N:ℝ)-2)/((N:ℝ)-1)
  have hr : Tendsto (fun N => ‖r N - 1‖ₑ) atTop (𝓝 0) := by
    simpa only [r,sub_self,enorm_zero] using (canon_ratio_tendsto.sub_const 1).enorm
  have hr' := ENNReal.Tendsto.mul_const hr (Or.inr (ENNReal.ofReal_ne_top (r := B)))
  rw [zero_mul] at hr'
  have ht := (hW.add hj).add hr'
  rw [zero_add,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hJ] with N hN
  have he : U + W N - r N • J N - (U + V - H) =
      (W N - V) - (J N - H) - (r N - 1) • J N := by rw [sub_smul,one_smul]; abel
  rw [he]
  refine (eLpNorm_sub_le (by norm_num)).trans
    (add_le_add (eLpNorm_sub_le (by norm_num)) ?_)
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right hN _

end

#print axioms combination_limit
#print axioms beta_of_windows
end KineticRiesz.Pro.MainC
