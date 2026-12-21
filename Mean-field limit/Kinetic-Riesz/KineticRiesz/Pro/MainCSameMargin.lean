module

public import KineticRiesz.Pro.MainCAllPowers
public import KineticRiesz.Pro.MainCSameRegular

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {r α δ : ℝ} {wt S g : Phase d → ℝ} {C A B W V : ℝ≥0∞}
  {D : Phase d × Phase d → ℝ≥0∞}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Exponents
variable {w f₀ a₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {ψ : ℝ → ℝ}

open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneE.Criterion

variable {xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem same_margin {s : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (h : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) :
    ∃ δ > 0, ∃ q ∈ Ioo (1:ℝ) 2,
      SameGap d (alpha d e*q) δ ∧ alpha d e*q < d ∧ SameGap d (alpha d e) δ := by
  have hα : 1 ≤ alpha d e := by linarith [h.hα]
  have h₁ : 2*alpha d e < d+1 := by
    have he := h.ha.trans h.hxa
    unfold xStar at he
    unfold alpha
    linarith
  have h₂ : 3 ≤ d → alpha d e + 1 < d := by
    intro hd3
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have h₃ : d = 2 → alpha d e < 1 + 0.46*(2-alpha d e) := by
    intro h2
    have he := (h.htwo h2).1 2
    change (1-rho 2 e)-0.46*rho 2 e < 0 at he
    rw [h2]
    norm_num [rho] at he
    linarith
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  let b := if d = 2 then 1+0.46*(2-alpha d e)-alpha d e else (d:ℝ)-alpha d e-1
  have hb : 0 < b := by
    unfold b
    split
    · rename_i he; linarith [h₃ he]
    · linarith [h₂ (by omega)]

  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1)
    (lt_min (show (0:ℝ)<b/4 by positivity)
      (show 0 < ((d:ℝ)+1-2*alpha d e)/4 by linarith)))
  obtain ⟨hδ1,hx⟩ := lt_min_iff.mp hδ'
  obtain ⟨hδb,hδd⟩ := lt_min_iff.mp hx
  let q := (alpha d e + δ) / alpha d e
  have ha : 0 < alpha d e := by linarith
  have hq : alpha d e*q = alpha d e + δ := by unfold q; field_simp
  have hq₁ : 1 < q := (one_lt_div ha).mpr (by linarith)
  have hq₂ : q < 2 := (div_lt_iff₀ ha).mpr (by linarith)
  refine ⟨δ,hδ,q,⟨hq₁,hq₂⟩,⟨hδ,hδ1,?_,?_,?_⟩,?_,⟨hδ,hδ1,?_,?_,?_⟩⟩
  all_goals try linarith
  all_goals intro hdim; unfold b at hδb; split at hδb <;> first | omega | linarith

#print axioms same_margin

end KineticRiesz.Pro.MainC
