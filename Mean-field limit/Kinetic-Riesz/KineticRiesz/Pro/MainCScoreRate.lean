module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Pro.MainCUstatL1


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

theorem score_lambda (hs : 0 ≤ s) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hN : 2 ≤ N) (hr : (N:ℝ)^(-c₂) ≤ r) :
    lam d e κ N r ∈ Ioc (0:ℝ) 1 ∧
    lam d e κ N r ≤ (N : ℝ)^(-(1-c₂*(alpha d e-1+κ))) := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  have hr0 := (Real.rpow_pos_of_pos hN0 (-c₂)).trans_le hr
  have hk : 0 ≤ alpha d e - 1 + κ := by linarith [hpow.hα,hpow.hξκ,hpow.hξ]
  refine ⟨⟨by unfold lam; positivity,lam_le_one (by omega) hr hk hpow.hlam.le⟩,?_⟩
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hr
    (show 1 - alpha d e - κ ≤ 0 by linarith)
  rw [lam,inv_mul_le_iff₀ hN0]
  refine h.trans (le_of_eq ?_)
  rw [← Real.rpow_mul hN0.le,show -c₂ * (1 - alpha d e - κ) =
    1 + -(1-c₂*(alpha d e-1+κ)) by ring, Real.rpow_add hN0, Real.rpow_one]

theorem score_lambda_eq (d : ℕ) (e κ : ℝ) (hN : (0:ℝ) < N) (hr : 0 < r) :
    (N:ℝ) * r^(rho d e) * lam d e κ N r = r^(2*xStar e-κ) := by
  unfold lam
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hN.ne',one_mul,← Real.rpow_add hr]
  congr 1
  unfold rho alpha xStar
  ring

theorem score_rate (hs : 0 ≤ s) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hβ : 0 ≤ beta e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ), 2 ≤ N → ∀ r ∈ Ioc (0:ℝ) (1/2), (N:ℝ)^(-c₂) ≤ r →
      let l := lam d e κ N r
      let b := bb d e κ N r
      l ∈ Ioc (0:ℝ) 1 ∧ b ∈ Ioc (0:ℝ) 1 ∧ r^(beta e) ∈ Ioc (0:ℝ) 1 ∧
      ((N:ℝ) * r^(rho d e) * l * l^(1/3:ℝ) ≤ (N:ℝ)^(-δ)) ∧
      (b ≠ r^(beta e) → (N:ℝ)*r^(rho d e)*b^(3/2:ℝ) ≤ (N:ℝ)^(-δ)) := by
  let m := 1-c₂*(alpha d e-1+κ)
  have hm : 0 < m := sub_pos.mpr hpow.hlam
  obtain ⟨ε,hε,hε'⟩ := exists_pos_mul_lt hpow.hfloor (beta e)
  let u := min (1/2) ε
  have hu : 0 < u := lt_min (by norm_num) hε
  have hxu : beta e * u ≤ 2*xStar e-κ := by
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ).trans hε'.le
  refine ⟨m*(2/3*u), by positivity, ?_⟩
  intro N hN r hr hNr l b
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr1 : r ≤ 1 := hr.2.trans (by norm_num)
  have hbr : r^(beta e) ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hr.1 _,Real.rpow_le_one hr.1.le hr1 hβ⟩
  obtain ⟨hl,hl'⟩ := score_lambda hs hpow hN hNr
  have hlin : l ^ (2 / 3 * u) ≤ (N:ℝ)^(-(m*(2/3*u))) := by
    refine (Real.rpow_le_rpow hl.1.le hl' (by positivity : 0 ≤ 2 / 3 * u)).trans ?_
    rw [← Real.rpow_mul hN0.le, neg_mul]
  refine ⟨hl,⟨hbr.1.trans_le (le_max_left _ _),max_le hbr.2
    (Real.rpow_le_one hl.1.le hl.2 (by norm_num))⟩, hbr, ?_,?_⟩
  · rw [score_lambda_eq d e κ hN0 hr.1]
    refine (mul_le_of_le_one_left (Real.rpow_nonneg hl.1.le _)
      (Real.rpow_le_one hr.1.le hr1 hpow.hfloor.le)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2
      (show 2/3*u ≤ 1/3 by linarith [show u ≤ 1/2 from min_le_left _ _])).trans hlin
  · intro hne
    have hlt : r^(beta e) < l^(2/3:ℝ) :=
      lt_of_not_ge fun h => hne (max_eq_left h)
    have hb : b = l^(2/3:ℝ) := max_eq_right hlt.le
    rw [hb,← Real.rpow_mul hl.1.le, show (2/3:ℝ)*(3/2) = 1 by norm_num,Real.rpow_one,
      score_lambda_eq d e κ hN0 hr.1]
    refine (Real.rpow_le_rpow_of_exponent_ge hr.1 hr1 hxu).trans ?_
    rw [Real.rpow_mul hr.1.le]
    refine (Real.rpow_le_rpow hbr.1.le hlt.le hu.le).trans ?_
    rw [← Real.rpow_mul hl.1.le]
    exact hlin

#print axioms score_rate
end KineticRiesz.Pro.MainC
