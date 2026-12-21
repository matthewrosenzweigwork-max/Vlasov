module
public import KineticRiesz.Pro.MainCScaleCost
public import KineticRiesz.Exponents.Perturb
public import KineticRiesz.Impl.LaneC.LemFieldderRowFacts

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

theorem bb_eq_rpow {M : ℝ} (hM : 1 ≤ M) (d : ℕ) (e κ c : ℝ) :
    bb d e κ M (M ^ (-c)) = M ^ (-zExpK d e κ c) := by
  have hM0 : 0 < M := by linarith
  have hl : lam d e κ M (M ^ (-c)) = M ^ (-(1 - (alpha d e - 1 + κ) * c)) := by
    unfold lam
    rw [← Real.rpow_mul hM0.le, show M⁻¹ = M ^ (-1 : ℝ) by rw [Real.rpow_neg hM0.le,Real.rpow_one],
      ← Real.rpow_add hM0]
    congr 1
    ring
  unfold bb zExpK
  rw [hl,← Real.rpow_mul hM0.le,← Real.rpow_mul hM0.le,neg_mul,neg_mul,
    mul_comm c,mul_comm (1 - _)]
  rcases le_total (beta e * c) (2/3 * (1 - (alpha d e - 1 + κ) * c)) with he|he
  · rw [min_eq_left he,max_eq_left (Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg he))]
  · rw [min_eq_right he,max_eq_right (Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg he))]

theorem BpCost_eq {M h₀ : ℝ} (hM : 1 ≤ M) (hh₀ : 0 ≤ h₀)
    (d : ℕ) (e a κ c p : ℝ) (Cp : ℝ → ℝ) :
    let r := M ^ (-c)
    let h := h₀ * r ^ a
    M ^ (3/p-2) * BpCost d e r (bb d e κ M r) h p Cp =
      Cp p * h₀ ^ (1/p) * (h₀ * M ^ coarsePowP d e a (1/p) c + M ^ scorePowP d e a (1/p) κ c) := by
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < M ^ (-c) := Real.rpow_pos_of_pos hM0 _
  dsimp only
  unfold BpCost
  rw [bb_eq_rpow hM,Real.mul_rpow hh₀ (Real.rpow_nonneg hr0.le _)]
  rw [div_eq_mul_inv (h₀ * _), ← Real.rpow_neg hM0.le]
  simp only [← Real.rpow_mul hM0.le]
  let X := 3/p-2
  let Y := -c * (((d:ℝ)-1)/p + 1 - alpha d e)
  let Z := -c * a * (1/p)
  let U := -c * a
  let W := -zExpK d e κ c * (-(max (2 - 5 / (2 * p)) 0))
  have hc : M ^ coarsePowP d e a (1/p) c = M ^ X * M ^ Y * M ^ Z * (M ^ U * M ^ (- -c)) := by
    simp only [← Real.rpow_add hM0]
    congr 1
    unfold X Y Z U coarsePowP
    ring
  have hs : M ^ scorePowP d e a (1/p) κ c = M ^ X * M ^ Y * M ^ Z * M ^ W := by
    simp only [← Real.rpow_add hM0]
    congr 1
    unfold X Y Z W scorePowP
    rw [show 5 * (1/p) / 2 = 5 / (2*p) by ring]
    ring
  rw [hc,hs]
  unfold X Y Z U W
  ring

#print axioms BpCost_eq
end KineticRiesz.Pro.MainC
