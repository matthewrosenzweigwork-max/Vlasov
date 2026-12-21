module
public import KineticRiesz.Pro.MainCMidInterpCost
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Mid.Deleted
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
variable {d : ℕ} {N c q a e ξ γ h H r C G A L P : ℝ}

theorem cost_power (hN : 1 ≤ N)
    (hp : ∀ i, clipPowsP d e a ξ q c i ≤ -γ)
    (hh : h ∈ Ioc (0:ℝ) 1) (hh' : h ≤ r^a) (hr : N^(-c) = r) (hH : N^(-q) = H) :
    Acal d e N r * (H/r^ξ)^2 ≤ N^(-γ) ∧
    Acal d e N r * (r^ξ)⁻¹ * (N * (r^(-(alpha d e+1))*h^2*H^2 *
      r^d*(N^(-(1/2:ℝ))*H^(-e))^2) * h) ≤ N^(-γ) := by
  have hn : 0 < N := by linarith
  have h2 : ∀ t : ℝ, N * N ^ t = N ^ (1+t) := fun t => by rw [Real.rpow_add hn, Real.rpow_one]
  have he1 := Real.rpow_le_rpow_of_exponent_le hN (hp 1)
  have he0 := Real.rpow_le_rpow_of_exponent_le hN (hp 0)
  subst r H
  constructor
  · refine le_trans (le_of_eq ?_) he1
    change _ = N^(uExp d e c - 2*q + 2*ξ*c)
    unfold Acal uExp
    simp only [sq, div_eq_mul_inv,← Real.rpow_mul hn.le,h2,← Real.rpow_neg hn.le,
      ← Real.rpow_add hn]
    ring_nf
  · have hs : h^2*h ≤ ((N^(-c))^a)^2 := (mul_le_of_le_one_right
      (sq_nonneg _) hh.2).trans (pow_le_pow_left₀ hh.1.le hh' 2)
    calc
      _ = Acal d e N (N^(-c)) * ((N^(-c))^ξ)⁻¹ *
          (N * ((N^(-c))^(-(alpha d e+1)) * (h^2*h) * (N^(-q))^2 *
            (N^(-c))^d*(N^(-(1/2:ℝ))*(N^(-q))^(-e))^2)) := by ring
      _ ≤ Acal d e N (N^(-c)) * ((N^(-c))^ξ)⁻¹ *
          (N * ((N^(-c))^(-(alpha d e+1)) * ((N^(-c))^a)^2 * (N^(-q))^2 *
            (N^(-c))^d*(N^(-(1/2:ℝ))*(N^(-q))^(-e))^2)) := by
          unfold Acal; gcongr
      _ = N^(clipPowsP d e a ξ q c 0) := by
        change _ = N^(uExp d e c + wExp d e a q c - 1/2 - (2-e)*q + ξ*c)
        unfold Acal uExp wExp vExp rho
        simp only [← Real.rpow_natCast (N^(-c)) d,sq,← Real.rpow_mul hn.le,h2,
          ← Real.rpow_neg hn.le, ← Real.rpow_add hn]
        ring_nf
      _ ≤ _ := he0

theorem cost_bound (hN : 1 ≤ N)
    (hp : ∀ i, clipPowsP d e a ξ q c i ≤ -γ)
    (hh : h ∈ Ioc (0:ℝ) 1) (hh' : h ≤ r^a) (hr : N^(-c) = r) (hH : N^(-q) = H)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : 0 ≤ A) (hL : 0 ≤ L) (hP : 0 ≤ P) :
    ENNReal.ofReal (Acal d e N r) *
      (ENNReal.ofReal ((H/(r^ξ/8))^2) *
        (ENNReal.ofReal (factor C h true / h) * (ENNReal.ofReal G+ENNReal.ofReal G))^2 +
       ENNReal.ofReal (2/(r^ξ/8)) * (ENNReal.ofReal N *
        (ENNReal.ofReal (interpRate d C L P h H r e A N) * ENNReal.ofReal h))) ≤
      ENNReal.ofReal ((256*C^2*G^2 + 32*L*P*C*A)*N^(-γ)) := by
  have hn : 0 < N := by linarith
  have hH' : 0 < H := hH ▸ Real.rpow_pos_of_pos hn _
  have hr' : 0 < r := hr ▸ Real.rpow_pos_of_pos hn _
  have hh0 := hh.1
  have h0 : 0 ≤ Acal d e N r := by unfold Acal; positivity
  have h1 : 0 ≤ interpRate d C L P h H r e A N := by unfold interpRate shiftCost; dsimp only; positivity
  obtain ⟨hg,hi⟩ := cost_power hN hp hh hh' hr hH
  rw [show factor C h true / h = C by simp [factor,hh0.ne']]
  repeat first
    | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    | rw [← ENNReal.ofReal_mul (by positivity)]
    | rw [← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul]
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 256*C^2*G^2))
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 32*L*P*C*A)))
  unfold interpRate shiftCost
  dsimp only
  ring

#print axioms cost_power
#print axioms cost_bound
end KineticRiesz.Pro.MainC.Mid.Deleted
