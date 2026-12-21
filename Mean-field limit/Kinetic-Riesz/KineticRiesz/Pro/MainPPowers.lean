module
public import KineticRiesz.Pro.MainPMargins
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
variable {d : ℕ} {e a c c₁ c₂ κ p γ : ℝ}


theorem posMargins.rate {N h : ℝ} (hm : posMargins d e a κ p γ c)
    (hN : 1 ≤ N) (hh : h ∈ Ioc (0:ℝ) ((N^(-c))^a)) :
    let r := N^(-c)
    posRate d e h (N^(-posM d)) p N r ≤ 8 * N^(-γ) ∧
      Real.sqrt N * r ^ rho d e + Acal d e N r * (bb d e κ N r)^(3/2:ℝ) ≤ 3 * N^(-γ) := by
  have hn : 0 < N := by linarith
  have hr : 0 < N ^ (-c) := Real.rpow_pos_of_pos hn _
  have hmono : posRate d e h (N^(-posM d)) p N (N^(-c)) ≤
      posRate d e ((N^(-c))^a) (N^(-posM d)) p N (N^(-c)) := by
    have h0 := hh.1
    have hle := hh.2
    unfold posRate
    dsimp only
    gcongr
  have heq : posRate d e ((N^(-c))^a) (N^(-posM d)) p N (N^(-c)) =
      N ^ (p⁻¹-c*(rho d e+a)) +
      N ^ (-c*(rho d e-alpha d e+0.99)) +
      N ^ (1-c*(rho d e-1+2*a)-posM d*rho d e) +
      N ^ (1-c*(rho d e-1+4*a)-etaStar d) +
      N ^ (-c*(rho d e-1+2*a)) +
      N ^ (-c*(rho d e-1-max (alpha d e-1.99) 0)) := by
    unfold posRate
    dsimp only
    rw [← Real.rpow_natCast (N^(-c)) d, ← Real.rpow_natCast ((N ^ (-c)) ^ a) 2]
    simp only [one_div, mul_add, ← Real.rpow_mul hn.le]
    have h1 : N⁻¹ = N ^ (-1 : ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
    have h2 : ∀ t : ℝ, N * N ^ t = N ^ (1+t) := fun t => by rw [Real.rpow_add hn, Real.rpow_one]
    simp only [h1, ← Real.rpow_add hn, h2]
    unfold rho
    ring_nf
  have heq2 : Real.sqrt N * (N ^ (-c)) ^ rho d e +
      Acal d e N (N ^ (-c)) * (bb d e κ N (N ^ (-c)))^(3/2:ℝ) =
      N ^ (1/2-c*rho d e) + N ^ (1-c*rho d e-3/2*zExpK d e κ c) := by
    unfold Acal
    rw [Real.sqrt_eq_rpow,bb_eq_rpow hN]
    simp only [← Real.rpow_mul hn.le, mul_assoc, ← Real.rpow_add hn]
    rw [show ∀ t : ℝ, N * N ^ t = N ^ (1+t) from fun t => by rw [Real.rpow_add hn, Real.rpow_one]]
    ring_nf
  dsimp only
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hm
  refine ⟨hmono.trans ?_,?_⟩
  · rw [heq]
    have hh6 : 6 * N^(-γ) ≤ 8 * N^(-γ) := by gcongr; norm_num
    apply le_trans _ hh6
    rw [show (6:ℝ)*N^(-γ) = N^(-γ)+N^(-γ)+N^(-γ)+N^(-γ)+N^(-γ)+N^(-γ) by ring]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (Real.rpow_le_rpow_of_exponent_le hN h1) (Real.rpow_le_rpow_of_exponent_le hN h2))
      (Real.rpow_le_rpow_of_exponent_le hN h3)) (Real.rpow_le_rpow_of_exponent_le hN h4))
      (Real.rpow_le_rpow_of_exponent_le hN h5)) (Real.rpow_le_rpow_of_exponent_le hN h6)
  · rw [heq2]
    refine (add_le_add (Real.rpow_le_rpow_of_exponent_le hN h7)
      (Real.rpow_le_rpow_of_exponent_le hN h8)).trans ?_
    linarith [Real.rpow_pos_of_pos hn (-γ)]

theorem posPowers34 {xs ε e₂ c₀ : ℝ}
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) (hα : 0.99 ≤ alpha d e)
    (hκ : κ ≤ 0.00001) (hp : 1/p ≤ theta d e + 0.00001) :
    PosPowers d e a c₁ c₂ κ p 0.0001 := by
  refine ⟨hα,by norm_num,fun N hN r hr hNr hrN h hh => ?_⟩
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hN)
  obtain ⟨c,hc,rfl⟩ := scale_exponent hN1 hr.1 (by linarith [hr.2]) hNr
  have hl := (Real.rpow_lt_rpow_left_iff hN1).mp hrN
  exact (posMargins34 hrow hκ hp ⟨by linarith,hc.2⟩).rate hN1.le hh

#print axioms posPowers34
end KineticRiesz.Pro.MainC
