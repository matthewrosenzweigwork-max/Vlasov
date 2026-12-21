module
public import KineticRiesz.Pro.MainCShiftBounds

/-! Powers for the middle material error, with a lag loss depending on e.
The loss is xStar e itself so the five-dimensional boundary can approach
the open endpoint. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Mid
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
variable {d : ℕ} {s xs e₂ ε e a c c₀ c₁ c₂ κ p ξ γ h₀ q m : ℝ}

def decay (e γ : ℝ) := min γ (min 0.0001 (xStar e / 40))

def margins (d : ℕ) (e a q m c p g : ℝ) : Prop :=
  1 - c*(rho d e-1+2*a) - m*rho d e ≤ -g ∧
  1 - c*(rho d e-1+2*a) - 2*q - etaStar d ≤ -g ∧
  -c*(rho d e-1+2*a) ≤ -g ∧
  -c*(rho d e-1-max (alpha d e-(2-xStar e)) 0) ≤ -g ∧
  -c*(rho d e-alpha d e+1-xStar e) ≤ -g ∧
  midScorePowP d e a (1/p) q c ≤ -g

theorem mid_margins
    (hx : 5 ≤ d → 0 < xs ∧ xs < 1/4 ∧ s ≤ ((d:ℝ)-1)/2-xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hc : c ∈ Ioc c₀ c₁) (hp : IsParamsRow d xs c₀ c₁ c q m) :
    margins d e a q m c p (decay e γ) := by
  have hg := (hpow.hmid c hc q m hp).1.trans (neg_le_neg (min_le_left γ (min 0.0001 (xStar e/40))))
  refine ⟨?_,?_,?_,?_,?_,hg⟩
  all_goals
    have h0 := hc.1
    have h1 := hc.2
    have h2 : decay e γ ≤ 0.0001 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : decay e γ ≤ xStar e / 40 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨_,_,hp⟩ | ⟨hl,_⟩ := hp
    case inr => exact absurd h1 (not_le.mpr hl)
    rcases hrow with ⟨_,_,_,_,h,_⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨_,_,_,_,h,_⟩
    all_goals try linarith only [h0,h1,h]
    all_goals rcases hp with ⟨hd,rfl,rfl⟩|⟨hd,rfl,rfl⟩|⟨hd,rfl,rfl⟩
    all_goals try norm_num at hd
    all_goals norm_num [etaStar,alpha,rho,xStar,interp,max_def] at h3 ⊢
    all_goals try linarith only [h0,h1,h2,h3]
    all_goals
      obtain ⟨hx0,hx1,_⟩ := hx le_rfl
      try split
      all_goals nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h0.le),
        mul_nonneg hx0.le (sub_nonneg.mpr h1),mul_nonneg (sub_nonneg.mpr hx1.le) (sub_nonneg.mpr h0.le)]

def rate (d : ℕ) (e h H M p n r : ℝ) :=
  let α := alpha d e
  let Z := n^(-(1/2:ℝ))*H^(-e)
  n*r^d*(r^(-(α+1))*h^2*M^rho d e) +
  n*r^d*(r^(-(α+1))*h^2*(H^2*n^(-etaStar d))) +
  n*r^d*(r^(-(α+1))*h^2*(1/n)) +
  n*r^d*(r^(-(α+1))*(1/n)*r^(-(max (α-(2-xStar e)) 0))) +
  n*r^d*(r^(-α)*(1/n)*r^(-α+(1-xStar e))) +
  n*r^d*(r^(-α)*h*n^(-(1-p⁻¹))*(h*H*Z/r)^(2*(1-1/p)))

theorem rate_decay {N h g : ℝ} (hm : margins d e a q m c p g)
    (hN : 1 ≤ N) (hp : 1 < p) (hh : h ∈ Ioc (0:ℝ) ((N^(-c))^a)) :
    rate d e h (N^(-q)) (N^(-m)) p N (N^(-c)) ≤ 6*N^(-g) := by
  have hn : 0 < N := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 2*(1-1/p) := mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le))
  have hmono : rate d e h (N^(-q)) (N^(-m)) p N (N^(-c)) ≤
      rate d e ((N^(-c))^a) (N^(-q)) (N^(-m)) p N (N^(-c)) := by
    have h0 := hh.1
    have hle := hh.2
    unfold rate
    dsimp only
    gcongr
  have heq : rate d e ((N^(-c))^a) (N^(-q)) (N^(-m)) p N (N^(-c)) =
      N^(1 - c*(rho d e-1+2*a) - m*rho d e) +
      N^(1 - c*(rho d e-1+2*a) - 2*q - etaStar d) +
      N^(-c*(rho d e-1+2*a)) +
      N^(-c*(rho d e-1-max (alpha d e-(2-xStar e)) 0)) +
      N^(-c*(rho d e-alpha d e+1-xStar e)) +
      N^(midScorePowP d e a (1/p) q c) := by
    unfold rate
    dsimp only
    simp only [← Real.rpow_natCast (N^(-c)) d, sq, ← Real.rpow_mul hn.le,div_eq_mul_inv,one_mul]
    have h1 : N⁻¹ = N ^ (-1 : ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
    have h2 : ∀ t : ℝ, N * N ^ t = N ^ (1+t) := fun t => by rw [Real.rpow_add hn, Real.rpow_one]
    simp only [h1, ← Real.rpow_add hn, h2, ← Real.rpow_neg hn.le,← Real.rpow_mul hn.le]
    unfold rho midScorePowP
    simp only [rho,one_div]
    ring_nf
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hm
  refine hmono.trans ?_
  rw [heq,show (6:ℝ)*N^(-g) = N^(-g)+N^(-g)+N^(-g)+N^(-g)+N^(-g)+N^(-g) by ring]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (Real.rpow_le_rpow_of_exponent_le hN h1) (Real.rpow_le_rpow_of_exponent_le hN h2))
    (Real.rpow_le_rpow_of_exponent_le hN h3)) (Real.rpow_le_rpow_of_exponent_le hN h4))
    (Real.rpow_le_rpow_of_exponent_le hN h5)) (Real.rpow_le_rpow_of_exponent_le hN h6)

#print axioms mid_margins
#print axioms rate_decay
end KineticRiesz.Pro.MainC.Mid
