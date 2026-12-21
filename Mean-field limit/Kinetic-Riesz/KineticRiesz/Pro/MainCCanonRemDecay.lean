module
public import KineticRiesz.Pro.MainCCanonRemCost
public import KineticRiesz.Pro.MainCCanonRemPowers
public import KineticRiesz.Pro.MainCCanonRemMonomial

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
variable {d N : ℕ} {s e a c₀ c₁ c₂ κ p ξ γ δ e₂ xs ε : ℝ}

theorem projection_decay (hd : 3 ≤ d)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ)
    (hδ : 0 < δ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) (C : ℝ) (Cp : ℝ → ℝ) (L : ProjectionConstants) :
    ∃ g > (0:ℝ), ∃ A : ℝ, ∀ {N : ℕ} {r : ℝ}, 2 ≤ N →
    r ∈ Ico ((N:ℝ) ^ (-c₁)) ((N:ℝ)^(-c₀)) →
    projectionCost d N p e δ r (bb d e κ N r) (h₀ * r^a) C Cp L ≤
      ENNReal.ofReal (A * (N:ℝ)^(-g)) := by
  by_cases hcc : c₀ < c₁
  swap
  · refine ⟨1,one_pos,0,fun {N r} _ hr => ?_⟩
    have he := hpow.hc1.antisymm (le_of_not_gt hcc)
    exact False.elim ((not_lt_of_ge hr.1) (he ▸ hr.2))
  obtain ⟨g,hg,hbound⟩ := projection_slack hd hrow hpow hδ hcc
  let A := ENNReal.ofReal L.triple * (4 * (ENNReal.ofReal (Cp p) * ENNReal.ofReal L.force^(1/p))) *
    ENNReal.ofReal (h₀^(1/p))
  let S := ENNReal.ofReal 32 * (2 * (ENNReal.ofReal L.score * ENNReal.ofReal L.moment^(1/p))) *
    ENNReal.ofReal h₀
  let J := 2 * ENNReal.ofReal (L.weak * (4 * |C|)) * ENNReal.ofReal (Real.sqrt h₀)
  let P := ENNReal.ofReal 32 * (2 * (ENNReal.ofReal L.pair * 1)) * ENNReal.ofReal (h₀^2)
  let W := ENNReal.ofReal L.mean * ENNReal.ofReal (h₀^2)
  let D := 2 * ENNReal.ofReal L.diag
  let E := A + (S + J + (P + W)) + D
  have hp := lt_trans zero_lt_one hpow.hp.1
  have hf : E ≠ ⊤ := by
    have htop (x : ℝ) : ENNReal.ofReal x ^ (1/p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    unfold E A S J P W D
    simp only [ENNReal.add_ne_top]
    repeat' first | constructor | apply ENNReal.mul_ne_top | exact htop _ | exact ENNReal.ofReal_ne_top | (solve | norm_num)
  refine ⟨g,hg,E.toReal,?_⟩
  intro N r hN hr
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  have hr0 := (Real.rpow_pos_of_pos hN0 _).trans_le hr.1
  have hr1 := hr.2.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1.le
    (neg_nonpos.mpr hpow.hc.le))
  obtain ⟨c,hc,hcr⟩ := scale_exponent hN1 hr0 hr1 hr.1
  have hc0 : c₀ ≤ c := by
    by_contra! h
    exact (not_le_of_gt hr.2) ((Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg h.le)).trans hcr.le)
  obtain ⟨ht,hs,hp',hw,hj,hd'⟩ := hbound c ⟨hc0,hc.2⟩
  have hbase {u : ℝ} (hu : u ≤ -g) := Real.rpow_le_rpow_of_exponent_le hN1.le hu
  let h := h₀*r^a
  have hh : 0 ≤ h := by unfold h; positivity
  have hyp (q : ℝ) (hq : q-c*(rho d e+2*a) ≤ -g) :
      (N:ℝ)^q * (r^(rho d e)*h^2) ≤ h₀^2 * (N:ℝ)^(-g) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbase hq) (sq_nonneg h₀))
    unfold h
    rw [← hcr,mul_pow,← Real.rpow_mul hN0.le,← Real.rpow_mul hN0.le,
      ← Real.rpow_two ((N:ℝ)^_),← Real.rpow_mul hN0.le]
    rw [show q-c*(rho d e+2*a) = q+(-c*rho d e)+(-c*a*2) by ring,
      Real.rpow_add hN0,Real.rpow_add hN0]
    exact le_of_eq (by ring)
  have hx : 0 ≤ (N:ℝ)^(-g) := by positivity
  rw [ENNReal.ofReal_mul' hx, ENNReal.ofReal_toReal hf]
  unfold E projectionCost
  simp only [add_mul]
  refine add_le_add (add_le_add ?_ (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_))) ?_
  · rw [mul_assoc (Cp p),mul_assoc (Cp p)]
    have hb : 0 < bb d e κ N r := lt_of_lt_of_le (Real.rpow_pos_of_pos hr0 _) (le_max_left _ _)
    apply projection_mul (by positivity) (by positivity) hx
    rw [← hcr, projection_monomial hN1.le hh₀]
    exact mul_le_mul_of_nonneg_left (hbase ht) (by positivity)
  · rw [mul_assoc L.score]
    apply projection_mul (by positivity) (by positivity) hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbase hs) hh₀)
    rw [← hcr,← Real.rpow_mul hN0.le,← Real.rpow_mul hN0.le,
      show 2/p-1-c*(rho d e+a) = 2/p-1+(-c*rho d e)+(-c*a) by ring,
      Real.rpow_add hN0,Real.rpow_add hN0]
    exact le_of_eq (by ring)
  · have hest : r^xStar e * Real.sqrt h ≤ Real.sqrt h₀ * (N:ℝ)^(-g) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbase hj) (Real.sqrt_nonneg _))
      unfold h
      rw [← hcr,Real.sqrt_mul hh₀,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
        ← Real.rpow_mul hN0.le,← Real.rpow_mul hN0.le,← Real.rpow_mul hN0.le,
        show -c*(xStar e + a/2) = -c*xStar e + -c*a*(1/2) by ring,Real.rpow_add hN0]
      exact le_of_eq (by ring)
    change 2 * ENNReal.ofReal (L.weak * (4 * (|C| * r^xStar e * Real.sqrt h))) ≤ _
    rw [show L.weak * (4 * (|C| * r^xStar e * Real.sqrt h)) =
      L.weak * (4 * |C|) * (r^xStar e * Real.sqrt h) by ring, ENNReal.ofReal_mul' (by positivity)]
    unfold J
    rw [← mul_assoc, mul_assoc _ (ENNReal.ofReal (Real.sqrt h₀)), ← ENNReal.ofReal_mul' hx]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hest) _
  · rw [mul_assoc L.pair,← mul_one (ENNReal.ofReal (L.pair * _))]
    exact projection_mul (by positivity) (by positivity) hx (hyp _ hp')
  · have hest := hyp _ hw
    rw [← Real.sqrt_eq_rpow] at hest
    rw [show Real.sqrt N * (L.mean*r^(rho d e)*(h₀*r^a)^2) =
      L.mean * (Real.sqrt N * (r^(rho d e)*h^2)) by unfold h; ring, ENNReal.ofReal_mul' (by positivity)]
    unfold W
    rw [mul_assoc, ← ENNReal.ofReal_mul' hx]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hest) _
  · rw [ENNReal.ofReal_mul' (by positivity), ← mul_assoc, ← hcr, ← Real.rpow_mul hN0.le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hbase hd')) _

#print axioms projection_decay
end KineticRiesz.Pro.MainC
