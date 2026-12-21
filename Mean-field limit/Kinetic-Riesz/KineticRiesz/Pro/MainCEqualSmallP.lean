module
public import KineticRiesz.Pro.MainCAllPowers
public import KineticRiesz.Pro.MainCPairStats
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.Exponents

/- In the second and third terms of manuscript line 1562, an exponent
arbitrarily close to one suffices. For that exponent the factor involving
b in BpCost is exactly one. -/
variable {d : ℕ} {s xs e a c₀ c₁ c₂ κ p ξ γ : ℝ}

def smallExp (d : ℕ) (e a q : ℝ) : ℝ :=
  ((d:ℝ) - 1) / q + 1 - alpha d e + a * (1/q)

theorem small_p (hd : 2 ≤ d) (hs : 0 ≤ s) (h : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) :
    ∃ q ∈ Ioo (1:ℝ) 2, (1+s)*q < d ∧ q ≤ 5/4 ∧
      0 < smallExp d e a q + a - 1 ∧ 0 < smallExp d e a q := by
  have h₁ : 2*alpha d e < d+1 := by
    have he := h.ha.trans h.hxa
    unfold xStar at he
    unfold alpha
    linarith
  have h₂ : 0 < (d:ℝ) - 1 - alpha d e + 2 * a := by
    by_cases h2 : d = 2
    · have hu := (h.htwo h2).1 1
      have hv := (h.htwo h2).1 2
      change 0.46 * alpha 2 e - a - (alpha 2 e - 1) < 0 at hu
      change (1-rho 2 e)-0.46*rho 2 e < 0 at hv
      rw [h2]
      norm_num [rho] at hv ⊢
      linarith
    · have hd' : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      linarith [h.ha]
  have h₃ : 0 < (d:ℝ) - alpha d e + a := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith [h.ha]
  have hA : ContinuousAt (smallExp d e a) 1 := by
    unfold smallExp
    fun_prop (disch := norm_num)
  have hB : ContinuousAt (fun q => smallExp d e a q + a - 1) 1 :=
    (hA.add continuousAt_const).sub continuousAt_const
  have hA0 : 0 < smallExp d e a 1 := by unfold smallExp; linarith
  have hB0 : 0 < smallExp d e a 1 + a - 1 := by unfold smallExp; linarith
  have hq : ∀ᶠ q in 𝓝[>] (1:ℝ), q ∈ Ioo (1:ℝ) (min p (5/4)) ∧
      0 < smallExp d e a q + a - 1 ∧ 0 < smallExp d e a q := by
    refine Eventually.and (Ioo_mem_nhdsGT (lt_min h.hp.1 (by norm_num))) ?_
    exact ((hB.eventually (lt_mem_nhds hB0)).and (hA.eventually (lt_mem_nhds hA0))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨q,⟨h1,hl⟩,hr⟩ := hq.exists
  obtain ⟨hp,h5⟩ := lt_min_iff.mp hl
  exact ⟨q,⟨h1,hp.trans h.hp.2⟩,(mul_le_mul_of_nonneg_left hp.le (by linarith : 0 ≤ 1+s)).trans_lt
    h.hpd,h5.le,hr⟩

theorem small_cost {q r b h₀ : ℝ} (hr : 0 < r) (hh : 0 ≤ h₀)
    (hq : 1 < q) (hq' : q ≤ 5/4) (d : ℕ) (e a : ℝ) (Cp : ℝ → ℝ) :
    BpCost d e r b (h₀*r^a) q Cp = Cp q * h₀^(1/q) *
      (h₀ * r^(smallExp d e a q + a - 1) + r^(smallExp d e a q)) := by
  have hu : 2 - 5 / (2 * q) ≤ 0 := sub_nonpos.mpr <|
    (le_div_iff₀ (by linarith : 0 < 2*q)).mpr (by linarith)
  have hv : r^(smallExp d e a q + a - 1) = r^(smallExp d e a q) * r^a * r⁻¹ := by
    rw [Real.rpow_sub hr,Real.rpow_one,Real.rpow_add hr,div_eq_mul_inv]
  rw [BpCost,max_eq_right hu,neg_zero,Real.rpow_zero,Real.mul_rpow hh (by positivity),
    ← Real.rpow_mul hr.le,hv,smallExp,Real.rpow_add hr,div_eq_mul_inv (h₀ * _)]
  ring

#print axioms small_p
#print axioms small_cost
end KineticRiesz.Pro.MainC.Equal
