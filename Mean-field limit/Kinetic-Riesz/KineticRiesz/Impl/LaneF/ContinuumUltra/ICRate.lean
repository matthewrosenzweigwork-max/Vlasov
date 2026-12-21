module

public import KineticRiesz.Impl.LaneD.X7gExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open KineticRiesz

theorem rpow_absorb {J K x e δ : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hx : 0 < x) (hδ : 0 < δ)
    (h : J ≤ K * x ^ e * J ^ (1 - δ)) :
    J ≤ K ^ (1 / δ) * x ^ (e / δ) := by
  rcases hJ.eq_or_lt with hJ' | hJ'
  · rw [← hJ']
    positivity
  have hj : J ^ δ * J ^ (1 - δ) = J := by
    rw [← Real.rpow_add hJ', show δ + (1 - δ) = 1 by ring, Real.rpow_one]
  have hb : J ^ δ ≤ K * x ^ e := by
    exact le_of_mul_le_mul_right ((show J ^ δ * J ^ (1 - δ) = J from hj).trans_le h)
      (Real.rpow_pos_of_pos hJ' (1 - δ))
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hJ _) hb (one_div_nonneg.2 hδ.le)
  rw [← Real.rpow_mul hJ, mul_one_div_cancel hδ.ne', Real.rpow_one,
    Real.mul_rpow hK (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    mul_one_div] at hh
  exact hh

/-- Collect the three powers in the post-Hölder IC.8 inequality. The constants never
depend on `J`, the threshold, or the underlying initial datum. -/
theorem inversecube_boost_product {d : ℕ} (hd : 4 ≤ d)
    {θ q a : ℝ} (hθ : θ = 3 / (d : ℝ)) (hq : q = ((d : ℝ) + 1) / ((d : ℝ) + 3))
    (ha : a = -1 / ((d : ℝ) + 3)) {c C D β lam J U : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (hlam : 1 ≤ lam)
    (hJ : 0 ≤ J) (hU : 0 ≤ U) (hprev : U ≤ D * (c * lam ^ (1 / 3 : ℝ)) ^ (-β))
    (hstep : J ≤ C * (J / lam) ^ (1 - θ) * (lam ^ a * J ^ q) ^ θ *
      (c * lam ^ (1 / 3 : ℝ)) ^ a * U ^ q) :
    J ≤ (C * D ^ q * c ^ (a - β * q)) ^ (1 / (2 * θ / ((d : ℝ) + 3))) *
      lam ^ (-(3 * (d : ℝ) ^ 2 + (d : ℝ) - 18 + (d : ℝ) * ((d : ℝ) + 1) * β) / 18) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlam0 : 0 < lam := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hL : 0 < c * lam ^ (1 / 3 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hlam0 _)
  have hu := Real.rpow_le_rpow hU hprev hq0
  rw [Real.mul_rpow hD (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le] at hu
  rcases hJ.eq_or_lt with hJ' | hJ'
  · rw [← hJ']
    positivity
  have hstep' := hstep.trans (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ C * (J / lam) ^ (1 - θ) * (lam ^ a * J ^ q) ^ θ *
      (c * lam ^ (1 / 3 : ℝ)) ^ a by positivity))
  have hδ : 0 < 2 * θ / ((d : ℝ) + 3) := by positivity
  have hpow : 1 - θ + q * θ = 1 - 2 * θ / ((d : ℝ) + 3) := by
    rw [hq]
    field_simp; ring
  have hj : ((J / lam) ^ (1 - θ)) * (lam ^ a * J ^ q) ^ θ =
      lam ^ (-(1 - θ) + a * θ) * J ^ (1 - 2 * θ / ((d : ℝ) + 3)) := by
    rw [Real.div_rpow hJ (le_of_lt hlam0), Real.mul_rpow (Real.rpow_nonneg hlam0.le _)
      (Real.rpow_nonneg hJ _), ← Real.rpow_mul hlam0.le, ← Real.rpow_mul hJ, div_eq_mul_inv,
      ← Real.rpow_neg hlam0.le, ← hpow, Real.rpow_add hJ', Real.rpow_add hlam0]
    ring
  have hℓ : (c * lam ^ (1 / 3 : ℝ)) ^ a * (c * lam ^ (1 / 3 : ℝ)) ^ (-β * q) =
      c ^ (a - β * q) * lam ^ ((a - β * q) / 3) := by
    rw [← Real.rpow_add hL, show a + -β * q = a - β * q by ring,
      Real.mul_rpow hc.le (Real.rpow_nonneg hlam0.le _), ← Real.rpow_mul hlam0.le]
    congr 2
    ring_nf
  have hprod : J ≤ (C * D ^ q * c ^ (a - β * q)) *
      lam ^ (-(1 - θ) + a * θ + (a - β * q) / 3) * J ^ (1 - 2 * θ / ((d : ℝ) + 3)) := by
    refine hstep'.trans_eq ?_
    rw [show C * (J / lam) ^ (1 - θ) * (lam ^ a * J ^ q) ^ θ *
        (c * lam ^ (1 / 3 : ℝ)) ^ a * (D ^ q * (c * lam ^ (1 / 3 : ℝ)) ^ (-β * q)) =
        C * D ^ q * (((J / lam) ^ (1 - θ)) * (lam ^ a * J ^ q) ^ θ) *
        ((c * lam ^ (1 / 3 : ℝ)) ^ a * (c * lam ^ (1 / 3 : ℝ)) ^ (-β * q)) by ring, hj, hℓ]
    calc _ = (C * D ^ q * c ^ (a - β * q)) *
         (lam ^ (-(1 - θ) + a * θ) * lam ^ ((a - β * q) / 3)) *
         J ^ (1 - 2 * θ / ((d : ℝ) + 3)) := by ac_rfl
      _ = _ := by rw [← Real.rpow_add hlam0]
  have hrate := rpow_absorb hJ (show 0 ≤ C * D ^ q * c ^ (a - β * q) by positivity) hlam0 hδ hprod
  convert hrate using 2
  rw [hθ, hq, ha]
  field_simp; ring

/-- For `lam ≥ 1`, a stronger one-sided exponent may be weakened to a common exponent. -/
theorem decay_pow_mono {lam b b' : ℝ} (hlam : 1 ≤ lam) (hb : b ≤ b') :
    lam ^ (-b') ≤ lam ^ (-b) := Real.rpow_le_rpow_of_exponent_le hlam (neg_le_neg hb)

/-- Uniformize the output of the two bootstrap steps on the fixed large-threshold cutoff.
This is the scalar argument only. In the PDE application `J` is the actual label integral. -/
theorem inversecube_two_boosts {d : ℕ} (hd : 4 ≤ d) {C J₀ c L₀ : ℝ}
    (hC : 0 ≤ C) (hJ₀ : 0 ≤ J₀) (hc : 0 < c) (hL₀ : 1 ≤ L₀)
    (hcut : ∀ lam, L₀ ≤ lam → 1 ≤ c * lam ^ (1 / 3 : ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ J : ℝ → ℝ,
      (∀ lam, 1 ≤ lam → 0 ≤ J lam ∧ J lam ≤ J₀) →
      (∀ lam, L₀ ≤ lam →
        J lam ≤ C * (J lam / lam) ^ (1 - 3 / (d : ℝ)) *
          (lam ^ (-1 / ((d : ℝ) + 3)) * J lam ^ (((d : ℝ) + 1) / ((d : ℝ) + 3))) ^ (3 / (d : ℝ)) *
          (c * lam ^ (1 / 3 : ℝ)) ^ (-1 / ((d : ℝ) + 3)) *
          J (c * lam ^ (1 / 3 : ℝ)) ^ (((d : ℝ) + 1) / ((d : ℝ) + 3))) →
      ∀ lam, 1 ≤ lam → J lam ≤ D * lam ^ (-(323 / 81 : ℝ)) := by
  set q := ((d : ℝ) + 1) / ((d : ℝ) + 3)
  set θ := 3 / (d : ℝ)
  set a := -1 / ((d : ℝ) + 3)
  set γ := 1 / (2 * θ / ((d : ℝ) + 3))
  let D' : ℝ → ℝ → ℝ → ℝ := fun D β β' =>
    max ((C * D ^ q * c ^ (a - β * q)) ^ γ) (J₀ * L₀ ^ β')
  have D'0 (D β β' : ℝ) : 0 ≤ D' D β β' := le_trans (by positivity) (le_max_right _ _)
  obtain ⟨-, -, -, hbase, hsecond⟩ := KineticRiesz.Impl.LaneD.X7g.inversecube_boost_exponents hd
  set D₁ := D' J₀ 0 (17 / 9)
  set D₂ := D' D₁ (17 / 9) (323 / 81)
  refine ⟨D₂, D'0 _ _ _, fun J hJ hstep => ?_⟩
  have boost {D β β' : ℝ} (hD : 0 ≤ D) (hb' : 0 ≤ β')
      (hrate : β' ≤ (3 * (d : ℝ) ^ 2 + (d : ℝ) - 18 + (d : ℝ) * ((d : ℝ) + 1) * β) / 18)
      (hprev : ∀ lam, 1 ≤ lam → J lam ≤ D * lam ^ (-β)) :
      ∀ lam, 1 ≤ lam → J lam ≤ D' D β β' * lam ^ (-β') := by
    intro lam hlam
    by_cases hlam' : L₀ ≤ lam
    · have hL := hcut lam hlam'
      have h := inversecube_boost_product hd (θ := θ) (q := q) (a := a) rfl rfl rfl
        hc hC hD hlam (hJ lam hlam).1 (hJ _ hL).1 (hprev _ hL) (hstep lam hlam')
      rw [neg_div] at h
      have hpow := decay_pow_mono hlam hrate
      exact h.trans (mul_le_mul (le_max_left _ _) hpow (by positivity) (D'0 _ _ _))
    · have hlam0 : 0 < lam := by linarith
      have hL0 : lam ≤ L₀ := le_of_not_ge hlam'
      have hm := Real.rpow_le_rpow hlam0.le hL0 hb'
      have hg : J₀ ≤ (J₀ * L₀ ^ β') * lam ^ (-β') := by
        calc
          J₀ = J₀ * (lam ^ β' * lam ^ (-β')) := by
            rw [← Real.rpow_add hlam0, add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ _ := by
            rw [← mul_assoc]
            gcongr
      exact (hJ lam hlam).2.trans (hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have h1 : ∀ lam, 1 ≤ lam → J lam ≤ D₁ * lam ^ (-(17 / 9 : ℝ)) := by
    refine boost hJ₀ (by norm_num) hbase fun lam hlam => ?_
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hJ lam hlam).2
  exact boost (D'0 _ _ _) (by norm_num) (hsecond _ le_rfl) h1

end KineticRiesz.Impl.LaneF.ContinuumUltra
