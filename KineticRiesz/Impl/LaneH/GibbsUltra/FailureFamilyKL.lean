module

public import KineticRiesz.Impl.LaneH.GibbsUltra.GibbsEntropySigned
public import KineticRiesz.LaneG.FailureDiag
public import KineticRiesz.LaneE.ProdLaw

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

/-- On the original designated sizes the finite entropy follows from the literal
positive exponent asymptotic or from the logarithmic quadratic upper bound. The
constructor's existing product rule supplies every other size. -/
theorem failureFamily_kl_finite {d m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : 0 < s ∨ (s = 0 ∧ m = 2))
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (Q : (N : ℕ) → Measure (Config d N))
    (hPad : ∀ N, ¬m ∣ N → Q N = prodLaw f₀ N)
    (hCost : 0 < s → Tendsto (fun n : ℕ =>
      klDiv (Q (m*n)) (prodLaw f₀ (m*n)) /
        ENNReal.ofReal (((m*n : ℕ) : ℝ)*Real.log ((m*n : ℕ) : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (((m:ℝ)-1)/m*((d:ℝ)/s-1)))))
    (hLog : s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c*((2*n : ℕ):ℝ)^2) ≤ klDiv (Q (2*n)) (prodLaw f₀ (2*n)) ∧
      klDiv (Q (2*n)) (prodLaw f₀ (2*n)) ≤ ENNReal.ofReal (C*((2*n : ℕ):ℝ)^2)) :
    ∀ᶠ N : ℕ in atTop, klDiv (Q N) (prodLaw f₀ N) ≠ ⊤ := by
  have ht : ∀ᶠ n : ℕ in atTop, klDiv (Q (m*n)) (prodLaw f₀ (m*n)) ≠ ⊤ := by
    rcases hs with hs | ⟨h0,rfl⟩
    · have hT := (hCost hs).eventually (gt_mem_nhds ENNReal.ofReal_lt_top)
      filter_upwards [hT] with n hN hInf
      have hInv : (ENNReal.ofReal (((m*n : ℕ) : ℝ)*Real.log ((m*n : ℕ) : ℝ)))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
      rw [hInf,div_eq_mul_inv,ENNReal.top_mul hInv] at hN
      exact (lt_irrefl _ hN)
    · obtain ⟨c,C,_,_,hC⟩ := hLog h0
      exact hC.mono fun _ h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
  filter_upwards [eventually_dvd_of_mul (R := fun N => klDiv (Q N) (prodLaw f₀ N) ≠ ⊤) hm ht] with N hN
  by_cases h : m ∣ N
  · exact hN h
  · have := LaneE.prodLaw_isProbabilityMeasure hf N
    rw [hPad N h,klDiv_self]
    exact ENNReal.zero_ne_top

end KineticRiesz.Impl.LaneH.GibbsUltra
