module
public import KineticRiesz.Pro.MainCOmitCore
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem partner_cost (hd : 2 ≤ d) {s CK : ℝ}
    (hs : 0 ≤ s) (hK : KernelBounds s CK K) (hαs : 1 + s ≤ α)
    (hfm : Measurable (f t)) {Cs B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ x, ‖vlasovForce K (f t) x‖ₑ ≤ ENNReal.ofReal B)
    {R I : Phase d → ℝ≥0∞}
    (hR : ∀ x, R x * ENNReal.ofReal (f t x) ≤ ENNReal.ofReal Cs * ENNReal.ofReal (shearWeight w t x))
    (z : Phase d) {A : ℝ≥0∞}
    (hA : ∫⁻ y, I y * ENNReal.ofReal (1 + ‖y.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (shearWeight w t y) ≤ A) :
    ∫⁻ y, I y * R y * ‖K (z.1 - y.1) - vlasovForce K (f t) z.1‖ₑ ∂densAt f t ≤
      ENNReal.ofReal (2 * max CK 0 + B) * (ENNReal.ofReal Cs * A) := by
  have hne : ∀ᵐ y ∂densAt f t, y.1 ≠ z.1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_fst_ne (by omega) z.1)
  refine le_trans ?_ (mul_le_mul_right ((lintegral_densAt_le hfm (g := fun y =>
    I y * ENNReal.ofReal (1 + ‖y.1 - z.1‖ ^ (-α))) hR).trans (mul_le_mul_right hA _)) _)
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hne] with y hy
  have h := Lt_enorm_le hK hs hαs hB (hF z.1) hy.symm
  rw [norm_sub_rev z.1 y.1] at h
  exact (mul_le_mul_right h _).trans_eq (by ring)

theorem omit_arith {N r Ar α τ Cb CL Ch Cs C₂ C₃ X : ℝ}
    (hN : 2 ≤ N) (hr0 : 0 < r) (hNr : N ^ (-Ar) ≤ r)
    (hτ : 0 < τ) (hτ1 : τ ≤ 2) (hα : 0 ≤ α) (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hCh : 0 ≤ Ch) (hCs : 0 ≤ Cs) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hX : 0 ≤ X) :
    ENNReal.ofReal (Cb * N ^ (-(1 + d * Ar))) +
      ENNReal.ofReal (N-1)⁻¹ *
        (ENNReal.ofReal CL * (ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d * τ ^ (-α))) *
          ENNReal.ofReal (1+C₂) +
         ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d) * ENNReal.ofReal (1+C₂) *
          ENNReal.ofReal (N*(C₃*X))) ≤
      ENNReal.ofReal ((Cb*2^α + 2*Cs*Ch*(1+C₂)*(CL+C₃))*r^d*
        (X + 1/N * τ^(-α))) := by
  have hn : 0 < N := by linarith
  have hn' : 0 < N-1 := by linarith
  have h1 : N ^ (-(1 + d * Ar)) ≤ r ^ d * (1/N) := by
    have e : N ^ (-(1 + d * Ar)) = (N ^ (-Ar)) ^ d * (1 / N) := by
      rw [show -(1 + d * Ar) = -1 + -Ar * (d : ℕ) by ring, Real.rpow_add hn,
        Real.rpow_mul_natCast hn.le, Real.rpow_neg_one, mul_comm, one_div]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hNr d) (by positivity)
  have h2 : 1 ≤ 2^α * τ^(-α) := by
    rw [Real.rpow_neg hτ.le,←div_eq_mul_inv,one_le_div (by positivity)]
    exact Real.rpow_le_rpow hτ.le hτ1 hα
  have h3 : (N-1)⁻¹ ≤ 2/N := by
    rw [inv_eq_one_div,div_le_div_iff₀ hn' hn];linarith
  have h4 : 0 ≤ τ ^ (-α) := by positivity
  have h5 : 0 ≤ (2:ℝ)^α := by positivity
  repeat first | rw [←ENNReal.ofReal_mul (by positivity)] | rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hCb)
    (mul_le_mul_of_nonneg_right h3 (by positivity))).trans ?_
  have hc := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Cb*r^d/N by positivity)
  have hf : 0 ≤ Cb * 2^α * N * X + 2*Cs*Ch*(1+C₂)*(CL*N*X+C₃*τ^(-α)) := by positivity
  field_simp at hc ⊢
  linarith

#print axioms omit_arith
end KineticRiesz.Pro.MainC
