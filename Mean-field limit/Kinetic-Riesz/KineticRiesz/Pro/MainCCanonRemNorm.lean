module
public import KineticRiesz.Pro.MainCCanonRemProjection
public import KineticRiesz.Pro.MainCEqualSplit
public import KineticRiesz.Pro.MainCUstatL1

/-! Exact finite-N bound after removing the raw velocity-window position term. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]

theorem projected_mid_norm (hN : 2 ≤ N)
    {p : ℝ} (hp : 1 ≤ p)
    {Y U : Config d N → ℝ} {S G W J D : Phase d → Phase d → ℝ}
    {A B C E F : ℝ≥0∞}
    (hy : ∀ᵐ Z ∂Measure.pi (fun _ : Fin N => μ),
      Y Z = U Z + ((N:ℝ)-2)/(N-1) * (ustat S Z - ustat G Z - ustat W Z) -
        ((N:ℝ)-1)⁻¹ * ustat D Z)
    (hu : eLpNorm U (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤ A)
    (hs : eLpNorm (ustat (N:=N) S) (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤ B)
    (hj : Function.uncurry G =ᵐ[μ.prod μ] Function.uncurry J)
    (hc : IsCentered μ μ J)
    (hJ : eLpNorm (Function.uncurry J) 2 (μ.prod μ) ≤ C)
    (hw : eLpNorm (ustat (N:=N) W) 1 (Measure.pi fun _ : Fin N => μ) ≤ E)
    (hd : Measurable (Function.uncurry D))
    (hD : ∫⁻ z, ‖D z.1 z.2‖ₑ ∂μ.prod μ ≤ F) :
    eLpNorm Y 1 (Measure.pi fun _ : Fin N => μ) ≤ A + (B + 2*C + E) + 2*F := by
  let M := Measure.pi fun _ : Fin N => μ
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hg : eLpNorm (ustat (N:=N) G) 1 M ≤ 2*C := by
    have heq : ustat (N:=N) G =ᵐ[M] ustat J := Equal.ustat_eq_ae μ N hj
    rw [eLpNorm_congr_ae heq]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (((lem_stats (d:=d)).1 N μ J hc).trans (mul_le_mul_right hJ 2))
  have hh : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ)-1 := by linarith
  have he : Y =ᵐ[M] U + (((N:ℝ)-2)/(N-1)) • (ustat S - ustat G - ustat W) -
      ((N:ℝ)-1)⁻¹ • ustat D := hy
  rw [eLpNorm_congr_ae he]
  refine (eLpNorm_sub_le le_rfl).trans (add_le_add
    ((eLpNorm_add_le le_rfl).trans (add_le_add
      ((eLpNorm_le_eLpNorm_of_exponent_le h1).trans hu) ?_)) ?_)
  · rw [eLpNorm_const_smul,Real.enorm_of_nonneg (canon_ratio hN).1]
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (canon_ratio hN).2)).trans ?_
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add
      ((eLpNorm_sub_le le_rfl).trans (add_le_add
        ((eLpNorm_le_eLpNorm_of_exponent_le h1).trans hs) hg)) hw)
  · rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hn.le),
      eLpNorm_one_eq_lintegral_enorm (measurable_ustat (f:=D) hd).aestronglyMeasurable]
    refine (mul_le_mul_right ((ustat_l1 hN μ hd).trans (mul_le_mul_right hD _)) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_ofNat 2,inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hn).mpr (by linarith))

#print axioms projected_mid_norm
end KineticRiesz.Pro.MainC
