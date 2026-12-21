module
public import KineticRiesz.Ext.KRTagMoment.Restore
public import KineticRiesz.Ext.KRTight.OnePair
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {K : Pos d → Pos d} {ρ : Phase d → ℝ}
    {b : Phase d → Phase d → Pos d}

theorem diag_L1 (hρ : IsProbDensity ρ) (hN : 2 ≤ N) (i : Fin N)
    (hd : AEStronglyMeasurable (Function.uncurry (diag K ρ b)) ((densMeas ρ).prod (densMeas ρ))) :
    eLpNorm (tagDiag K ρ b i) 1 (prodLaw ρ N) ≤
      ENNReal.ofReal (2 * (N:ℝ)^(-(1:ℝ)/2)) *
      ∫⁻ q, ‖diag K ρ b q.1 q.2‖ₑ ∂(densMeas ρ).prod (densMeas ρ) := by
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := Pro.Fluct.CenterVel.prob hρ
  let A := Finset.univ.erase i
  let X := fun j (Z : Config d N) => diag K ρ b (Z i) (Z j)
  let c := Real.sqrt N * (((N:ℝ)-1)⁻¹)^2
  have he : tagDiag K ρ b i = c • ∑ j ∈ A, X j := by
    funext Z
    simp [X,A,c,tagDiag,Finset.sum_apply]
  have hsum : eLpNorm (∑ j ∈ A, X j) 1 (prodLaw ρ N) ≤
      (A.card:ℝ≥0∞) * eLpNorm (Function.uncurry (diag K ρ b)) 1 (μ.prod μ) := by
    refine (eLpNorm_sum_le le_rfl).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum (fun j hj => ?_)
    exact (eLpNorm_comp_measurePreserving hd
      (measurePreserving_pair μ (Finset.mem_erase.mp hj).1.symm)).le
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hn1 : (0:ℝ) < N-1 := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  rw [he,eLpNorm_const_smul,Real.enorm_eq_ofReal hc]
  refine (mul_le_mul_right hsum _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hc]
  have hi : c * A.card ≤ 2 * (N:ℝ)^(-(1:ℝ)/2) := by
    unfold c A
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,neg_div,Real.rpow_neg hn.le,
      ← Real.sqrt_eq_rpow]
    field_simp
    nlinarith [Real.sq_sqrt hn.le]
  rw [eLpNorm_one_eq_lintegral_enorm hd]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hi) _

theorem mean_L1 (hρ : IsProbDensity ρ) (hN : 2 ≤ N) (i : Fin N)
    (hG : Integrable (triple (kick K ρ b)) ((densMeas ρ).prod ((densMeas ρ).prod (densMeas ρ))))
    (hz : ∀ᵐ x ∂densMeas ρ, ∫ z, cutoffMean (densMeas ρ) (kick K ρ b) x z ∂densMeas ρ = 0) :
    eLpNorm (tagMean K ρ b i) 1 (prodLaw ρ N) ≤
      2 * eLpNorm (Function.uncurry (cutoffMean (densMeas ρ) (kick K ρ b))) 2
        ((densMeas ρ).prod (densMeas ρ)) := by
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := Pro.Fluct.CenterVel.prob hρ
  have : IsProbabilityMeasure (prodLaw ρ N) := by
    change IsProbabilityMeasure
      (Measure.pi fun _ : Fin N => μ); infer_instance
  let M := cutoffMean μ (kick K ρ b)
  let X := fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
      ∑ j ∈ Finset.univ.erase i, M (Z i) (Z j)
  let c := ((N-2:ℕ):ℝ) / (N-1:ℝ)
  have hM : Integrable (Function.uncurry M) (μ.prod μ) :=
    ((triple_second μ).integrable_comp_of_integrable hG).integral_prod_left
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (0:ℝ) < N-1 := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : c ≤ 1 := by unfold c; rw [Nat.cast_sub hN,div_le_one hn1]; norm_num; linarith
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  change eLpNorm (c • X) 2 _ ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hc]
  exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hc1)).trans
    (onePair_l2 hρ N hN i M hM.aestronglyMeasurable hz)

#print axioms diag_L1
#print axioms mean_L1
end KineticRiesz.Pro.Tagged
