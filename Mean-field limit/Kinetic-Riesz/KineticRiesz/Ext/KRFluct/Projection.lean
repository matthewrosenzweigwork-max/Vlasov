module
public import KineticRiesz.Ext.KRFluct.Centered
public import KineticRiesz.Ext.KRIBP.Source

/-! Hoeffding projection for the actual derivative-force interaction. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion (isProbabilityMeasure_densMeas_sol measurable_kernel)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
theorem projection_formula (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (a : Icc (0:ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C) (y : Phase d) :
    (∫ x, rowForce K (f a) g x y ∂densMeas (f a)) =
      linSource K (f a) g y - ∫ z, linSource K (f a) g z ∂densMeas (f a) := by
  let μ := densMeas (f a)
  let F (x : Phase d) := fderiv ℝ g x (0, vlasovForce K (f a) x.1)
  let b (x z : Phase d) := fderiv ℝ g x (0, K (x.1-z.1))
  let H := rowForce K (f a) g
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf hsol a.2
  have he (x z : Phase d) : H x z = b x z - F x := by
    unfold H rowForce b F
    rw [← map_sub]
    simp
  obtain ⟨_,_,hc⟩ := centeredForce_control hd hK2 hs hKb hr hw hf hsol hZ
  have hi : Integrable (Function.uncurry H) (μ.prod μ) :=
    (hc a a.2 g C hg fun x => (hC x).2).1
  have hb (z : Phase d) : Integrable (fun x => b x z) μ :=
    linSource_integrable hd hK2 hs hKb hr hw hsol a g hg hC z
  have hF : Integrable F μ := by
    obtain ⟨z,hz⟩ := hi.prod_left_ae.exists
    refine ((hb z).sub hz).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply,Function.uncurry,he,sub_sub_cancel]
  have hproj (z : Phase d) : ∫ x, H x z ∂μ = linSource K (f a) g z - ∫ x, F x ∂μ := by
    simp_rw [he]
    rw [integral_sub (hb z) hF, linSource_eq hd hK2 hs hKb hr hw hf hsol a g hg hC z]
  have hmean : ∫ z, linSource K (f a) g z ∂μ = ∫ x, F x ∂μ := by
    have hsource (z : Phase d) : linSource K (f a) g z = (∫ x, H x z ∂μ) + ∫ x, F x ∂μ :=
      (sub_eq_iff_eq_add.mp (hproj z).symm)
    have hr0 (x : Phase d) : ∫ z, H x z ∂μ = 0 := rowForce_zero hf hsol a.2 g x
    have h0 : ∫ z, (∫ x, H x z ∂μ) ∂μ = 0 := by
      change (∫ z, (∫ x, Function.uncurry H (x,z) ∂μ) ∂μ) = 0
      rw [← integral_prod_symm _ hi, integral_prod _ hi]
      simp only [Function.uncurry, hr0, integral_zero]
    have hin : Integrable (fun z => ∫ x, H x z ∂μ) μ := hi.integral_prod_right
    simp_rw [hsource]
    rw [integral_add hin (integrable_const _), h0, integral_const, probReal_univ,
      one_smul, zero_add]
  exact (hproj y).trans (congrArg (linSource K (f a) g y - ·) hmean.symm)

def discrepancy (K : Pos d → Pos d) (ρ : Phase d → ℝ) (Z : Config d N) (i : Fin N) :=
  (newtonField K Z i).2 - vlasovForce K ρ (Z i).1

theorem excl_card (hN : 2 ≤ N) (i : Fin N) :
    ((Finset.univ.filter (· ≠ i)).card : ℝ) = (N:ℝ)-1 := by
  rw [show Finset.univ.filter (· ≠ i) = Finset.univ.erase i by ext j; simp,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega), Nat.cast_one]

theorem excl_sum (hN : 2 ≤ N) (v : Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), v j = ((N:ℝ)-1) * ∑ j, v j := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [show ∀ i : Fin N, (j ≠ i) = (i ≠ j) from fun i => propext ne_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, excl_card hN]

theorem row_discrepancy (hN : 2 ≤ N) (K : Pos d → Pos d) (ρ g : Phase d → ℝ)
    (Z : Config d N) (i : Fin N) :
    ((N:ℝ)-1)⁻¹ * (∑ j ∈ Finset.univ.filter (· ≠ i), rowForce K ρ g (Z i) (Z j)) =
      fderiv ℝ g (Z i) (0, discrepancy K ρ Z i) := by
  let L := (fderiv ℝ g (Z i)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  let F := vlasovForce K ρ (Z i).1
  let k (j : Fin N) := K ((Z i).1 - (Z j).1)
  have h1 : ((N:ℝ)-1) ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  change ((N:ℝ)-1)⁻¹ * ∑ j ∈ Finset.univ.filter (· ≠ i), L (k j - F) =
    L (((N:ℝ)-1)⁻¹ • (∑ j ∈ Finset.univ.filter (· ≠ i), k j) - F)
  simp_rw [map_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, excl_card hN,
    map_smul, smul_eq_mul, map_sum]
  field_simp
theorem residual_formula (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (a : Icc (0:ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C) (hN : 2 ≤ N) (Z : Config d N) :
    residual (centeredForce K (f a) g) Z = (Real.sqrt N)⁻¹ * ∑ i,
      (fderiv ℝ g (Z i) (0, discrepancy K (f a) Z i) - linSource K (f a) g (Z i) +
        ∫ z, linSource K (f a) g z ∂densMeas (f a)) := by
  let S (i : Fin N) := linSource K (f a) g (Z i) - ∫ z, linSource K (f a) g z ∂densMeas (f a)
  have h1 : ((N:ℝ)-1) ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have he (i j : Fin N) : centeredForce K (f a) g (Z i) (Z j) =
      rowForce K (f a) g (Z i) (Z j) - S j := by
    unfold centeredForce removeFirst S
    rw [projection_formula hd hK2 hs hKb hr hw hf hsol hZ a g hg hC]
  unfold residual
  simp_rw [he, Finset.sum_sub_distrib]
  rw [excl_sum hN S, mul_assoc, mul_sub, inv_mul_cancel_left₀ h1,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [row_discrepancy hN]
  rw [Finset.sum_sub_distrib]
  ring

#print axioms residual_formula
end KineticRiesz.Pro.Fluct
