module
public import KineticRiesz.Pro.MainCCanonRemPairLP
public import KineticRiesz.Pro.MainCDeleteCenter
public import KineticRiesz.Pro.MainCProjLp

/-! One remaining label mean, with its own square estimate. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {G : Phase d → Phase d → ℝ}

theorem one_mean_pair (hN : 2 ≤ N) (hm : Measurable (Function.uncurry G))
    (h0 : ∀ᵐ x ∂μ, ∫ y, G x y ∂μ = 0)
    {p B : ℝ} {A : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hB : 0 ≤ B)
    (hA : A ≠ ⊤)
    (hG : eLpNorm (Function.uncurry G) (ENNReal.ofReal p) (μ.prod μ) ≤ A)
    (hcol : ∀ y, ‖∫ x, G x y ∂μ‖ ≤ B) :
    eLpNorm (ustat (N:=N) G) 1 (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (32 * (N:ℝ)^(2/p-1)) * (2*A) + ENNReal.ofReal (Real.sqrt N * B) := by
  let V := fun y => ∫ x, G x y ∂μ
  let H := fun x y => G x y - V y
  let P := Measure.pi fun _ : Fin N => μ
  have hVm : Measurable V := hm.stronglyMeasurable.integral_prod_left.measurable
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hLp : MemLp (Function.uncurry G) (ENNReal.ofReal p) (μ.prod μ) :=
    hG.trans_lt hA.lt_top
  have hi := hLp.integrable h1
  have hV : Integrable V μ := hi.integral_prod_right
  have hv0 : ∫ y, V y ∂μ = 0 := by
    unfold V
    rw [← integral_integral_swap (f:=G) hi,integral_congr_ae h0,integral_zero]
  have hhc : IsCentered μ μ H := by
    refine ⟨hi.sub (measurePreserving_snd.integrable_comp_of_integrable hV),?_,?_⟩
    · filter_upwards [hi.prod_right_ae,h0] with x hi' hz
      have hix : Integrable (G x) μ := hi'
      unfold H
      rw [integral_sub hix hV,hz,hv0,sub_zero]
    · filter_upwards [hi.prod_left_ae] with y hi'
      have hiy : Integrable (fun x => G x y) μ := hi'
      unfold H
      rw [integral_sub hiy (integrable_const _),integral_const]
      simp [V]
  have he : ustat (N:=N) G = ustat H + (fun Z => ∑ i, V (Z i)) := by
    funext Z
    let D := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
    have hsum : (∑ q ∈ D, V (Z q.2)) = ((N:ℝ)-1)*∑ i, V (Z i) := by
      unfold D
      rw [Finset.sum_filter,Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.filter_ne']
      change (∑ _ ∈ Finset.univ.erase i, V (Z i)) = _
      rw [Finset.sum_const,Finset.card_erase_of_mem
        (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one]
    have hiN : (N:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    unfold D at hsum
    simp only [Pi.add_apply,H,ustat,Finset.sum_sub_distrib,hsum,mul_sub,inv_mul_cancel_left₀ hiN,
      sub_add_cancel]
  rw [he]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_le_eLpNorm_of_exponent_le h1).trans
      ((centered_pair_p hN hhc p hp hp2).trans (mul_le_mul_right ?_ _))
    exact (eLpNorm_sub_average hp hm).trans (mul_le_mul_right hG 2)
  · have hms : Measurable fun Z : Config d N => ∑ i, V (Z i) :=
      Finset.measurable_sum _ fun i _ => hVm.comp (measurable_pi_apply i)
    rw [eLpNorm_one_eq_lintegral_enorm hms.aestronglyMeasurable]
    apply sum_centered_L1 μ hVm hv0 hB
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (B^2)) (fun x => ?_)).trans_eq (by simp)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hcol x) 2)

#print axioms one_mean_pair
end KineticRiesz.Pro.MainC
