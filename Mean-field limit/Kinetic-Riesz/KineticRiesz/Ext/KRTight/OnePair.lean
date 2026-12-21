module
public import KineticRiesz.Ext.KRTight.Rows
public import KineticRiesz.Ext.KRTight.Moment

/-! Orthogonality conditional on one tagged label, retaining only second-variable
centering. This is the conditional version of PropGradientAux.sum_centered_sq.
We use the checked update formula to avoid any pointwise integrability requirement. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Impl.LaneB.LemStats

variable {d : ℕ}

private theorem onePair_sq {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {N : ℕ} (i : Fin N) {b : Phase d → Phase d → Pos d}
    (hb : MemLp (Function.uncurry b) 2 (μ.prod μ))
    (hc : ∀ᵐ x ∂μ, ∫ y, b x y ∂μ = 0) :
    let P := Measure.pi (fun _ : Fin N => μ)
    let S := Finset.univ.erase i
    let U := fun Z : Config d N => ∑ j ∈ S, b (Z i) (Z j)
    MemLp U 2 P ∧ ∫ Z, ‖U Z‖^2 ∂P =
      S.card * ∫ z, ‖Function.uncurry b z‖^2 ∂μ.prod μ := by
  intro P S U
  let B := fun j (Z : Config d N) => b (Z i) (Z j)
  have hi (j : Fin N) (hj : j ∈ S) := (Finset.mem_erase.mp hj).1.symm
  have hp (j : Fin N) (hj : j ∈ S) : MemLp (B j) 2 P :=
    hb.comp_measurePreserving (measurePreserving_pair μ (hi j hj))
  refine ⟨memLp_finsetSum S hp,?_⟩
  have hint (j : Fin N) (hj : j ∈ S) (k : Fin N) (hk : k ∈ S) :
      Integrable (fun Z => ⟪B j Z, B k Z⟫) P := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hp j hj).toLp (hp k hk).toLp).congr ?_
    filter_upwards [(hp j hj).coeFn_toLp, (hp k hk).coeFn_toLp] with Z h₁ h₂
    rw [h₁,h₂]
  have hoff (j : Fin N) (hj : j ∈ S) (k : Fin N) (hk : k ∈ S) (hkj : k ≠ j) :
      ∫ Z, ⟪B j Z, B k Z⟫ ∂P = 0 := by
    rw [integral_eq_integral_update (fun _ : Fin N => μ) k (hint j hj k hk)]
    refine integral_eq_zero_of_ae ?_
    have hpair : ∀ᵐ x ∂μ, Integrable (b x) μ ∧ ∫ y, b x y ∂μ = 0 :=
      (hb.integrable one_le_two).prod_right_ae.and hc
    filter_upwards [(measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hpair]
      with Z hZ
    simp only [B, Function.update_of_ne (hi k hk), Function.update_of_ne hkj.symm,
      Function.update_self]
    rw [integral_inner hZ.1, hZ.2, inner_zero_right]; rfl
  have hexp (Z : Config d N) : ‖U Z‖ ^ 2 = ∑ j ∈ S, ∑ k ∈ S, ⟪B j Z, B k Z⟫ := by
    unfold U
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun j _ => inner_sum _ _ _
  simp only [hexp]
  rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hint j hj k hk]
  have hdiag (j : Fin N) (hj : j ∈ S) :
      ∫ Z, ∑ k ∈ S, ⟪B j Z, B k Z⟫ ∂P =
      ∫ z, ‖Function.uncurry b z‖^2 ∂μ.prod μ := by
    rw [integral_finsetSum _ (hint j hj), Finset.sum_eq_single j
      (fun k hk hkj => hoff j hj k hk hkj) (fun h => absurd hj h)]
    simp only [real_inner_self_eq_norm_sq]
    have hmp := measurePreserving_pair μ (hi j hj)
    have h := integral_map (μ := P) hmp.measurable.aemeasurable
      (f := fun z => ‖Function.uncurry b z‖^2)
      (by rw [hmp.map_eq]; exact (hb.integrable_norm_pow (by norm_num)).aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h.symm
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]

private theorem eLpNorm_sq_int {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f : X → Pos d} (hf : MemLp f 2 ν) :
    eLpNorm f 2 ν ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂ν) := by
  rw [← eLpNorm_norm _ hf.aestronglyMeasurable,
    ← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hf.aestronglyMeasurable.norm,
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]

theorem onePair_l2 {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ) (N : ℕ) (hN : 2 ≤ N)
    (i : Fin N) (b : Phase d → Phase d → Pos d)
    (hb : AEStronglyMeasurable (Function.uncurry b) ((densMeas ρ).prod (densMeas ρ)))
    (hc : ∀ᵐ x ∂densMeas ρ, ∫ y, b x y ∂densMeas ρ = 0) :
    eLpNorm (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
      ∑ j ∈ Finset.univ.erase i, b (Z i) (Z j)) 2 (prodLaw ρ N) ≤
        2 * eLpNorm (Function.uncurry b) 2 ((densMeas ρ).prod (densMeas ρ)) := by
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := KineticRiesz.Pro.Fluct.densMeas_isProbabilityMeasure' hρ
  by_cases htop : eLpNorm (Function.uncurry b) 2 (μ.prod μ) = ∞
  · unfold μ at htop
    rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hL : MemLp (Function.uncurry b) 2 (μ.prod μ) := lt_top_iff_ne_top.mpr htop
  obtain ⟨hu,he⟩ := onePair_sq i hL hc
  let c := Real.sqrt N / (N-1:ℝ)
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0:ℝ) < N-1 := by linarith
  have hcoeff : ‖c‖^2 * ((Finset.univ.erase i).card:ℝ) ≤ 2^2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Real.norm_eq_abs, sq_abs]
    unfold c
    rw [div_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hs : eLpNorm (fun Z : Config d N => c • ∑ j ∈ Finset.univ.erase i, b (Z i) (Z j)) 2
      (prodLaw ρ N) ^ 2 ≤ (2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ)) ^ 2 := by
    erw [eLpNorm_sq_int (hu.const_smul c),mul_pow,eLpNorm_sq_int hL]
    simp only [Pi.smul_apply,norm_smul,mul_pow]
    rw [integral_const_mul,he,← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    have hbnd := ENNReal.ofReal_le_ofReal hcoeff
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hbnd
    exact mul_le_mul_left hbnd _
  have h := ENNReal.rpow_le_rpow hs (by positivity : 0 ≤ (↑(2:ℕ) : ℝ)⁻¹)
  rw [ENNReal.pow_rpow_inv_natCast (by norm_num), ENNReal.pow_rpow_inv_natCast (by norm_num)] at h
  exact h

#print axioms onePair_l2
end KineticRiesz.Pro.Tagged
