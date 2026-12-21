module
public import KineticRiesz.Impl.LaneH.SlowUltra.BranchEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.Product
public import KineticRiesz.LaneG.FailureUStat
public import KineticRiesz.LaneG.Scaling
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneH
open KineticRiesz.LaneG.Scaling
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

theorem particleEnergy_nonnegative {s : ℝ} (hs : 0 < s) {N : ℕ} (Z : Config d N) :
    0 ≤ particleEnergy s Z :=
  by
    unfold particleEnergy
    apply add_nonneg
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => rieszPotential_nonneg_of_pos hs _)

theorem particleEnergy_measurable (s : ℝ) (N : ℕ) :
    Measurable (particleEnergy (d := d) (N := N) s) := by
  unfold particleEnergy
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    ((measurable_snd.comp (measurable_pi_apply i)).norm.pow_const _))).add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (KineticRiesz.Impl.LaneD.X7g.measurable_rieszPotential s).comp
        ((measurable_fst.comp (measurable_pi_apply i.1)).sub (measurable_fst.comp (measurable_pi_apply i.2)))))

theorem mean_particleEnergy_prod_le {s : ℝ} (hs : 0 < s)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgm : Measurable g) (hEg : VlasovEnergyFinite s g)
    (N : ℕ) :
    Integrable (particleEnergy s) (prodLaw g N) ∧
      (∫ Z, particleEnergy s Z ∂(prodLaw g N)) ≤ vlasovEnergy s g := by
  let ν := densMeas g
  have : IsProbabilityMeasure ν := restore_densMeas_isProb hg
  let K : Phase d → ℝ := fun z => ‖z.2‖^2
  let F : Phase d × Phase d → ℝ := fun p => rieszPotential s (p.1.1 - p.2.1)
  have hmK : Measurable K := (measurable_snd.norm.pow_const _)
  have hmF : Measurable F := (KineticRiesz.Impl.LaneD.X7g.measurable_rieszPotential s).comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hEK : ∫⁻ z, ENNReal.ofReal (K z) ∂ν = kineticPart g := restore_kinetic_eq hg
  have hEF : ∫⁻ p, ENNReal.ofReal (F p) ∂(ν.prod ν) = interactionPos s g :=
    lintegral_pair_densMeas hgm ((KineticRiesz.Impl.LaneD.X7g.measurable_rieszPotential s).comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hnK (z : Phase d) : 0 ≤ K z := sq_nonneg _
  have hnF (p : Phase d × Phase d) : 0 ≤ F p := rieszPotential_nonneg_of_pos hs _
  have hIK : Integrable K ν := (lintegral_ofReal_ne_top_iff_integrable hmK.aestronglyMeasurable
    (ae_of_all _ hnK)).1 (hEK.trans_ne hEg.1.ne)
  have hIF : Integrable F (ν.prod ν) := (lintegral_ofReal_ne_top_iff_integrable hmF.aestronglyMeasurable
    (ae_of_all _ hnF)).1 (hEF.trans_ne hEg.2.1.ne)
  have hHK : (∫ z, K z ∂ν) = (kineticPart g).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnK) hmK.aestronglyMeasurable,hEK]
  have hHF : (∫ p, F p ∂(ν.prod ν)) = (interactionPos s g).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnF) hmF.aestronglyMeasurable,hEF]
  let P := prodLaw g N
  have hPair := fun (i j : Fin N) (hij : i ≠ j) => integrable_pair_pi ν hij hIF
  have hEval (i : Fin N) : Integrable (fun Z : Config d N => K (Z i)) P := by
    have hh := hIK
    change Integrable K (densMeas g) at hh
    rw [← prodLaw_eval N i hg] at hh
    exact hh.comp_measurable (measurable_pi_apply i)
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  have hSP : ∀ p ∈ S, Integrable (fun Z : Config d N => F (Z p.1, Z p.2)) P :=
    fun p hp => hPair _ _ (Finset.mem_filter.mp hp).2.ne
  have hI1 : Integrable (fun Z : Config d N => (2*(N:ℝ))⁻¹ * ∑ i, K (Z i)) P :=
    (integrable_finsetSum _ fun i _ => hEval i).const_mul _
  have hI2 : Integrable (fun Z : Config d N => ((N:ℝ)^2)⁻¹ * ∑ p ∈ S, F (Z p.1,Z p.2)) P :=
    (integrable_finsetSum _ hSP).const_mul _
  refine ⟨hI1.add hI2,?_⟩
  change (∫ Z, (2*(N:ℝ))⁻¹ * ∑ i, K (Z i) + ((N:ℝ)^2)⁻¹ * ∑ p ∈ S, F (Z p.1,Z p.2) ∂P) ≤ _
  rw [integral_add hI1 hI2,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => hEval i),integral_finsetSum _ hSP]
  have heval (i : Fin N) : ∫ Z, K (Z i) ∂P = (kineticPart g).toReal :=
    (integral_eval_pi ν i hIK.aestronglyMeasurable).trans hHK
  have hpair (p : Fin N × Fin N) (hp : p ∈ S) :
      (∫ Z, F (Z p.1,Z p.2) ∂P) = (interactionPos s g).toReal :=
    (integral_pair_pi ν (Finset.mem_filter.mp hp).2.ne hmF).trans hHF
  simp_rw [heval]
  rw [Finset.sum_congr rfl hpair,Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul]
  rw [vlasovEnergy,interactionNeg_eq_zero hs,ENNReal.toReal_zero,sub_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add]
    have hh : S.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem (fun p _ => Fin.elim0 p.1))
    simp only [hh,Nat.cast_zero,zero_mul,mul_zero]
    positivity
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hNn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc := card_pairs_lt N
  change (S.card : ℝ)*2 = (N:ℝ) * ((N:ℝ)-1) at hc
  have hc' : (S.card : ℝ) = (N:ℝ) * ((N:ℝ)-1)/2 := by linarith
  have h₁ : (2*(N:ℝ))⁻¹ * ((N:ℝ)*(kineticPart g).toReal) =
      (kineticPart g).toReal/2 := by field_simp
  have h₂ : ((N:ℝ)^2)⁻¹ * (S.card:ℝ) ≤ 1/2 := by
    rw [hc',inv_mul_eq_div,div_le_iff₀ (by positivity)]
    nlinarith
  rw [h₁,← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right h₂ (ENNReal.toReal_nonneg (a := interactionPos s g))]

end KineticRiesz.Impl.LaneH.SlowUltra
