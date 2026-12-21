module

public import KineticRiesz.Impl.LaneH.GibbsUltra.MeanKinetic
public import KineticRiesz.Impl.LaneH.GibbsUltra.PotBound

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Filter Topology KineticRiesz InformationTheory
open KineticRiesz.LaneH
open scoped ENNReal

/-- The Gibbs comparison of the actual laws of the Schwartz alternative of th:slow(2),
where only marginal entropy convergence, not equality of one-particle marginals, is available. -/
theorem eqGibbs_of_initEntropyCond {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hfm : Measurable f₀)
    (hρ : ∀ x, spatialDensity f₀ x ≤ M)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ∀ N, IsSymmetric (Q N)) (hi : InitEntropyCond f₀ Q) (he : EnergyCond s f₀ Q)
    (hKL : ∀ᶠ N in atTop, klDiv (Q N) (prodLaw f₀ N) ≠ ⊤) (B : ℝ) :
    EqGibbs s f₀ Q B := by
  have := isProbabilityMeasure_densMeas' hf
  have : IsProbabilityMeasure (prodLaw f₀ 1) := by rw [prodLaw]; infer_instance
  have hW := modEnergyWellDefined_of_bounded hs hsd hf hfm hρ
  set g : Phase d → ℝ := fun z => potP s f₀ z.1
  obtain ⟨hm, C, hC, hbound⟩ := potP_data hs hsd hf hfm hρ
  have hgm : Measurable g := hm.comp measurable_fst
  have hgC : ∀ z, |g z| ≤ C := fun z => hbound z.1
  have hg0 : ∀ z, 0 ≤ g z := fun z => potP_nonneg hs hf.1 z.1
  have hK_int : Integrable (fun z : Phase d => ‖z.2‖ ^ 2) (densMeas f₀) ∧
      ∫ z, ‖z.2‖ ^ 2 ∂(densMeas f₀) = (kineticPart f₀).toReal := by
    refine integrable_and_integral_of_lintegral
      (by fun_prop : Continuous fun z : Phase d => ‖z.2‖ ^ 2).aestronglyMeasurable
      (fun _ => by positivity) ENNReal.toReal_nonneg ?_
    rw [ENNReal.ofReal_toReal he.1.1.ne,
      KineticRiesz.Impl.LaneF.restore_kinetic_eq hf]
  have hK_one : Integrable (fun W : Config d 1 => ‖(W 0).2‖ ^ 2) (prodLaw f₀ 1) := by
    have hm0 : AEMeasurable (fun W : Config d 1 => W 0) (prodLaw f₀ 1) :=
      (measurable_pi_apply 0).aemeasurable
    have hMap := map_eval_prodLaw hf (0 : Fin 1)
    rw [← hMap] at hK_int
    exact (integrable_map_measure hK_int.1.aestronglyMeasurable hm0).mp hK_int.1
  have hK_eq : ∫ W : Config d 1, ‖(W 0).2‖ ^ 2 ∂(prodLaw f₀ 1) = (kineticPart f₀).toReal :=
    (integral_one_prod hf (measurable_snd.norm.pow_const 2)).trans hK_int.2
  have hPair := V_pair_prodLaw hs hf hW (show (0 : Fin 2) ≠ 1 by decide)
  have hH : vlasovEnergy s f₀ =
      (∫ W : Config d 1, ‖(W 0).2‖ ^ 2 ∂(prodLaw f₀ 1)) / 2 +
      (∫ W : Config d 2, rieszPotential s ((W 0).1 - (W 1).1) ∂(prodLaw f₀ 2)) / 2 := by
    rw [vlasovEnergy_eq hs hf hfm hW, hK_eq, hPair.2]
    ring
  have hK := tendsto_particleKinetic hs Q hQ hi he rfl rfl hK_one hPair.1 hH
  rw [hK_eq] at hK
  obtain ⟨hEfin, hE⟩ := energyComponents hs Q he
  set P := fun (N : ℕ) (Z : Config d N) => (2 * (N : ℝ))⁻¹ * ∑ i, g (Z i)
  have hI : ∀ N (i : Fin N), Integrable (fun Z : Config d N => g (Z i)) (Q N) :=
    fun N i => Integrable.of_bound (hgm.comp (measurable_pi_apply i)).aestronglyMeasurable C
      (Eventually.of_forall fun Z => by simpa only [Real.norm_eq_abs] using hgC (Z i))
  have hPI : ∀ N, Integrable (P N) (Q N) :=
    fun N => (integrable_finsetSum _ fun i _ => hI N i).const_mul _
  have hpot : ∫ z, g z ∂(densMeas f₀) = potI s f₀ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgm.aestronglyMeasurable,
      lintegral_potP_densMeas hs hf hW, ENNReal.toReal_ofReal (potI_nonneg hs hf.1)]
  have hP' := (tendsto_projected_test Q hi (by decide : 1 ≤ 1)
    (hgm.comp (measurable_pi_apply (0 : Fin 1))) hC (fun W => hgC (W 0))).div_const 2
  simp only [Function.comp_apply] at hP'
  rw [integral_one_prod hf hgm, hpot] at hP'
  have hP : Tendsto (fun N => ∫ Z, P N Z ∂(Q N)) atTop (𝓝 (potI s f₀ / 2)) := by
    apply hP'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    simpa only [projection_of_le f₀ Q hN, P] using
      (one_expectation hN (hQ N) hgm (hI N)).symm
  have hdecomp : ∀ N, 1 ≤ N → ∀ Z : Config d N, modEnergy s f₀ Z =
      (N : ℝ) * (particleEnergy s Z - particleKinetic Z - 2 * P N Z + potI s f₀ / 2) := by
    intro N hN Z
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [modEnergy_eq_particleEnergy s f₀ hN]
    unfold particleKinetic P g
    field_simp
  have hI' : ∀ᶠ N in atTop, Integrable (modEnergy (N := N) s f₀) (Q N) ∧
      (1 / (N : ℝ)) * (∫ Z, modEnergy s f₀ Z ∂(Q N)) =
        (∫ Z, particleEnergy s Z ∂(Q N)) - (∫ Z, particleKinetic Z ∂(Q N))
          - 2 * (∫ Z, P N Z ∂(Q N)) + potI s f₀ / 2 := by
    filter_upwards [hEfin, eventually_ge_atTop (1 : ℕ)] with N hEn hN
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb₀ : Integrable (fun Z => particleEnergy s Z - particleKinetic Z) (Q N) :=
      hEn.1.sub hEn.2.1
    have hb : Integrable (fun Z => particleEnergy s Z - particleKinetic Z - 2 * P N Z) (Q N) :=
      hb₀.sub ((hPI N).const_mul 2)
    have hA : Integrable (fun Z => particleEnergy s Z - particleKinetic Z
        - 2 * P N Z + potI s f₀ / 2) (Q N) := hb.add (integrable_const _)
    refine ⟨(hA.const_mul (N : ℝ)).congr (Eventually.of_forall fun Z => (hdecomp N hN Z).symm), ?_⟩
    simp_rw [hdecomp N hN]
    rw [integral_const_mul, integral_add hb (integrable_const _),
      integral_sub hb₀ ((hPI N).const_mul 2),
      integral_sub hEn.1 hEn.2.1, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    field_simp
  have ht := ((hE.sub hK).sub (hP.const_mul 2)).add (tendsto_const_nhds (x := potI s f₀ / 2))
  have hlim : vlasovEnergy s f₀ - (kineticPart f₀).toReal / 2 -
        2 * (potI s f₀ / 2) + potI s f₀ / 2 = 0 := by
    rw [vlasovEnergy_eq hs hf hfm hW]
    ring
  rw [hlim] at ht
  have hfull := ht.congr' (hI'.mono fun N hN => hN.2.symm)
  refine eqGibbs_of_entropy hs hsd hf hfm hρ hW Q hKL (hI'.mono fun _ => And.left) ?_ B
  intro ε hε
  have ht' := Metric.tendsto_nhds.mp hfull ε hε
  filter_upwards [ht', eventually_ge_atTop (1 : ℕ)] with N hN h1
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity)] at hN
  exact hN.le

end KineticRiesz.Impl.LaneH.GibbsUltra
