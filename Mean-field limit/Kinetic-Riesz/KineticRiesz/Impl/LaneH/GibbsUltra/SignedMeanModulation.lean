module

public import KineticRiesz.Impl.LaneH.GibbsUltra.SignedPotential

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Topology InformationTheory Set KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneF
open scoped ENNReal ContDiff

theorem mean_signedModEnergy_bound {d N : ℕ} {s : ℝ} {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀)
    (hpot : Integrable (fun z => potP s f₀ z.1) (densMeas f₀) ∧
      (∫ z, potP s f₀ z.1 ∂densMeas f₀) = potI s f₀)
    (hC : vlasovEnergy s f₀ = ((kineticPart f₀).toReal + potI s f₀) / 2)
    (hK : kineticPart f₀ < ⊤) (hN : 1 ≤ N) (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hmap : ∀ i, μ.map (fun Z => Z i) = densMeas f₀)
    (hE : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂μ ≠ ⊤) :
    Integrable (modEnergy (N := N) s f₀) μ ∧
      (1 / (N : ℝ)) * |∫ Z, modEnergy s f₀ Z ∂μ| ≤
        (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂μ).toReal := by
  have hdm := isProbabilityMeasure_densMeas' hf
  set H := vlasovEnergy s f₀ with hHdef
  have hkin : Integrable (fun z : Phase d => ‖z.2‖ ^ 2) (densMeas f₀) ∧
      ∫ z, ‖z.2‖ ^ 2 ∂(densMeas f₀) = (kineticPart f₀).toReal := by
    refine integrable_and_integral_of_lintegral
      (by fun_prop : Continuous fun z : Phase d => ‖z.2‖ ^ 2).aestronglyMeasurable
      (fun z => by positivity) ENNReal.toReal_nonneg ?_
    rw [ENNReal.ofReal_toReal hK.ne, densMeas, lintegral_withDensity_eq_lintegral_mul₀
      hfm.ennreal_ofReal.aemeasurable
      (by fun_prop : Measurable fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2)).aemeasurable,
      kineticPart]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hf.1 z), mul_comm]
  have htr : ∀ g : Phase d → ℝ, Integrable g (densMeas f₀) → ∀ i,
      Integrable (fun Z : Config d N => g (Z i)) μ ∧
        ∫ Z, g (Z i) ∂μ = ∫ z, g z ∂(densMeas f₀) := by
    intro g hg i
    have hmi : AEMeasurable (fun Z : Config d N => Z i) μ := (measurable_pi_apply i).aemeasurable
    rw [← hmap i] at hg ⊢
    exact ⟨(integrable_map_measure hg.aestronglyMeasurable hmi).mp hg,
      (integral_map hmi hg.aestronglyMeasurable).symm⟩
  have hk : ∀ i, Integrable (fun Z : Config d N => ‖(Z i).2‖ ^ 2) μ ∧
      ∫ Z, ‖(Z i).2‖ ^ 2 ∂μ = (kineticPart f₀).toReal := fun i =>
    ⟨(htr _ hkin.1 i).1, (htr _ hkin.1 i).2.trans hkin.2⟩
  have hp : ∀ i, Integrable (fun Z : Config d N => potP s f₀ (Z i).1) μ ∧
      ∫ Z, potP s f₀ (Z i).1 ∂μ = potI s f₀ := fun i =>
    ⟨(htr _ hpot.1 i).1, (htr _ hpot.1 i).2.trans hpot.2⟩
  have hV := restore_measurable_rieszPotential (d := d) s
  have hPm : Measurable (particleEnergy (d := d) (N := N) s) := by
    unfold particleEnergy
    refine ((Finset.measurable_sum _ fun i _ => ?_).const_mul _).add
      ((Finset.measurable_sum _ fun p _ => ?_).const_mul _)
    · fun_prop
    · exact hV.comp ((measurable_pi_apply p.1).fst.sub (measurable_pi_apply p.2).fst)
  have hHint : Integrable (fun Z => particleEnergy s Z - H) μ := by
    refine ⟨(hPm.sub measurable_const).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [Real.enorm_eq_ofReal_abs]
    exact lt_top_iff_ne_top.mpr hE
  have hPint : Integrable (particleEnergy (N := N) s) μ := by
    exact (hHint.add (integrable_const H)).congr (Filter.Eventually.of_forall fun Z => by simp)
  have hD : modEnergy (N := N) s f₀ = fun Z => (N : ℝ) * particleEnergy s Z -
      (1 / 2) * ∑ i, ‖(Z i).2‖ ^ 2 - ∑ i, potP s f₀ (Z i).1 + (N : ℝ) * potI s f₀ / 2 :=
    funext (modEnergy_eq_particleEnergy s f₀ hN)
  have hI1 : Integrable (fun Z : Config d N => ∑ i, ‖(Z i).2‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (hk i).1
  have hI2 : Integrable (fun Z : Config d N => ∑ i, potP s f₀ (Z i).1) μ :=
    integrable_finsetSum _ fun i _ => (hp i).1
  have hA := (hPint.const_mul (N : ℝ)).sub (hI1.const_mul (1 / 2))
  have hDint : Integrable (modEnergy (N := N) s f₀) μ := by
    rw [hD]
    exact (hA.sub hI2).add (integrable_const _)
  refine ⟨hDint, ?_⟩
  have hH : H = ((kineticPart f₀).toReal + potI s f₀) / 2 := hC
  have hval : ∫ Z, modEnergy s f₀ Z ∂μ = (N : ℝ) * ((∫ Z, particleEnergy s Z ∂μ) - H) := by
    have hPN : Integrable (fun Z => (N : ℝ) * particleEnergy s Z) μ := hPint.const_mul _
    have hK' : Integrable (fun Z : Config d N => 1 / 2 * ∑ i, ‖(Z i).2‖ ^ 2) μ := hI1.const_mul _
    have hA' : Integrable (fun Z => (N : ℝ) * particleEnergy s Z - 1 / 2 * ∑ i, ‖(Z i).2‖ ^ 2) μ := hA
    have hB' : Integrable (fun Z => (N : ℝ) * particleEnergy s Z - 1 / 2 * ∑ i, ‖(Z i).2‖ ^ 2 -
        ∑ i, potP s f₀ (Z i).1) μ := hA.sub hI2
    rw [hD]
    beta_reduce
    rw [integral_add hB' (integrable_const _), integral_sub hA' hI2,
      integral_sub hPN hK', integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hk i).1, integral_finsetSum _ fun i _ => (hp i).1]
    simp only [fun i => (hk i).2, fun i => (hp i).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, one_smul]
    rw [hH]
    ring
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [hval, abs_mul, abs_of_pos hn, ← mul_assoc, one_div, inv_mul_cancel₀ hn.ne', one_mul]
  have hsub : ∫ Z, particleEnergy s Z ∂μ - H = ∫ Z, (particleEnergy s Z - H) ∂μ := by
    rw [integral_sub hPint (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
  simp only [Real.norm_eq_abs]


/-- Exact-marginal mean bound and uniform Gibbs comparison for signed potentials,
including the logarithmic failure family. The input partition estimate must apply
to the original product reference and the entire specified inverse-temperature range. -/
theorem eqGibbs_of_compact_exactMargs {d : ℕ} {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hfs : ContDiff ℝ ∞ f₀) (hK : HasCompactSupport f₀)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hSym : ∀ N, IsSymmetric (Q N)) (hInit : InitCond f₀ Q) (hEnergy : EnergyCond s f₀ Q)
    (hKL : ∀ᶠ N : ℕ in atTop, klDiv (Q N) (prodLaw f₀ N) ≠ ⊤)
    (B : ℝ)
    (hZ : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
      partitionFn s N f₀ β ≠ 0 ∧ partitionFn s N f₀ β ≠ ⊤ ∧
      (1 / (N : ℝ)) * |Real.log (partitionFn s N f₀ β).toReal| ≤ ε) :
    EqGibbs s f₀ Q B := by
  obtain ⟨hW,hPm,hJ,hI,hC⟩ := signedPotential_compact hs hf hfs hK
  have hD (N : ℕ) : Measurable (modEnergy (N := N) s f₀) := by
    have he (i : Fin N) : Measurable (fun Z : Config d N => (Z i).1) := (measurable_pi_apply i).fst
    unfold modEnergy
    refine ((((Finset.measurable_sum _ fun p _ => ?_).const_mul _).sub
      (Finset.measurable_sum _ fun i _ => hPm.comp (he i)))).add measurable_const
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : p < j
    · simp only [hij,ite_true]
      exact (restore_measurable_rieszPotential s).comp ((he p).sub (he j))
    · simpa only [hij,ite_false] using (measurable_const (a := (0:ℝ)) :
        Measurable (fun _ : Config d N => (0:ℝ)))
  obtain ⟨⟨hKfin,_,_⟩,_,hLim⟩ := hEnergy
  have hFin : ∀ᶠ N : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N) < 1 :=
    hLim.eventually (gt_mem_nhds zero_lt_one)
  have hM : ∀ᶠ N : ℕ in atTop, Integrable (modEnergy (N := N) s f₀) (Q N) ∧
      (1 / (N : ℝ)) * |∫ Z, modEnergy s f₀ Z ∂(Q N)| ≤
        (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f₀| ∂(Q N)).toReal := by
    filter_upwards [hFin,eventually_ge_atTop 1] with N hEN hN
    obtain ⟨n,rfl⟩ : ∃ n, N = 1+n := ⟨N-1,by omega⟩
    exact mean_signedModEnergy_bound hf hfs.continuous.measurable ⟨hJ,hI⟩ hC hKfin hN _
      (map_eval_of_symm hf (hSym _) (hInit.1 n)) (ne_top_of_lt hEN)
  refine eqGibbs_of_signed_entropy hf hW Q hKL (fun N => (hD N).aestronglyMeasurable)
    (hM.mono fun _ h => h.1) ?_ B hZ
  intro ε hε
  have hl : Tendsto (fun N => (∫⁻ Z,
      ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f₀| ∂(Q N)).toReal) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLim
    rw [ENNReal.toReal_zero] at hh
    exact hh
  filter_upwards [hM,hl.eventually (eventually_le_nhds hε)] with N hg hN using hg.2.trans hN

end KineticRiesz.Impl.LaneH.GibbsUltra
