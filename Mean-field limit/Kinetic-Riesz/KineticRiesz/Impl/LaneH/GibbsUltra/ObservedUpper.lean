module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundPotential
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillVelocity
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Topology Set KineticRiesz KineticRiesz.LaneH InformationTheory
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

/-- For a nonnegative tilt only the upper bound for the average modulated
energy contributes to the Gibbs entropy. -/
theorem observedGibbs_eventually_upper {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hM : ∀ x, spatialDensity f₀ x ≤ M)
    (hW : ModEnergyWellDefined s f₀) (D : ℕ → Phase d → Phase d) (hD : ∀ N, Measurable (D N))
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hobs : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      observedEntropy (D N) (Q N) f₀ ≤ ENNReal.ofReal (ε * N))
    (hDQ : ∀ᶠ N : ℕ in atTop,
      Integrable (modEnergy (N := N) s f₀) (fillLaw (prodLaw f₀ N) (fun Z i => D N (Z i)) (Q N)))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (1 / (N : ℝ)) *
      (∫ Z, modEnergy s f₀ Z ∂(fillLaw (prodLaw f₀ N) (fun Z i => D N (Z i)) (Q N))) ≤ ε)
    (B : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
      observedGibbsEntropy s (D N) (Q N) f₀ β ≤ ENNReal.ofReal (ε * N) := by
  intro ε hε
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hε3 : 0 < ε / 3 := by linarith
  have hε' : 0 < ε / (3 * (max B 0 + 1)) := div_pos hε (by linarith)
  filter_upwards [log_partitionFn_div_tendsto hs hsd hf hfm hM hW B (ε / 3) hε3, hobs _ hε3, hDQ,
    hE _ hε', eventually_ge_atTop 1] with N hlog hobsN hDQN hEN hN β hβ
  obtain ⟨h0, htop, hlogN⟩ := hlog β hβ
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hDP := (integral_modEnergy_prodLaw hs hf hW hN).1.aestronglyMeasurable
  have hobs_ne : observedEntropy (D N) (Q N) f₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hobsN
  obtain ⟨hne, hle⟩ := observedGibbsEntropy_le hf (hD N) (Q N) hobs_ne hDQN hDP h0 htop
  set E := ∫ Z, modEnergy s f₀ Z ∂(fillLaw (prodLaw f₀ N) (fun Z i => D N (Z i)) (Q N))
  set L := Real.log (partitionFn s N f₀ β).toReal
  have h1 : (observedEntropy (D N) (Q N) f₀).toReal ≤ ε / 3 * N :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hobsN
  have h2 : β * E ≤ max B 0 * (ε / (3 * (max B 0 + 1)) * N) := by
    have hEN' : E ≤ ε / (3 * (max B 0 + 1)) * N := by
      have := mul_le_mul_of_nonneg_left hEN hn.le
      rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_comm] at this
    exact (mul_le_mul_of_nonneg_left hEN' hβ.1).trans (mul_le_mul_of_nonneg_right
      (hβ.2.trans (le_max_left _ _)) (by positivity))
  have h3 : max B 0 * (ε / (3 * (max B 0 + 1)) * N) ≤ ε / 3 * N := by
    have hk : max B 0 * (ε / (3 * (max B 0 + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hk hn.le
  have h4 : L ≤ ε / 3 * N := by
    have := mul_le_mul_of_nonneg_left hlogN hn.le
    rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at this
    linarith [le_abs_self L]
  rw [ENNReal.le_ofReal_iff_toReal_le hne (by positivity)]
  linarith

theorem fill_exact_one {d N : ℕ} (hN : 1 ≤ N) {f : Phase d → ℝ} (hf : IsProbDensity f)
    {P : Measure (Config d N)} [IsProbabilityMeasure P] (hPs : IsSymmetric P) (hP : P ≪ prodLaw f N)
    (hM : margLE 1 hN P = prodLaw f 1) {D : Phase d → Phase d} (hD : Measurable D) :
    let Q := fillLaw (prodLaw f N) (fun Z i => D (Z i)) P
    ∀ i, Q.map (fun Z => Z i) = densMeas f := by
  intro Q i
  have hfN := LaneE.prodLaw_isProbabilityMeasure hf N
  have hp1 := LaneE.prodLaw_isProbabilityMeasure hf 1
  have hT : Measurable (fun Z : Config d N => fun i => D (Z i)) :=
    Measurable.of_eval fun j => hD.comp (measurable_pi_apply j)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_fillLaw hT (hP.map hT)
  have had : margLE 1 hN Q = prodLaw f 1 := by
    rw [show Q = fillLaw (prodLaw f N) (fun Z i => D (Z i)) P from rfl,
      margLE_fillLaw hN hD hf P hP,hM]
    exact fillLaw_same_measure _ (Measurable.of_eval fun j => hD.comp (measurable_pi_apply j))
  obtain ⟨n,rfl⟩ : ∃ n, N = 1+n := ⟨N-1,by omega⟩
  exact map_eval_of_symm hf (fillLaw_pi_symmetric hf hD P hPs)
    (by rw [← margLE_add_eq_marg]; exact had) i

theorem normalized_modEnergy_of_filled_potential {d N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hW : ModEnergyWellDefined s f)
    (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hMarg : ∀ i, P.map (fun Z => Z i) = densMeas f)
    (hPot : Integrable (particlePotential (N := N) s) P) :
    Integrable (modEnergy (N := N) s f) P ∧
      (1/(N:ℝ)) * (∫ Z, modEnergy s f Z ∂P) = (∫ Z, particlePotential s Z ∂P) - potI s f/2 := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hEq : (modEnergy (N := N) s f) = fun Z => (N:ℝ) * particlePotential s Z -
      ∑ i, potP s f (Z i).1 + (N:ℝ)*potI s f/2 := by
    funext Z
    rw [modEnergy_eq_particleEnergy s f hN]
    change (N:ℝ) * (particleKinetic Z + particlePotential s Z) - (1/2) * ∑ i, ‖(Z i).2‖^2 -
      ∑ i, potP s f (Z i).1 + (N:ℝ)*potI s f/2 = _
    unfold particleKinetic
    field_simp
    ring
  have hp (i : Fin N) : Integrable (fun Z : Config d N => potP s f (Z i).1) P ∧
      ∫ Z, potP s f (Z i).1 ∂P = potI s f := by
    have hg := potP_eval_prodLaw hs hf hW i
    let g := fun z : Phase d => potP s f z.1
    have hm : AEMeasurable (fun Z : Config d N => Z i) (prodLaw f N) := (measurable_pi_apply i).aemeasurable
    have hmP : AEMeasurable (fun Z : Config d N => Z i) P := (measurable_pi_apply i).aemeasurable
    have H : Integrable g ((prodLaw f N).map fun Z => Z i) :=
      (integrable_map_measure (by
        rw [map_eval_prodLaw hf]
        exact (aestronglyMeasurable_potP hs hf.2.1).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp
            (⟨measurable_id,by rw [Measure.map_id]; exact withDensity_absolutelyContinuous _ _⟩ :
              QuasiMeasurePreserving (id : Phase d → Phase d) (densMeas f)
                ((volume : Measure (Pos d)).prod volume)))) hm).mpr hg.1
    have hVal : ∫ z, g z ∂(densMeas f) = potI s f := by
      rw [← map_eval_prodLaw hf i,integral_map hm H.aestronglyMeasurable]
      exact hg.2
    rw [map_eval_prodLaw hf,← hMarg i] at H
    exact ⟨(integrable_map_measure H.aestronglyMeasurable hmP).mp H,
      (integral_map hmP H.aestronglyMeasurable).symm.trans (by rwa [hMarg i])⟩
  have hsum : Integrable (fun Z : Config d N => ∑ i, potP s f (Z i).1) P :=
    integrable_finsetSum _ fun i _ => (hp i).1
  have hP := hPot.const_mul (N:ℝ)
  refine ⟨by rw [hEq]; exact (hP.sub hsum).add (integrable_const _),?_⟩
  rw [hEq]
  beta_reduce
  have ha : Integrable (fun Z : Config d N => (N:ℝ) * particlePotential s Z - ∑ i, potP s f (Z i).1) P :=
    hP.sub hsum
  rw [integral_add ha (integrable_const _),integral_sub hP hsum,integral_const_mul,
    integral_finsetSum _ (fun i _ => (hp i).1),integral_const,probReal_univ,one_smul]
  simp only [fun i => (hp i).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- Gibbs comparison for the position projection of the actual selected
rounded laws. No new microscopic convergence premise. -/
theorem observed_roundX_gibbs {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    (hM : ∀ x, spatialDensity f x ≤ M) (hW : ModEnergyWellDefined s f)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hsym : ∀ N, IsSymmetric (Q N)) (hinit : InitCond f Q)
    (hbounded : ∀ᶠ N in atTop, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Q N ≤ c • prodLaw f N)
    (I : Finset (Fin d)) (u : ℕ → ℝ)
    (hobs : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      observedEntropy (roundX I (u N)) (Q N) f ≤ ENNReal.ofReal (ε*N))
    (hPot : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw (prodLaw f N)
        (fun Z i => roundX I (u N) (Z i)) (Q N) ≤ ENNReal.ofReal (potI s f/2+ε))
    (B : ℝ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ β ∈ Set.Icc (0:ℝ) B,
      observedGibbsEntropy s (roundX I (u N)) (Q N) f β ≤ ENNReal.ofReal (ε*N) := by
  have hD := fun N => measurable_roundX I (u N)
  have hVal : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      Integrable (modEnergy (N := N) s f) (fillLaw (prodLaw f N) (fun Z i => roundX I (u N) (Z i)) (Q N)) ∧
      (1/(N:ℝ)) * (∫ Z, modEnergy s f Z ∂fillLaw (prodLaw f N) (fun Z i => roundX I (u N) (Z i)) (Q N)) ≤ ε := by
    intro ε hε
    filter_upwards [hbounded,hPot ε hε,eventually_ge_atTop (1:ℕ)] with N hb hPotN hN
    obtain ⟨c,hc,hd⟩ := hb
    let T : Config d N → Config d N := fun Z i => roundX I (u N) (Z i)
    let P := fillLaw (prodLaw f N) T (Q N)
    have hT : Measurable T := Measurable.of_eval fun i => (hD N).comp (measurable_pi_apply i)
    have hAc : Q N ≪ prodLaw f N := Impl.LaneF.restore_ac_of_le_smul hd
    have := LaneE.prodLaw_isProbabilityMeasure hf N
    have : IsProbabilityMeasure P := isProbabilityMeasure_fillLaw hT (hAc.map hT)
    have hM1 : margLE 1 hN (Q N) = prodLaw f 1 := by
      obtain ⟨n,rfl⟩ : ∃ n, N = 1+n := ⟨N-1,by omega⟩
      rw [margLE_add_eq_marg]
      exact hinit.1 n
    have hpm : ∀ i, P.map (fun Z => Z i) = densMeas f :=
      fill_exact_one hN hf (hsym N) hAc hM1 (hD N)
    have hPotInt : Integrable (particlePotential (N := N) s) P :=
      fillLaw_integrable_of_le_smul hT hd hc (particlePotential_integrable_prodLaw hf hs hW _)
    have hv := normalized_modEnergy_of_filled_potential hN hs hf hW P hpm hPotInt
    refine ⟨hv.1,?_⟩
    change (1/(N:ℝ)) * (∫ Z, modEnergy s f Z ∂P) ≤ ε
    rw [hv.2]
    have hh := ENNReal.toReal_le_of_le_ofReal (add_nonneg (div_nonneg (potI_nonneg hs hf.1) (by norm_num)) hε.le) hPotN
    have hEq : (∫ Z, particlePotential s Z ∂P) =
        (∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂P).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (particlePotential_nonneg hs))
        (measurable_particlePotential s).aestronglyMeasurable
    rw [hEq]
    linarith [hh]
  exact observedGibbs_eventually_upper hs hsd hf hfm hM hW (fun N => roundX I (u N)) hD Q hobs
    ((hVal 1 zero_lt_one).mono fun _ h => h.1) (fun ε hε => (hVal ε hε).mono fun _ h => h.2) B

end KineticRiesz.Impl.LaneH.GibbsUltra
