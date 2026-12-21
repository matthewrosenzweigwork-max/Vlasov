module
public import KineticRiesz.Pro.PrManyPlanLimits

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c s θ : ℝ}
  {nG : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem repeat_after_normalization {n N k : ℕ} {a : ℝ≥0∞} {θ C : ℝ}
    (ha : (1/2:ℝ≥0∞) ≤ a) (han : a ≠ ⊤) (hn : 1 ≤ n) (hθ : 0 < θ) (hC : 0 ≤ C)
    (hC' : ENNReal.ofReal (Real.log (noisyRatio d n N k θ).toReal) ≤
      ENNReal.ofReal (C*(n:ℝ)^θ)) :
    fixedRepeatCost a (noisyRatio d n N k θ) ≤
      ENNReal.ofReal ((C+Real.log 2)*(n:ℝ)^θ) := by
  have h0 : a ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1/2) ha).ne'
  have hai : a⁻¹ ≤ 2 := by
    calc _ ≤ ((1/2:ℝ≥0∞))⁻¹ := ENNReal.inv_le_inv.2 ha
         _ = _ := by norm_num
  have hai' := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞)≠⊤) hai
  have hpa : 0 < (a⁻¹).toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 han) (ENNReal.inv_ne_top.2 h0)
  have hpow : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow (by exact_mod_cast hn) hθ.le
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold fixedRepeatCost
  rw [ENNReal.toReal_mul]
  by_cases h : (noisyRatio d n N k θ).toReal = 0
  · rw [h,mul_zero,Real.log_zero,ENNReal.ofReal_zero]; exact zero_le
  have hB : 0 < (noisyRatio d n N k θ).toReal := ENNReal.toReal_nonneg.lt_of_ne (Ne.symm h)
  have hm := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*(n:ℝ)^θ)).1 hC'
  rw [Real.log_mul hpa.ne' h]
  apply ENNReal.ofReal_le_ofReal
  exact (add_le_add (Real.log_le_log hpa (by simpa using hai')) hm).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hpow hlog₂])

theorem actual_fixed_limit (plan : FamilyPlan hq μ θ s nG sd)
    (hb : BumpWith q hq c h μ) (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (η b : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j) (hb0 : ∀ j, 0 ≤ b j)
    (hbl : Tendsto (fun j => b j/Real.log j) atTop (𝓝 0))
    (hA : ∀ N, AdmissibleInput μ (nG N) (η (nG N)) (b (nG N)) (R N))
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hθ : 0 < θ) (hθ1 : θ < 1) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (hN : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ (nG N:ℝ)^B₀)
    (hmass : Tendsto (fun N => (actualProc plan.row hb s η b hη N (R N)).P univ) atTop (𝓝 1))
    (hrow : ∀ᶠ N in atTop, ∃ V : ProcedureRow hq μ θ N (sd N), plan.row N = some V ∧
      (actualProc plan.row hb s η b hη N (R N)).P = V.good (R N) s (η (nG N))) :
    ∀ k, 1 ≤ k →
      Tendsto (fun n => klDiv (marg k n (configMeas (actualProc plan.row hb s η b hη (k+n) (R (k+n))).Q))
         (prodLaw μ k)) atTop (𝓝 0) := by
  intro k hk
  let O := fun N => actualProc plan.row hb s η b hη N (R N)
  let A := fun N => (O N).P univ
  let κ := fun N => ENNReal.ofReal (massKept μ (trimScale (nG N)))
  let G := fun N => fixedGoodCost (A N) (κ N) (ENNReal.ofReal (b (nG N))) (nG N) k
  have hκ := ENNReal.tendsto_ofReal (trim_limit hb hn)
  simp only [ENNReal.ofReal_one] at hκ
  have hG := fixed_good_cost_limit k hmass hκ (log_budget_block_limit nG hn hb0 hbl k hk)
  obtain ⟨C,hC,hCJ⟩ := noisy_rate hB₀ hn hN hθ d k
  let D := C+Real.log 2
  let J := fun N => repeatCost k plan.W * ENNReal.ofReal (D*(nG N:ℝ)^(θ-1))
  have hJ := overlap_limit hn hθ1 D plan.W k
  have hAreal := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hmass
  simp only [ENNReal.toReal_one] at hAreal
  have hbE := Real.binEntropy_continuous.continuousAt.tendsto.comp hAreal
  simp only [Real.binEntropy_one] at hbE
  have hE := ENNReal.tendsto_ofReal (hbE.const_mul (k:ℝ))
  simp only [mul_zero,ENNReal.ofReal_zero] at hE
  have ht : Tendsto (fun n : ℕ => k+n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
  have hg : Tendsto (fun N => G N+J N+ENNReal.ofReal ((k:ℝ)*Real.binEntropy (A N).toReal))
      atTop (𝓝 0) := by
    simpa only [add_zero,Function.comp_apply] using (hG.add hJ).add hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg.comp ht)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ht.eventually plan.grids,ht.eventually hrow,ht.eventually hCJ,ht.eventually (eventually_ge_atTop 2),
    (hn.comp ht).eventually_ge_atTop 1,
    ht.eventually ((trim_limit hb hn).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))),
    ht.eventually (hmass.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ≥0∞)<1)))]
    with n hgrid hrow' hcost hN2 hn1 hκ0 ha
  let N := k+n
  obtain ⟨V,hV,hO⟩ := hrow'
  have hN0 : 0 < N := by omega
  have hkn : k ≤ N := Nat.le_add_right k n
  have hA0 : 0 < A N := (by norm_num : (0:ℝ≥0∞)<1/2).trans ha
  have hA1 : A N < 1 := (O N).mass
  have hDsub : (O N).P ≤ rawExperiment V.e (thinReps μ (trimScale (nG N)) (R N)) V.f := by
    rw [hO]
    change (ENNReal.ofReal (1+(η (nG N)+1/((N:ℝ)+1))))⁻¹ • _ ≤ _
    have hsm : ∀ (c : ℝ≥0∞) (X : Measure (DataSp d q (nG N) (sd N))), c ≤ 1 → c • X ≤ X :=
      fun c X hc => Measure.le_iff'.2 fun Y => by
        rw [Measure.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left bot_le hc
    refine (hsm _ _ (ENNReal.inv_le_one.mpr ?_)).trans ?_
    · rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [hη (nG N),show 0 ≤ (1:ℝ)/((N:ℝ)+1) by positivity])
    · calc _ ≤ (rawExperiment V.e (thinReps μ (trimScale (nG N)) (R N)) V.f).withDensity (fun _ => 1) :=
            withDensity_mono (ae_of_all _ fun z => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (energyWeight_bounds s V.sep (vlasovEnergy s μ) V.scale _).2)
           _ = _ := withDensity_one
  have hnn : 0 < nG N := by exact_mod_cast (show 0 < (nG N:ℝ) from zero_lt_one.trans_le hn1)
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => Fintype.card (GridIdx (sd N i))) (Finset.univ_nonempty_iff.2 ⟨⟨0,hnn⟩⟩)
  let Mc := Fintype.card (GridIdx (sd N i))
  obtain ⟨ρ,hρ,hKL⟩ := kept_array_entropy V hb hκ0 (hA N).2.1 hDsub hA0 hA1 hk hkn
    (hA N).2.2.1 hN0 hgrid.2.1 (fun j => hmax j (Finset.mem_univ j))
  have hW : (nG N:ℝ) * (Mc/(N:ℝ)) ≤ plan.W := hgrid.2.2 i
  have hρ' := overlap_rate hN2 hW hρ
  have ho := (mul_le_mul' (le_refl ρ) (repeat_after_normalization ha.le (ne_top_of_lt hA1)
    (by have h1 := hn1; simp only [Function.comp_apply] at h1; exact_mod_cast h1) hθ hC.le hcost)).trans
    (overlap_apply (zero_lt_one.trans_le hn1) hρ')
  exact (output_kl_of_array V (O N) hb hA0 hA1 hkn).trans
    (add_le_add (hKL.trans (add_le_add le_rfl ho)) le_rfl)

end KineticRiesz.Pro.PrMany
