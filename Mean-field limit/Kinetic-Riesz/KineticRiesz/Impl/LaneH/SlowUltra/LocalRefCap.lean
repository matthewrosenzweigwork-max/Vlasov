module
public import KineticRiesz.Impl.LaneH.SlowUltra.ReferenceCap

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

/-- A reference may be changed using its density comparison only where the
tested law is concentrated. No global support inclusion is required. -/
theorem klDiv_ref_upper_of_local_domination (P Q S : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    {B : Set X} (hB : MeasurableSet B) (hPB : ∀ᵐ x ∂P, x ∈ B)
    {A : ℝ} (hA : 1 ≤ A) (hdom : Q.restrict B ≤ ENNReal.ofReal A • S) :
    klDiv P S ≤ klDiv P Q + ENNReal.ofReal (Real.log A) := by
  classical
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hAlog : 0 ≤ Real.log A := Real.log_nonneg hA
  rw [klDiv_eq_iSup_measurable]
  refine iSup_le fun ψ => ?_
  let g := fun x => ψ.1 x - Real.log A
  have hg : IsBoundedTest g := by
    obtain ⟨hm,M,hM,hB⟩ := ψ.2
    exact ⟨hm.sub measurable_const,M+Real.log A,add_nonneg hM hAlog,
      fun x => (abs_sub (ψ.1 x) (Real.log A)).trans (by rw [abs_of_nonneg hAlog]; gcongr; exact hB x)⟩
  have hip := bounded_prob_integrable ψ.2 P
  have hiS := bounded_prob_integrable (bounded_exp_test ψ.2) S
  have he : (∫ x in B, Real.exp (ψ.1 x) ∂Q) ≤ A*(∫ x, Real.exp (ψ.1 x) ∂S) := by
    have h := integral_mono_measure hdom (ae_of_all _ fun x => (Real.exp_pos (ψ.1 x)).le)
      (hiS.smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure,ENNReal.toReal_ofReal hApos.le,smul_eq_mul] at h
    exact h
  have heg : (∫ x in B, Real.exp (g x) ∂Q) = A⁻¹*(∫ x in B, Real.exp (ψ.1 x) ∂Q) := by
    have hEq (x : X) : Real.exp (g x) = A⁻¹*Real.exp (ψ.1 x) := by
      change Real.exp (ψ.1 x - Real.log A) = _
      rw [Real.exp_sub,Real.exp_log hApos,div_eq_inv_mul]
    simp_rw [hEq,integral_const_mul]
  have hiGe : (∫ x in B, Real.exp (g x) ∂Q) ≤ ∫ x, Real.exp (ψ.1 x) ∂S := by
    rw [heg]
    exact (mul_le_mul_of_nonneg_left he (inv_nonneg.2 hApos.le)).trans_eq (by rw [← mul_assoc,inv_mul_cancel₀ hApos.ne',one_mul])
  have hMean : (∫ x, g x ∂P) = (∫ x, ψ.1 x ∂P)-Real.log A := by
    unfold g
    rw [integral_sub hip (integrable_const _),integral_const,probReal_univ,one_smul]
  let G (n : ℕ) := B.piecewise g (fun _ => -(n:ℝ))
  have hG (n : ℕ) : IsBoundedTest (G n) := by
    obtain ⟨hm,M,hM,hB'⟩ := hg
    refine ⟨hm.piecewise hB measurable_const,M+n,by positivity,?_⟩
    intro x
    by_cases hx : x ∈ B
    · simp only [G,Set.piecewise_eq_of_mem _ _ _ hx]
      exact (hB' x).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · simp only [G,Set.piecewise_eq_of_notMem _ _ _ hx,abs_neg,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact le_add_of_nonneg_left hM
  have hPhase (n : ℕ) : (∫ x, G n x ∂P) = ∫ x, g x ∂P :=
    integral_congr_ae (hPB.mono (fun _ hx => Set.piecewise_eq_of_mem _ _ _ hx))
  have hExp (n : ℕ) : (∫ x, Real.exp (G n x) ∂Q) ≤
      (∫ x in B, Real.exp (g x) ∂Q) + Real.exp (-(n:ℝ)) := by
    have hEQ : (fun x => Real.exp (G n x)) = B.piecewise (fun x => Real.exp (g x))
        (fun _ => Real.exp (-(n:ℝ))) := by
      funext x
      by_cases hx : x ∈ B <;> simp [G,Set.piecewise,hx]
    rw [hEQ,integral_piecewise hB (bounded_prob_integrable (bounded_exp_test hg) Q).integrableOn
      (integrable_const _).integrableOn,integral_const,smul_eq_mul]
    have hmass : (Q.restrict Bᶜ).real univ ≤ 1 := by
      simpa only [measureReal_def,ENNReal.toReal_one,Measure.restrict_apply_univ] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Q) (s := Bᶜ))
    exact add_le_add_right (mul_le_of_le_one_left (Real.exp_pos _).le hmass) _
  have hE (n : ℕ) : entropyScore P S ψ.1 - Real.exp (-(n:ℝ)) ≤ entropyScore P Q (G n) + Real.log A := by
    unfold entropyScore
    rw [hPhase,hMean]
    linarith [hExp n]
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    exact ht
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (entropyScore P S ψ.1 - Real.exp (-(n:ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (entropyScore P S ψ.1))) := by
    simpa only [sub_zero] using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=entropyScore P S ψ.1)).sub hlim)
  apply le_of_tendsto' ht
  intro n
  exact ((ENNReal.ofReal_le_ofReal (hE n)).trans ENNReal.ofReal_add_le).trans
    (add_le_add_left (score_le_klDiv (μ:=P) (ν:=Q) (hG n)) _)

end KineticRiesz.Impl.LaneH.SlowUltra
