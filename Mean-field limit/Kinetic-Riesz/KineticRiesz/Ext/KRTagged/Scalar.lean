module
public import KineticRiesz.Ext.KRT8.Scalar

/-! A characterization of centered Gaussian laws by stability
under arbitrary scalar sums of two independent copies. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Pro.T8

theorem scalar_stable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ a b c : ℝ, a^2 + b^2 = c^2 → charFun μ a * charFun μ b = charFun μ c) :
    ∃ v : ℝ≥0, μ = gaussianReal 0 v := by
  let F := fun x : ℝ => ‖charFun μ x‖
  have hcont : Continuous F := by unfold F; fun_prop
  have h0 : F 0 = 1 := by simp [F,charFun_zero]
  have hpos (x : ℝ) : 0 ≤ F x := norm_nonneg _
  have heq (t : ℝ) : charFun μ t = (F t : ℂ) := by
    let a := Real.sqrt (t^2 / 2)
    have ha : a^2 = t^2 / 2 := Real.sq_sqrt (by positivity)
    have he := h a (-a) t (by nlinarith)
    rw [charFun_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
    dsimp only [F]
    rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hadd (a b c : ℝ) (h' : a^2+b^2=c^2) : F a * F b = F c := by
    dsimp only [F]; rw [← norm_mul,h a b c h']
  have hp (x y : ℝ) (n : ℕ) (he : y^2 = n*x^2) : F y = F x ^ n := by
    induction n generalizing y with
    | zero =>
      have : y = 0 := by simpa using he
      simp [this,h0]
    | succ n ih =>
      let z := Real.sqrt ((n:ℝ)*x^2)
      have hz : z^2 = (n:ℝ)*x^2 := Real.sq_sqrt (by positivity)
      rw [← hadd z x y (by push_cast at he; nlinarith),ih _ hz,pow_succ]
  have h1 : 0 < F 1 := by
    have ht := (hcont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    rw [h0] at ht
    obtain ⟨n,hn,hf⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (lt_mem_nhds zero_lt_one))).exists
    rw [hp (1/n) 1 (n^2) (by push_cast; field_simp)]
    exact pow_pos hf _
  let v : ℝ≥0 := ⟨-2 * Real.log (F 1),mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos h1.le (norm_charFun_le_one _))⟩
  refine ⟨v, Measure.ext_of_charFun ?_⟩
  apply Rat.denseRange_cast.equalizer (by fun_prop) (by fun_prop)
  funext q
  simp only [Function.comp_apply,heq,char_gaussian,Complex.ofReal_inj]
  have hq : ((q:ℝ)^2 * (q.den:ℝ)^2) = (q.num.natAbs : ℝ)^2 := by
    have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [Rat.cast_def,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hd)]
    have he : (q.num.natAbs : ℤ)^2 = q.num ^ 2 := by rw [Int.natCast_natAbs,sq_abs]
    rw [← Int.cast_pow, ← he, Int.cast_pow, Int.cast_natCast]
  have hd : 0 < q.den^2 := pow_pos q.den_pos _
  apply (pow_left_inj₀ (hpos _) (Real.exp_pos _).le hd.ne').mp
  rw [← hp _ (q.num.natAbs:ℝ) (q.den^2) (by push_cast; rw [← hq,mul_comm]),
    hp 1 _ (q.num.natAbs^2) (by simp),← Real.exp_log h1,← Real.exp_nat_mul,
    ← Real.exp_nat_mul]
  congr 1
  rw [show (v:ℝ) = -2 * Real.log (F 1) from rfl]
  push_cast
  rw [← hq]
  ring

#print axioms scalar_stable
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def Stable (μ : Measure E) : Prop :=
  ∀ a b c : ℝ, a^2 + b^2 = c^2 →
    (μ.prod μ).map (fun p => a • p.1 + b • p.2) = μ.map (fun x => c • x)

theorem stable_iff_char (μ : Measure E) [IsProbabilityMeasure μ] :
    Stable μ ↔ ∀ L : StrongDual ℝ E, ∀ a b c : ℝ, a^2+b^2=c^2 →
      charFun (μ.map L) a * charFun (μ.map L) b = charFun (μ.map L) c := by
  let A (a b : ℝ) : (E × E) →L[ℝ] E :=
    a • (ContinuousLinearMap.fst ℝ E E) + b • (ContinuousLinearMap.snd ℝ E E)
  let B (c : ℝ) : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hh (a b c : ℝ) (L : StrongDual ℝ E) :
      charFunDual ((μ.prod μ).map (A a b)) L = charFunDual (μ.map (B c)) L ↔
      charFun (μ.map L) a * charFun (μ.map L) b = charFun (μ.map L) c := by
    have h₁ : (L.comp (A a b)).comp (.inl ℝ E E) = a • L := by ext; simp [A]
    have h₂ : (L.comp (A a b)).comp (.inr ℝ E E) = b • L := by ext; simp [A]
    have h₃ : L.comp (B c) = c • L := by ext; simp [B]
    rw [charFunDual_map,charFunDual_map,charFunDual_prod,h₁,h₂,h₃]
    simp_rw [charFun_map_eq_charFunDual_smul]
  constructor
  · intro h L a b c he
    apply (hh a b c L).mp
    exact congrArg (fun ν => charFunDual ν L) (h a b c he)
  · intro h a b c he
    change (μ.prod μ).map (A a b) = μ.map (B c)
    exact Measure.ext_of_charFunDual (funext fun L => (hh a b c L).mpr (h L a b c he))

theorem stable_gaussian (μ : Measure E) [IsProbabilityMeasure μ] (h : Stable μ) :
    IsGaussian μ ∧ ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = 0 := by
  refine gaussian_of_projections fun L => ?_
  have hm : Measurable L := L.continuous.measurable
  exact scalar_stable _ ((stable_iff_char μ).mp h L)

theorem gaussian_stable (μ : Measure E) [IsGaussian μ]
    (h : ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = 0) : Stable μ := by
  refine (stable_iff_char μ).mpr fun L a b c he => ?_
  have hg := IsGaussian.map_eq_gaussianReal (μ := μ) L
  rw [h L] at hg
  rw [hg,char_gaussian,char_gaussian,char_gaussian,← Complex.ofReal_mul,← Real.exp_add,← he]
  congr 2
  ring

#print axioms stable_gaussian
#print axioms gaussian_stable
end KineticRiesz.Pro.Tagged
