module

public import KineticRiesz.Ext.KRFluct.PairMoment
public import KineticRiesz.Ext.KRFluct.Transfer
public import KineticRiesz.Impl.LaneC.LemFieldderCentered
public import KineticRiesz.Impl.LaneE.CriterionPathMoment
public import KineticRiesz.Pro.MainCTailPair

/-! Centering the derivative-force kernel, manuscript lines 3278–3312. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct

section Generic
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {b : E → E → ℝ} {p : ℝ}

def removeFirst (μ : Measure E) (b : E → E → ℝ) (x y : E) := b x y - ∫ u, b u y ∂μ

theorem removeFirst_meas (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (removeFirst μ b)) :=
  hb.sub (hb.stronglyMeasurable.integral_prod_left.measurable.comp measurable_snd)

theorem removeFirst_centered (hb : Integrable (Function.uncurry b) (μ.prod μ))
    (hz : ∀ x, ∫ y, b x y ∂μ = 0) : IsCentered μ μ (removeFirst μ b) := by
  have hi : Integrable (fun y => ∫ u, b u y ∂μ) μ := hb.integral_prod_right
  refine ⟨hb.sub (hi.comp_snd _), ?_, ?_⟩
  · filter_upwards [hb.prod_right_ae] with x hx
    unfold removeFirst
    change Integrable (b x) μ at hx
    have hi0 : (∫ y, (∫ u, b u y ∂μ) ∂μ) = 0 := by
      change (∫ y, (∫ u, Function.uncurry b (u,y) ∂μ) ∂μ) = 0
      rw [← integral_prod_symm _ hb, integral_prod _ hb]
      simp only [Function.uncurry, hz, integral_zero]
    rw [integral_sub hx hi, hz, hi0, sub_zero]
  · filter_upwards [hb.prod_left_ae] with y hy
    unfold removeFirst
    change Integrable (fun x => b x y) μ at hy
    rw [integral_sub hy (integrable_const _)]
    simp

theorem removeFirst_norm (hb : Measurable (Function.uncurry b)) (hp : 1 ≤ p) :
    eLpNorm (Function.uncurry (removeFirst μ b)) (ENNReal.ofReal p) (μ.prod μ) ≤
      2 * eLpNorm (Function.uncurry b) (ENNReal.ofReal p) (μ.prod μ) := by
  have hp0 : 0 < p := by linarith
  have h0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let H (z : E × E) := ∫ x, b x z.2 ∂μ
  have hm : Measurable H := hb.stronglyMeasurable.integral_prod_left.measurable.comp measurable_snd
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [two_mul]
  refine (eLpNorm_sub_le (f := Function.uncurry b) (g := H) h1).trans (add_le_add le_rfl ?_)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hb.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le,
    lintegral_prod_symm _ (hm.enorm.pow_const p).aemeasurable,
    lintegral_prod_symm _ (hb.enorm.pow_const p).aemeasurable]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ?_) (by positivity)
  simp only [H, lintegral_const, measure_univ, mul_one]
  refine (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hp0.le).trans ?_
  exact lintegral_rpow_jensen μ _ (hb.comp measurable_prodMk_right).aestronglyMeasurable p hp
end Generic

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

theorem admissible_seven_fifths {s : ℝ} (hr : EqRange d s) : (1+s) * (7/5) < d := by
  rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hd,h⟩
  · have hl : (23:ℝ)/5 < Real.sqrt 22 := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 23/5)).mpr (by norm_num)
    push_cast
    linarith
  · push_cast; linarith
  · push_cast; linarith
  · have : (5:ℝ) ≤ d := by exact_mod_cast hd
    linarith

def rowForce (K : Pos d → Pos d) (ρ g : Phase d → ℝ) (x y : Phase d) :=
  fderiv ℝ g x (0, K (x.1-y.1) - vlasovForce K ρ x.1)

def centeredForce (K : Pos d → Pos d) (ρ g : Phase d → ℝ) :=
  removeFirst (densMeas ρ) (rowForce K ρ g)

theorem rowForce_meas {ρ g : Phase d → ℝ} (hK : Measurable K) (hρ : Measurable ρ)
    (hg : ContDiff ℝ 1 g) : Measurable (Function.uncurry (rowForce K ρ g)) := by
  have hF := KineticRiesz.Pro.MainC.measurable_force hρ hK
  have hg' := (hg.continuous_fderiv one_ne_zero).measurable
  unfold Function.uncurry rowForce
  fun_prop

theorem rowForce_enorm {g : Phase d → ℝ} {D : ℝ} (hg : ∀ x, ‖fderiv ℝ g x‖ ≤ D)
    (K : Pos d → Pos d) (ρ : Phase d → ℝ) (x y : Phase d) :
    ‖rowForce K ρ g x y‖ₑ ≤ ENNReal.ofReal D * ‖K (x.1-y.1) - vlasovForce K ρ x.1‖ₑ := by
  have hD := (norm_nonneg _).trans (hg x)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hD]
  apply ENNReal.ofReal_le_ofReal
  refine ((fderiv ℝ g x).le_opNorm _).trans ?_
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)

theorem rowForce_zero (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (g : Phase d → ℝ) (x : Phase d) :
    ∫ y, rowForce K (f t) g x y ∂densMeas (f t) = 0 := by
  have := isProbabilityMeasure_densMeas_sol hf hsol ht
  obtain ⟨hi,he⟩ := kernel_integral_densMeas hsol ht x.1
  let L := (fderiv ℝ g x).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  change ∫ y, L (K (x.1-y.1) - vlasovForce K (f t) x.1) ∂densMeas (f t) = 0
  have hi2 : Integrable (fun y : Phase d => K (x.1-y.1) - vlasovForce K (f t) x.1) (densMeas (f t)) :=
    hi.sub (integrable_const _)
  rw [L.integral_comp_comm hi2, integral_sub hi (integrable_const _),
    he, integral_const, probReal_univ, one_smul, sub_self, map_zero]

theorem centeredForce_control (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ (g : Phase d → ℝ) (D : ℝ),
      ContDiff ℝ 1 g → (∀ x, ‖fderiv ℝ g x‖ ≤ D) →
      Integrable (Function.uncurry (rowForce K (f t) g)) ((densMeas (f t)).prod (densMeas (f t))) ∧
      IsCentered (densMeas (f t)) (densMeas (f t)) (centeredForce K (f t) g) ∧
      eLpNorm (Function.uncurry (centeredForce K (f t) g)) (ENNReal.ofReal (7/5))
        ((densMeas (f t)).prod (densMeas (f t))) ≤ B * ENNReal.ofReal D := by
  let p : ℝ := 7/5
  have hp : 1 ≤ p := by norm_num [p]
  have hp0 : 0 < p := by linarith
  obtain ⟨C,hC,hB⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp
    (admissible_seven_fifths hr)
  refine ⟨2 * ENNReal.ofReal C ^ (1/p), by finiteness, fun t ht g D hg hD => ?_⟩
  have := isProbabilityMeasure_densMeas_sol hf hsol ht
  have hm := rowForce_meas (measurable_kernel hK2) (hsol.regular t ht).1.continuous.measurable hg
  let μ := densMeas (f t)
  let H := Function.uncurry (rowForce K (f t) g)
  have hL : ∫⁻ z, ‖H z‖ₑ ^ p ∂μ.prod μ ≤ (ENNReal.ofReal D)^p * ENNReal.ofReal C := by
    rw [lintegral_prod _ (hm.enorm.pow_const p).aemeasurable]
    refine le_trans (lintegral_mono (g := fun _ => (ENNReal.ofReal D)^p * ENNReal.ofReal C)
      (fun x => ?_)) (by rw [lintegral_const, measure_univ, mul_one])
    refine le_trans (lintegral_mono (fun y =>
      ENNReal.rpow_le_rpow (rowForce_enorm hD K (f t) x y) hp0.le)) ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact mul_le_mul_right (hB t ht x.1) _
  have hpn : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hM : eLpNorm H (ENNReal.ofReal p) (μ.prod μ) ≤ ENNReal.ofReal D * ENNReal.ofReal C ^ (1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    refine (ENNReal.rpow_le_rpow hL (by positivity : 0 ≤ 1/p)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hp0.ne']
  have hi : Integrable H (μ.prod μ) :=
    (show MemLp H (ENNReal.ofReal p) (μ.prod μ) from
      hM.trans_lt (by finiteness)).integrable hpn
  refine ⟨hi, removeFirst_centered hi (rowForce_zero hf hsol ht g), ?_⟩
  refine (removeFirst_norm hm hp).trans ((mul_le_mul_right hM _).trans_eq ?_)
  ring

#print axioms centeredForce_control
end KineticRiesz.Pro.Fluct
