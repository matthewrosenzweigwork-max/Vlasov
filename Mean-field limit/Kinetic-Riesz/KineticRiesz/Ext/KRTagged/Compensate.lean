module
public import KineticRiesz.Ext.KRIBP.Moving

/-! Vector-valued analogues of KRIBP.Compensate and KRIBP.Integrate with a jointly continuous source. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.Fluct
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {E : Type*} [NormedAddCommGroup E]
variable {t a : ℝ}
local notation "I" => Icc (0 : ℝ) t

lemma subinterval_integrable {f : ℝ → V} (hf : IntervalIntegrable f volume 0 t)
    {b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [uIcc_of_le (ha.1.trans ha.2)]; exact uIcc_subset_Icc ha hb)

/-- The source correction is small on the short interval between the two
time arguments. The estimate needs a spatial Lipschitz bound only. -/
lemma error_derivative (ha : a ∈ I) {x : ℝ → E} {Y : ℝ → ℝ → E} {S : ℝ → E → V}
    (hy : ContinuousOn (Function.uncurry Y) (I ×ˢ I)) (hx : ContinuousOn x I)
    (hdiag : ∀ b ∈ I, Y b b = x b) (hS : Continuous (Function.uncurry S)) :
    HasDerivWithinAt (fun b => ∫ u in a..b, S u (x u) - S u (Y u b)) 0 I a := by
  have hp : ContinuousOn (fun p : ℝ × ℝ => p.1) (I ×ˢ I) := continuous_fst.continuousOn
  have hx' := hx.comp hp (fun _ h => h.1)
  let F (p : ℝ × ℝ) := ‖S p.1 (x p.1) - S p.1 (Y p.1 p.2)‖
  have hF : ContinuousOn F (I ×ˢ I) :=
    ((hS.comp_continuousOn (hp.prodMk hx')).sub (hS.comp_continuousOn (hp.prodMk hy))).norm
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [short_interval_small ha hF (by simp [F,hdiag a ha]) hε,
    self_mem_nhdsWithin] with b hb hbI
  simp only [intervalIntegral.integral_same,sub_zero,smul_zero, Real.norm_eq_abs (b-a)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
    hb u (uIoc_subset_uIcc hu)

variable [NormedSpace ℝ E]

/-- Differentiating the compensated test avoids taking time derivatives
of either the source or the original test. -/
theorem compensated_derivative (ha : a ∈ I)
    {x e : ℝ → E} {Y : ℝ → ℝ → E} {G S : ℝ → E → V}
    (hy : ContinuousOn (Function.uncurry Y) (I ×ˢ I)) (hx : ContinuousOn x I)
    (hdiag : ∀ b ∈ I, Y b b = x b)
    (hder : HasDerivWithinAt (fun b => Y a b) (e a) I a)
    (hg : Differentiable ℝ (G a))
    (hS : Continuous (Function.uncurry S))
    (hi : IntervalIntegrable (fun u => S u (x u)) volume 0 t)
    (hj : ∀ b ∈ I, IntervalIntegrable (fun u => S u (Y u b)) volume 0 t)
    (hrep : ∀ b ∈ I, G a (Y a b) = G b (x b) + ∫ u in a..b, S u (Y u b)) :
    HasDerivWithinAt (fun b => G b (x b) + ∫ u in (0:ℝ)..b, S u (x u))
      (fderiv ℝ (G a) (x a) (e a)) I a := by
  have h₁ := (hg (Y a a)).hasFDerivAt.comp_hasDerivWithinAt a hder
  have h₂ := h₁.add (error_derivative ha hy hx hdiag hS)
  have h₃ := h₂.add_const (∫ u in (0:ℝ)..a, S u (x u))
  have he (b : ℝ) (hb : b ∈ I) :
      G b (x b) + (∫ u in (0:ℝ)..b, S u (x u)) =
      G a (Y a b) + (∫ u in a..b, S u (x u) - S u (Y u b)) +
        (∫ u in (0:ℝ)..a, S u (x u)) := by
    have h₀ : (0:ℝ) ∈ I := ⟨le_rfl,ha.1.trans ha.2⟩
    rw [hrep b hb, intervalIntegral.integral_sub (subinterval_integrable hi ha hb)
      (subinterval_integrable (hj b hb) ha hb), ← intervalIntegral.integral_add_adjacent_intervals
        (subinterval_integrable hi h₀ ha) (subinterval_integrable hi ha hb)]
    abel
  simp only [Pi.add_apply, Function.comp_apply, add_zero] at h₃
  rw [← hdiag a ha] 
  exact h₃.congr he (he a ha)

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
theorem compensated_ftc {t : ℝ} (ht : 0 ≤ t) (G B S : ℝ → V)
    (hi : IntervalIntegrable S volume 0 t)
    (hd : ∀ a ∈ Icc (0:ℝ) t,
      HasDerivWithinAt (fun b => G b + ∫ u in (0:ℝ)..b, S u) (B a) (Icc 0 t) a)
    {M : ℝ} (hb : ∀ a ∈ Icc (0:ℝ) t, ‖B a‖ ≤ M) :
    IntervalIntegrable B volume 0 t ∧
      G t - G 0 = ∫ a in (0:ℝ)..t, B a - S a := by
  let H (a : ℝ) := G a + ∫ u in (0:ℝ)..a, S u
  have hc : ContinuousOn H (Icc 0 t) := fun a ha => (hd a ha).continuousWithinAt
  have hd' (a : ℝ) (ha : a ∈ Ioo 0 t) : HasDerivAt H (B a) a :=
    (hd a (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  have hint : IntervalIntegrable B volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hm : AEStronglyMeasurable B (volume.restrict (Ioc 0 t)) := by
      refine (measurable_deriv H).aestronglyMeasurable.congr ?_
      have hn : ∀ᵐ a : ℝ ∂volume, a ≠ t := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with a ha hn
      exact (hd' a ⟨ha.1,lt_of_le_of_ne ha.2 hn⟩).deriv
    refine (integrableOn_const (C := M) (measure_Ioc_lt_top.ne)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact hb a (Ioc_subset_Icc_self ha)
  refine ⟨hint, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc
    (fun a ha => (hd' a ha).hasDerivWithinAt) hint
  rw [intervalIntegral.integral_sub hint hi,h]
  simp only [H, intervalIntegral.integral_same]
  abel

#print axioms compensated_ftc
end KineticRiesz.Pro.Tagged.Material

