module

public import KineticRiesz.Pro.GradMeanTransport
public import KineticRiesz.Impl.LaneAG.G8KrGradFacts
public import KineticRiesz.Impl.LaneAG.G8ConvLip

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.GradMean

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneAG

/-- The second orientation uses reflection of the derivative. It needs no parity assumption. -/
def oriented (K : Pos d → Pos d) (χ : Pos d → ℝ) (r : ℝ) (orient : Bool)
    (z : Pos d) : Pos d →L[ℝ] Pos d :=
  fderiv ℝ (Kr K χ r) (if orient then z else -z)

theorem oriented_sub (χ : Pos d → ℝ) (r : ℝ) (orient : Bool) (x y : Pos d) :
    oriented K χ r orient (x - y) =
      fderiv ℝ (Kr K χ r) (if orient then x - y else y - x) := by
  cases orient <;> simp [oriented]

theorem oriented_facts (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {e : ℝ} (hαs : 1 + s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ orient : Bool,
      Continuous (oriented K χ r orient) ∧
      (∀ y : Pos d, 2 * r < ‖y‖ → oriented K χ r orient y = 0) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ y : Pos d, ‖oriented K χ r orient y‖ ≤ M) ∧
      ∫⁻ y, ‖oriented K χ r orient y‖ₑ ≤ ENNReal.ofReal (C * r ^ (rho d e - 1)) ∧
      ∫ y, oriented K χ r orient y = 0 := by
  obtain ⟨C, hC, h⟩ := g8_Kr_grad_facts hd hs hK2 hKb hχ hαs
  obtain ⟨A, hA, hK⟩ := Kr_quant hd hs hK2 hKb hχ hαs (r₀ := 1 / 2) (by norm_num)
  refine ⟨C, hC, fun r hr o => ?_⟩
  obtain ⟨-, hsup, hL, hzero⟩ := h r hr
  have hr0 : 0 < r := hr.1
  have hcont : Continuous (fderiv ℝ (Kr K χ r)) :=
    (Kr_contDiff hχ hK2 hr0).continuous_fderiv (by norm_num)
  refine ⟨?_, ?_, ⟨A * r ^ (-(alpha d e + 1)), by positivity, fun y =>
    (hK r hr.1 hr.2 _).2.1⟩, ?_, ?_⟩
  · cases o
    · exact hcont.comp continuous_neg
    · exact hcont
  · intro y hy
    exact hsup _ (by split <;> simpa using hy)
  · cases o
    · exact (lintegral_neg_eq_self (fun z => ‖fderiv ℝ (Kr K χ r) z‖ₑ)).le.trans hL
    · exact hL
  · cases o
    · exact (integral_neg_eq_self (fderiv ℝ (Kr K χ r)) volume).trans hzero
    · exact hzero

/-- Integrate the unshifted j endpoint in the u coordinates and take its velocity marginal. -/
theorem unshifted_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (B : (Pos d →L[ℝ] Pos d) →L[ℝ] E →L[ℝ] G)
    {k : Pos d → Pos d →L[ℝ] Pos d} (hk : Continuous k)
    {M : ℝ} (hM : ∀ z, ‖k z‖ ≤ M) (g : Phase d → E) (hg : Continuous g)
    (hi : Integrable (fun z => f u z • g z))
    (y : Pos d) :
    (∫ z : Phase d, B (k (y - (flowAt Zf u t z).1)) (f t z • g (flowAt Zf u t z))) =
      ∫ w, B (k w) (∫ v, f u (y - w, v) • g (y - w, v)) := by
  let J : Phase d → G := fun z => B (k (y - z.1)) (g z)
  have hc : Continuous J := ((B.continuous.comp (hk.comp
    (continuous_const.sub continuous_fst))).clm_apply hg)
  have htr := integral_densAt_flowAt hd hs hK2 hKb hr hw hsol hZ hu ht
    (G := J) hc.aestronglyMeasurable
  rw [integral_densAt_eq hsol hu, integral_densAt_eq hsol ht] at htr
  let F : Phase d → G := fun z => B (k (y - z.1)) (f u z • g z)
  have hF : Integrable F := by
    refine (hi.norm.const_mul (‖B‖ * M)).mono' ?_ ?_
    · exact ((B.continuous.comp (hk.comp (continuous_const.sub continuous_fst))).clm_apply
        ((hsol.regular u hu).1.continuous.smul hg)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul_of_nonneg_right ((B.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))) (norm_nonneg _)
  have hp : Integrable (fun z : Pos d × Pos d => f u z • g z) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hi
  calc _ = ∫ z : Phase d, F z := by
        simpa only [J, F, map_smul] using htr.symm
    _ = ∫ x : Pos d, ∫ v : Pos d, F (x,v) := by
        rw [Measure.volume_eq_prod] at hF ⊢
        exact integral_prod F hF
    _ = ∫ x : Pos d, B (k (y - x)) (∫ v, f u (x,v) • g (x,v)) := by
        refine integral_congr_ae ?_
        filter_upwards [hp.prod_right_ae] with x hx
        exact ((B (k (y - x))).integral_comp_comm hx)
    _ = _ := by
        rw [← integral_sub_left_eq_self (fun x : Pos d =>
          B (k (y - x)) (∫ v, f u (x,v) • g (x,v))) volume y]
        simp only [sub_sub_cancel]

#print axioms oriented_facts
#print axioms unshifted_eq

end KineticRiesz.Pro.GradMean
