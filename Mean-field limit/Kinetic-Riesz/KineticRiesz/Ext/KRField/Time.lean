module

public import KineticRiesz.Ext.KRField.Plane
public import KineticRiesz.Ext.KRField.CLT
public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Impl.LaneE.CriterionNormalization
public import KineticRiesz.Impl.LaneE.CriterionStop
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiating Fourier coefficients of surviving trajectories, including
the derivative of the deterministic subtraction on the closed time interval. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

private theorem integral_deriv_within {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F D : ℝ → X → ℂ} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hi : ∀ u ∈ Icc 0 T, Integrable (F u) μ)
    (hd : ∀ z, ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun a => F a z) (D u z) (Icc 0 T) u)
    {b : X → ℝ} (hb : Integrable b μ) (hB : ∀ z, ∀ u ∈ Icc 0 T, ‖D u z‖ ≤ b z) :
    HasDerivWithinAt (fun u => ∫ z, F u z ∂μ) (∫ z, D t z ∂μ) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs : Tendsto (fun u => ∫ z, slope (fun a => F a z) t u ∂μ)
      (𝓝[Icc 0 T \ {t}] t) (𝓝 (∫ z, D t z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb
      (Eventually.of_forall fun z => hasDerivWithinAt_iff_tendsto_slope.mp (hd z t ht))
    · refine eventually_nhdsWithin_of_forall fun u hu => ?_
      simp only [slope_def_module]
      exact ((hi u hu.1).aestronglyMeasurable.sub (hi t ht).aestronglyMeasurable).const_smul _
    · refine eventually_nhdsWithin_of_forall fun u hu => Eventually.of_forall fun z => ?_
      have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (hd z) (hB z) ht hu.1
      have hne : u ≠ t := hu.2
      rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr
        (sub_ne_zero.mpr hne))]
      exact h.trans_eq (mul_comm _ _)
  refine hs.congr' (eventually_nhdsWithin_of_forall fun u hu => ?_)
  simp only [slope_def_module, integral_smul, integral_sub (hi u hu.1) (hi t ht)]

variable {d N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {s CK : ℝ}
  {w f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem plane_cont_joint :
    Continuous (fun p : PhaseE d × Phase d => plane p.1 p.2) := by
  unfold plane
  fun_prop

theorem planeDeriv_cont_joint :
    Continuous (fun p : PhaseE d × Phase d × Phase d => planeDeriv p.1 p.2.1 p.2.2) := by
  simp only [planeDeriv_apply,plane]
  fun_prop

private theorem flow_bound
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (ξ : PhaseE d) :
    ∃ b : Phase d → ℝ, Integrable b (densMeas f₀) ∧ ∀ z, ∀ u ∈ Icc (0:ℝ) T,
      ‖planeDeriv ξ (Φ u z) ((Φ u z).2, vlasovForce K (f u) (Φ u z).1)‖ ≤ b z := by
  obtain ⟨B,hB⟩ := Impl.LaneE.Criterion.force_bounds hd hs hK2 hKb hr hw T.2 hsol
  obtain ⟨C,hC,hplane⟩ := planeDeriv_norm_le d
  let A := C * (1 + ‖ξ‖ ^ 2)
  let L := A * (1 + B * (T:ℝ) + B)
  have ha : 0 ≤ A := by unfold A; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨fun z => L * (1 + ‖z.2‖), ?_, fun z u hu => ?_⟩
  · refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
    change (∫⁻ z, ‖L * (1 + ‖z.2‖)‖ₑ ∂densMeas f₀) < ⊤
    have hz (z : Phase d) : 0 ≤ L * (1 + ‖z.2‖) := by positivity
    simp_rw [fun z => Real.enorm_eq_ofReal (hz z)]
    exact (Impl.LaneE.Criterion.lintegral_moment_ne_top hw hf L).lt_top
  have hv := LaneA.charFlow_vel_norm (fun t ht => (hB t ht).1) hsol.flow_zero hsol.flow_ode z hu
  have hnorm : ‖((Φ u z).2, vlasovForce K (f u) (Φ u z).1)‖ ≤
      (1 + B * (T:ℝ) + B) * (1 + ‖z.2‖) := by
    simp only [Prod.norm_def]
    have ht := T.property
    have hb := B.property
    have hnn : 0 ≤ (B:ℝ)*T*‖z.2‖ := by positivity
    have hnn' : 0 ≤ (B:ℝ)*‖z.2‖ := by positivity
    refine max_le (hv.trans ?_) (((hB u hu).1 _).trans ?_)
    · have haux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
          z + x * y ≤ (1 + x*y + x) * (1 + z) := by
        nlinarith [mul_nonneg (mul_nonneg hx hy) hz]
      exact haux _ _ _ hb ht (norm_nonneg _)
    · have hbT : 0 ≤ (B:ℝ) * T := by positivity
      linarith only [hbT,hnn,hnn',norm_nonneg z.2]
  refine ((planeDeriv ξ (Φ u z)).le_opNorm _).trans ?_
  dsimp only [L]
  rw [mul_assoc A]
  exact mul_le_mul (hplane _ _) hnorm (norm_nonneg _) ha

theorem plane_mean_deriv
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (ξ : PhaseE d) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun u => ∫ y, plane ξ y ∂densMeas (f u))
      (∫ y, planeDeriv ξ y (y.2, vlasovForce K (f t) y.1) ∂densMeas (f t))
      (Icc (0:ℝ) T) t := by
  haveI := densMeas_isProbabilityMeasure' hf.1
  let F := fun u z => plane ξ (Φ u z)
  let D := fun u z => planeDeriv ξ (Φ u z) ((Φ u z).2, vlasovForce K (f u) (Φ u z).1)
  obtain ⟨b,hb,hB⟩ := flow_bound hd hK2 hs hKb hr hw hf hsol ξ
  have hp (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) :
      (densMeas f₀).map (Φ u) = densMeas (f u) := hsol.pushforward u hu
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) :
      (∫ y, plane ξ y ∂densMeas (f u)) = ∫ z, F u z ∂densMeas f₀ := by
    rw [← hp u hu]
    exact integral_map (hsol.flow_continuous u hu).aemeasurable
      (show Continuous (plane ξ) from continuous_iff_continuousAt.mpr (fun y =>
        (planeDeriv_hasFDerivAt ξ y).continuousAt)).aestronglyMeasurable
  obtain ⟨B,hBF⟩ := Impl.LaneE.Criterion.force_bounds hd hs hK2 hKb hr hw T.2 hsol
  have hc : Continuous fun y : Phase d => planeDeriv ξ y (y.2, vlasovForce K (f t) y.1) :=
    (planeDeriv_cont_joint (d := d)).comp
      (f := fun y : Phase d => (ξ,y,y.2,vlasovForce K (f t) y.1))
      (continuous_const.prodMk (continuous_id.prodMk
        (continuous_snd.prodMk ((hBF t t.2).2.continuous.comp continuous_fst))))
  have he' : (∫ y, planeDeriv ξ y (y.2, vlasovForce K (f t) y.1) ∂densMeas (f t)) =
      ∫ z, D t z ∂densMeas f₀ := by
    rw [← hp t t.2]
    exact integral_map (hsol.flow_continuous _ t.2).aemeasurable hc.aestronglyMeasurable
  rw [he']
  refine (integral_deriv_within (F := F) (D := D) t.2 ?_ ?_ hb hB).congr he (he t t.2)
  · intro u hu
    have hcf : Continuous (F u) :=
      (plane_cont_joint (d := d)).comp (f := fun z => (ξ, Φ u z))
        (continuous_const.prodMk (hsol.flow_continuous u hu))
    refine Integrable.of_bound hcf.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    simp only [F,plane,Complex.norm_exp_ofReal_mul_I,le_refl]
  · intro z u hu
    exact (planeDeriv_hasFDerivAt ξ (Φ u z)).comp_hasDerivWithinAt u (hsol.flow_ode z u hu)

#print axioms plane_mean_deriv

theorem hasDerivWithinAt_coef
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (ξ : PhaseE d) {Z : Config d N}
    (hZ : SurvivesUniquelyOn (newtonField K) T Z) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun u : ℝ => coef (f u) ξ (particlePath (newtonField K) T Z (clampT T u)))
      (coefDeriv K (f t) ξ (particlePath (newtonField K) T Z t)) (Icc (0:ℝ) T) t := by
  classical
  have hm := plane_mean_deriv hd hK2 hs hKb hr hw hf hsol ξ t
  let z := Classical.choose hZ
  have hz : IsCFSolution (newtonField K) T Z z := (Classical.choose_spec hZ).1
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) :
      particlePath (newtonField K) T Z (clampT T u) = z u := by
    simp only [particlePath,dite_eq_left hZ,clampT,z]
    exact congrArg z (congrArg Subtype.val (projIcc_of_mem T.2 hu))
  have he' : particlePath (newtonField K) T Z t = z t := by
    simp only [particlePath,dite_eq_left hZ,z]
  rw [he']
  have hder : HasDerivWithinAt (fun u => coef (f u) ξ (z u)) (coefDeriv K (f t) ξ (z t))
      (Icc (0:ℝ) T) t := by
    unfold coef coefDeriv
    refine HasDerivWithinAt.const_mul _ (HasDerivWithinAt.fun_sum fun i _ => ?_)
    exact ((planeDeriv_hasFDerivAt ξ (z t i)).comp_hasDerivWithinAt (t:ℝ)
      (hasDerivWithinAt_pi.mp (hz.2.2 _ t.2) i)).sub hm
  exact hder.congr (fun u hu => by rw [he _ hu]) (by rw [he _ t.2])

#print axioms hasDerivWithinAt_coef
end KineticRiesz.Pro.Fluct
