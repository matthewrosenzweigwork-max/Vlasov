module
public import KineticRiesz.Ext.KRFluct.Projection
public import KineticRiesz.Ext.KRField.Plane
public import KineticRiesz.Ext.KRField.CLT

/-! Scalar projections of the Fourier force discrepancy. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion (isProbabilityMeasure_densMeas_sol measurable_kernel)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

def kick (K : Pos d → Pos d) (ρ g : Phase d → ℝ) (Z : Config d N) :=
  (Real.sqrt N)⁻¹ * ∑ i, fderiv ℝ g (Z i) (0, discrepancy K ρ Z i)

def planeKick (K : Pos d → Pos d) (ρ : Phase d → ℝ) (ξ : PhaseE d) (Z : Config d N) :=
  (Real.sqrt N)⁻¹ • ∑ i, planeDeriv ξ (Z i) (0, discrepancy K ρ Z i)

theorem projected_plane_deriv (L : ℂ →L[ℝ] ℝ) (ξ : PhaseE d) (x : Phase d) :
    fderiv ℝ (L ∘ plane ξ) x = L.comp (planeDeriv ξ x) :=
  (L.hasFDerivAt.comp x (planeDeriv_hasFDerivAt ξ x)).fderiv

theorem contDiff_projected_plane (L : ℂ →L[ℝ] ℝ) (ξ : PhaseE d) :
    ContDiff ℝ 1 (L ∘ plane ξ) := by
  have he : plane ξ = fun y => Complex.exp (planeArg ξ y) := by
    ext y : 1
    rw [planeArg_apply,plane]
  rw [he]
  exact L.contDiff.comp ((planeArg ξ).contDiff.cexp)

theorem projected_planeKick (L : ℂ →L[ℝ] ℝ) (K : Pos d → Pos d) (ρ : Phase d → ℝ)
    (ξ : PhaseE d) (Z : Config d N) :
    L (planeKick K ρ ξ Z) = kick K ρ (L ∘ plane ξ) Z := by
  simp only [planeKick,kick,map_smul,map_sum,projected_plane_deriv,
    ContinuousLinearMap.comp_apply,smul_eq_mul]
theorem kick_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (a : Icc (0:ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C) (hN : 2 ≤ N) :
    kick (N := N) K (f a) g =
      residual (centeredForce K (f a) g) + initFluct (f a) N (linSource K (f a) g) := by
  have hprob := isProbabilityMeasure_densMeas_sol hf hsol a.2
  have hμ : IsProbDensity (f a) := KineticRiesz.Impl.LaneE.Criterion.isProbDensity_of_continuous
    (hsol.regular a a.2).1.continuous (hsol.nonneg a a.2) hprob
  funext Z
  rw [Pi.add_apply, residual_formula hd hK2 hs hKb hr hw hf hsol hZ a g hg hC hN,
    initFluct, ← integral_densMeas hμ, kick, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem eLp_complex_bound {X : Type*} [MeasurableSpace X] {ν : Measure X} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (v : X → ℂ) (hm : AEStronglyMeasurable v ν) :
    eLpNorm v p ν ≤ eLpNorm (fun x => (v x).re) p ν + eLpNorm (fun x => (v x).im) p ν := by
  let r (x : X) := ‖(v x).re‖
  let i (x : X) := ‖(v x).im‖
  have hle (x : X) : ‖v x‖ ≤ ‖(r + i) x‖ := by
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    simpa [r,i,Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (v x)
  refine (eLpNorm_mono hm hle).trans ((eLpNorm_add_le hp).trans_eq ?_)
  rw [show r = fun x => ‖(v x).re‖ from rfl, show i = fun x => ‖(v x).im‖ from rfl,
    eLpNorm_norm (fun x => (v x).re) hm.re, eLpNorm_norm (fun x => (v x).im) hm.im]

theorem split_coefDeriv (K : Pos d → Pos d) (ρ : Phase d → ℝ) (ξ : PhaseE d) (Z : Config d N) :
    coefDeriv K ρ ξ Z = planeKick K ρ ξ Z + ((Real.sqrt N)⁻¹ : ℂ) *
      ∑ i, (planeDeriv ξ (Z i) ((Z i).2,vlasovForce K ρ (Z i).1) -
        ∫ y, planeDeriv ξ y (y.2,vlasovForce K ρ y.1) ∂densMeas ρ) := by
  rw [coefDeriv, planeKick, Complex.real_smul, Complex.ofReal_inv,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_sub_assoc, ← map_add]
  have he : ((0,discrepancy K ρ Z i) : Phase d) + ((Z i).2,vlasovForce K ρ (Z i).1) =
      newtonField K Z i := by
    apply Prod.ext
    · simp [newtonField,pairField]
    · simp [discrepancy]
  rw [he]

#print axioms kick_eq
#print axioms split_coefDeriv
end KineticRiesz.Pro.Fluct
