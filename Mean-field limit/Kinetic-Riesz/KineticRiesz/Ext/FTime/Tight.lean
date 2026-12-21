module
public import KineticRiesz.Ext.FTime.Bound
public import KineticRiesz.Ext.FTime.Combine
public import KineticRiesz.Ext.FTime.Meas
public import KineticRiesz.Ext.KRField.Meas
public import KineticRiesz.Ext.KRField.Time
public import KineticRiesz.Ext.KRTight.Path
public import KineticRiesz.Ext.KRTight.Fourier
public import KineticRiesz.Ext.KRTight.PlaneMoment

/-! Time regularity and tightness for the actual empirical paths. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set BesselPotentialSpace FourierTransform
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d : ℕ} {q : ℝ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

local instance : MeasurableSpace (Hq d q) := borel _
local instance : BorelSpace (Hq d q) := ⟨rfl⟩

theorem plane_path_tight (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hq : (d:ℝ) < q)
    (hD : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ N, 2 ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ ξ : PhaseE d,
      ∫⁻ Z : Config d N, ENNReal.ofReal ((‖coefDeriv K (f t) ξ Z‖/(1+‖ξ‖^2)) ^ ((7:ℝ)/5))
          ∂prodLaw (f t) N ≤ M) :
    IsTightMeasureSet (range fun N => (Q N).map (zeta hq hf hsol N)) := by
  obtain ⟨k,hk,hqk⟩ := choose_mode_power hq
  have hk' : 0 < k := by omega
  let Y := fun (N : ℕ) (t : ℝ) (Z : Config d N) (ξ : PhaseE d) => coef (f (clampT T t)) ξ Z
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : (clampT T r : ℝ) = r := by
    unfold clampT
    rw [projIcc_of_mem (show (0:ℝ) ≤ T from T.2) hr]
  let D := fun (N : ℕ) (t : ℝ) (Z : Config d N) (ξ : PhaseE d) => coefDeriv K (f (clampT T t)) ξ Z
  refine zeta_path_tight hd hK2 hs hKb hr hw hf hT0 hT hQ hsol hq
    (by positivity : 0 < (2/7)/(k:ℝ)) ?_
  refine fourier_tight hd hK2 hs hKb hr hw hf hT0 hT hQ hsol hq hk hqk Y D
    (coef_measurable hd hK2 hs hKb hr hw hf hsol)
    (coefDeriv_measurable hd hK2 hs hKb hr hw hf hsol) ?_ ?_ ?_
  · obtain ⟨A,hA,hu⟩ := coef_moment hf hsol k hk
    obtain ⟨B,hB,hv⟩ := hD
    refine ⟨(1+A+B).toReal,ENNReal.toReal_nonneg,?_⟩
    intro N hN t ht ξ
    have : IsProbabilityMeasure (densMeas (f t)) :=
      KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol ht
    have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
    have hm : Measurable (fun Z : Config d N => Y N t Z ξ) :=
      (coef_measurable hd hK2 hs hKb hr hw hf hsol N).comp
        (f := fun Z : Config d N => (t,Z,ξ))
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    rw [ENNReal.ofReal_toReal (by finiteness : 1 + A + B ≠ ⊤)]
    simp only [Y,D,he _ ht] at hm ⊢
    exact scalarCost_bound (ν := 1 + ‖ξ‖ ^ 2) (D := fun Z : Config d N => coefDeriv K (f t) ξ Z) (by positivity) hm (hu N hN t ht ξ) (hv N hN t ht ξ)
  · intro N _ Z hZ ξ t
    have hder := hasDerivWithinAt_coef hd hK2 hs hKb hr hw hf hsol ξ hZ t
    simp only [D,he _ t.2]
    exact hder.congr (fun r hr => by simp only [Y,he _ hr]) (by simp only [Y,he _ t.2])
  · intro N _ Z hZ t
    simp only [Y,he _ t.2]
    exact zeta_fourier hq hf hsol hZ t

#check plane_path_tight
#print axioms plane_path_tight
end KineticRiesz.Pro.Fluct
