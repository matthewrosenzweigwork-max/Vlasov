module
public import KineticRiesz.Ext.KRTight.Mean

/-! Fourier representations of the actual configuration and path-space variables. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open FourierTransform BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d N : ℕ} {q : ℝ} {T : ℝ≥0}

theorem eta_fourier (hq : (d:ℝ) < q) (f : ℝ → Phase d → ℝ) (t : Icc (0:ℝ) T)
    [IsProbabilityMeasure (densMeas (f t))] (Z : Config d N) :
    𝓕 (eta hq f N t Z).toLp =ᵐ[volume] fun ξ => coef (f t) ξ Z * (decay q ξ : ℂ) := by
  let L := hqFourier d q
  let U := fun i => L (atom hq (Z i) - mean hq (f t))
  have hU (i : Fin N) : U i =ᵐ[volume] fun ξ =>
      (plane ξ (Z i) - ∫ y, plane ξ y ∂densMeas (f t)) * (decay q ξ : ℂ) := by
    dsimp only [U,L]
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (hqFourier d q (atom hq (Z i))) (hqFourier d q (mean hq (f t))),
        hqFourier_atom hq (Z i), hqFourier_mean hq (f t)] with ξ hh h1 h2
    rw [hh, Pi.sub_apply, h1, h2, sub_mul]
    rfl
  rw [← hqFourier_apply,eta,map_smul,map_sum]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt N)⁻¹ : ℂ) (∑ i, U i),
      Lp.coeFn_finsetSum Finset.univ U, ae_all_iff.mpr hU] with ξ he hs hξ
  change (((Real.sqrt N)⁻¹ : ℂ) • (∑ i, U i)) ξ = _
  rw [he,Pi.smul_apply,smul_eq_mul,hs,Finset.sum_apply,coef,mul_assoc,Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => hξ i)

theorem zeta_fourier {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hq : (d:ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {Z : Config d N}
    (hS : SurvivesUniquelyOn (newtonField K) T Z) (t : Icc (0:ℝ) T) :
    𝓕 (zeta hq hf hsol N Z t).toLp =ᵐ[volume] fun ξ =>
      coef (f t) ξ (particlePath (newtonField K) T Z t) * (decay q ξ : ℂ) := by
  classical
  have : IsProbabilityMeasure (densMeas (f t)) :=
    KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol t.2
  simp only [zeta,ContinuousMap.coe_mk,ite_eq_left hS]
  exact eta_fourier hq f t _

#print axioms eta_fourier
#print axioms zeta_fourier
end KineticRiesz.Pro.Fluct
