module
public import KineticRiesz.Ext.KRFar.Forces
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged.FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}

theorem avg_ii (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {B : Phase d → Phase d → Pos d} (hb : Measurable (Function.uncurry B))
    (hbd : ∀ x y, ‖B x y‖ ≤ C)
    (Z : Config d N) (hZ : SurvivesUniquelyOn (newtonField K) T Z) (i : Fin N)
    (t : Icc (0:ℝ) T) :
    IntervalIntegrable (fun u => avg B (f (clampT T u)) i
      (particlePath (newtonField K) T Z (clampT T u))) volume 0 t := by
  let X (u : ℝ) := particlePath (newtonField K) T Z (clampT T u)
  have hx : Continuous X := (path_survival_cont Z hZ).comp (continuous_projIcc (h := T.2))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1]
  let S := Finset.univ.erase i
  refine Integrable.of_bound ((avg_meas hsol hb i).comp
    (measurable_id.prodMk hx.measurable)).aestronglyMeasurable
      (‖Real.sqrt N / (N-1:ℝ)‖ * ∑ _j ∈ S, (C+C)) (ae_of_all _ fun u => ?_)
  let ρ := f (clampT T u)
  have : IsProbabilityMeasure (densMeas ρ) := densMeas_isProbabilityMeasure' (prob hf hsol _)
  have hI : ‖∫ y, B (X u i) y ∂densMeas ρ‖ ≤ C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (B (X u i)) (densMeas ρ) := Integrable.of_bound
      (hb.comp measurable_prodMk_left).aestronglyMeasurable C (ae_of_all _ (hbd _))
    simpa using integral_mono hi.norm (integrable_const (μ := densMeas ρ) C) (hbd (X u i))
  change ‖(Real.sqrt N / (N-1:ℝ)) • ∑ j ∈ S, row B ρ (X u i) (X u j)‖ ≤ _
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  exact Finset.sum_le_sum fun j _ => (norm_sub_le _ _).trans (add_le_add (hbd _ _) hI)

theorem cut_as_avg (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hN : 2 ≤ N) (Z : Config d N) (i : Fin N) (u : ℝ) :
    cutForce K A ψ R f T Z i u =
      avg (cut A ψ R) (f (clampT T u)) i (particlePath (newtonField K) T Z (clampT T u)) :=
  (avg_eq (cut A ψ R) (prob hf hsol (clampT T u)) hN i (particlePath (newtonField K) T Z (clampT T u))).symm

theorem full_as_avg (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hN : 2 ≤ N) (Z : Config d N) (i : Fin N) (u : ℝ) :
    centeredForce K A f T Z i u =
      avg (full A) (f (clampT T u)) i (particlePath (newtonField K) T Z (clampT T u)) :=
  (avg_eq (full A) (prob hf hsol (clampT T u)) hN i (particlePath (newtonField K) T Z (clampT T u))).symm

theorem pick_time (tν : Fin m → ℝ) (v w : C(Icc (0:ℝ) T,Pos d))
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ dist (velRecord tν v) (velRecord tν w)) :
    ∃ t, ε / 2 / max 1 (T:ℝ) ≤ ‖v t - w t‖ := by
  have hm : 0 < max 1 (T:ℝ) := by positivity
  by_contra! h
  have hv : ‖v-w‖ ≤ ε / 2 / max 1 (T:ℝ) :=
    ((v-w).norm_le (by positivity)).mpr fun t => (h t).le
  have hs : velRecord tν (v-w) = velRecord tν v - velRecord tν w :=
    eq_sub_iff_add_eq.mpr (by rw [← velRecord_add, sub_add_cancel])
  rw [dist_eq_norm, ← hs] at he
  have hh := he.trans ((velRecord_bound _ _).trans ((le_div_iff₀' hm).mp hv))
  linarith

#print axioms avg_ii
#print axioms full_as_avg
#print axioms cut_as_avg
#print axioms pick_time
end KineticRiesz.Pro.Tagged.FarField

