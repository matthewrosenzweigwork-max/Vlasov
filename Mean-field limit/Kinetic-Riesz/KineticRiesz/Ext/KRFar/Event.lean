module
public import KineticRiesz.Ext.KRFar.Records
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


theorem event (ha : Measurable A) (hb : ∀ x, ‖A x‖ ≤ C) (hψ : IsPhaseCutoff ψ)
    (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hN : 2 ≤ N) (i : Fin N) (Z : Config d N) (tν : Fin m → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (he : ε ≤ dist (JCutN K A ψ R f T tν Z i) (JN K A f T tν Z i)) :
    ENNReal.ofReal (ε / 2 / max 1 (T:ℝ)) ≤ ∫⁻ u in Icc (0:ℝ) T,
      ‖avg (loss A ψ R) (f (clampT T u)) i (particlePath (newtonField K) T Z (clampT T u))‖ₑ := by
  classical
  by_cases hZ : SurvivesUniquelyOn (newtonField K) T Z
  case neg =>
    have hz : JCut K A ψ R f T Z i = J K A f T Z i := by
      funext t
      simp [JCut,J,hZ]
    have hp : JCutPath K A ψ R f T Z i = JPath K A f T Z i := by
      unfold JCutPath JPath
      simp only [hz]
    rw [JCutN,JN,hp,dist_self] at he
    exact False.elim (hε.not_ge he)
  have hci (t : Icc (0:ℝ) T) : IntervalIntegrable (cutForce K A ψ R f T Z i) volume 0 t := by
    change IntervalIntegrable (fun u => cutForce K A ψ R f T Z i u) volume 0 t
    simp only [cut_as_avg hf hsol hN]
    exact avg_ii hf hsol (cut_meas ha hψ R) (cut_bd hb hψ R) Z hZ i t
  have hfi (t : Icc (0:ℝ) T) : IntervalIntegrable (centeredForce K A f T Z i) volume 0 t := by
    change IntervalIntegrable (fun u => centeredForce K A f T Z i u) volume 0 t
    simp only [full_as_avg hf hsol hN]
    exact avg_ii hf hsol (full_meas ha) (C := C) (fun _ _ => hb _) Z hZ i t
  have hc : ContinuousOn (JCut K A ψ R f T Z i) (Icc (0:ℝ) T) := by
    unfold JCut
    simp only [ite_eq_left hZ]
    rw [← uIcc_of_le (show (0:ℝ) ≤ T from T.2)]
    exact intervalIntegral.continuousOn_primitive_interval' (hci ⟨T,T.2,le_rfl⟩) left_mem_uIcc
  have hn : ContinuousOn (J K A f T Z i) (Icc (0:ℝ) T) := by
    unfold J
    simp only [ite_eq_left hZ]
    rw [← uIcc_of_le (show (0:ℝ) ≤ T from T.2)]
    exact intervalIntegral.continuousOn_primitive_interval' (hfi ⟨T,T.2,le_rfl⟩) left_mem_uIcc
  obtain ⟨t,ht⟩ := pick_time tν (JCutPath K A ψ R f T Z i) (JPath K A f T Z i) hε he
  simp only [JCutPath, JPath,dite_eq_left hc,dite_eq_left hn] at ht
  change ε / 2 / max 1 (T:ℝ) ≤ ‖JCut K A ψ R f T Z i t - J K A f T Z i t‖ at ht
  simp only [JCut,J,ite_eq_left hZ] at ht
  rw [← intervalIntegral.integral_sub (hci t) (hfi t), intervalIntegral.integral_of_le t.2.1] at ht
  refine (ENNReal.ofReal_le_ofReal ht).trans ?_
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono_set (show Ioc (0:ℝ) (t:ℝ) ⊆ Icc 0 (T:ℝ) from
    fun _ hu => ⟨hu.1.le,hu.2.trans t.2.2⟩)).trans ?_
  refine lintegral_mono fun u => ?_
  simp only [cut_as_avg hf hsol hN, full_as_avg hf hsol hN,
    avg_loss (prob hf hsol (clampT T u)) ha hb hψ, le_refl]

#print axioms event
end KineticRiesz.Pro.Tagged.FarField

