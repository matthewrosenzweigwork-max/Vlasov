module
public import KineticRiesz.Pro.MainCMidR
public import KineticRiesz.Pro.MainPSplit

/-! Material derivatives of the velocity shift in the actual product flow. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.PropGradientAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem vector_moving {g : ℝ → E} {v : ℝ → ℝ} (hg : Continuous g) {v' t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => ∫ u in v r..r, g u) (g t - v' • g (v t)) t := by
  have hd (x : ℝ) : HasDerivAt (fun r => ∫ u in (0 : ℝ)..r, g u) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ((hd t).sub ((hd (v t)).scomp t hv)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => ?_)
  change (∫ u in v r..r, g u) = (∫ u in (0 : ℝ)..r, g u) - ∫ u in (0 : ℝ)..v r, g u
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
    (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)))

theorem vector_weighted {g : ℝ → E} {v : ℝ → ℝ} (hg : Continuous g) {v' t h : ℝ}
    (hv : HasDerivAt v v' t) (hh : 0 < h) (hz : v' = 0 ∨ v t = t - h) :
    HasDerivAt (fun r => ∫ u in v r..r, (1 - (r-u)/h) • g u)
      (g t - h⁻¹ • ∫ u in v t..t, g u) t := by
  have hU : Continuous fun u => u • g u := continuous_id.smul hg
  have he : (fun r => ∫ u in v r..r, (1 - (r-u)/h) • g u) =
      fun r => (1 - r/h) • (∫ u in v r..r, g u) + h⁻¹ • ∫ u in v r..r, u • g u := by
    funext r
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add ((show Continuous (fun u => (1-r/h) • g u) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun u => h⁻¹ • (u • g u)) by fun_prop).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [smul_smul,← add_smul]; congr 1; ring
  have hd := ((((hasDerivAt_id' t).div_const h).const_sub 1).smul
    (vector_moving hg hv)).add ((vector_moving hU hv).const_smul h⁻¹)
  rw [he]
  convert hd using 1
  rcases hz with hz|hz
  · rw [hz]; module
  · rw [hz]
    simp only [smul_sub,smul_smul]
    rw [show h⁻¹ * (v' * (t - h)) = h⁻¹ * v' * t - v' by field_simp]
    module

theorem vector_window {g : ℝ → E} (hg : Continuous g) {t h : ℝ}
    (hh : 0 < h) (ht : t ≠ h) :
    HasDerivAt (fun r => ∫ u in max (r-h) 0..r, (1 - (r-u)/h) • g u)
      (g t - h⁻¹ • ∫ u in max (t-h) 0..t, g u) t := by
  rcases lt_or_gt_of_ne ht with ht|ht
  · rw [max_eq_right (by linarith : t-h ≤ 0)]
    refine (vector_weighted hg (hasDerivAt_const t (0:ℝ)) hh (Or.inl rfl)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with r hr
    rw [max_eq_right (by linarith : r-h ≤ 0)]
  · rw [max_eq_left (by linarith : 0 ≤ t-h)]
    refine (vector_weighted hg ((hasDerivAt_id' t).sub_const h) hh (Or.inr rfl)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [max_eq_left (by linarith : 0 ≤ r-h)]

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


theorem Ushift_flow_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (I : Finset (Fin N)) (Z : Config d N) (i j : Fin N)
    (ht : t ∈ Ioo (0:ℝ) T) (htH : t ≠ H) :
    HasDerivAt (fun v => Ushift K χ r₀ M δ H α f Zf I (fun k => flowAt Zf v t (Z k)) i j v)
      (Bfield K χ r₀ M δ H α f Zf I Z i j t t - Vshift K χ r₀ M δ H α f Zf I Z i j t) t := by
  let g := fun w : ℝ => Bfield K χ r₀ M δ H α f Zf I Z i j t (projIcc 0 (T:ℝ) T.2 w)
  have hc : Continuous g := continuous_clamp_comp
    (Bfield_continuousOn hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α I i j t)
    continuous_const continuous_id
  have hg (w) (hw' : w ∈ Icc (0:ℝ) T) : g w = Bfield K χ r₀ M δ H α f Zf I Z i j t w := by
    exact congrArg (Bfield K χ r₀ M δ H α f Zf I Z i j t) (congrArg Subtype.val (projIcc_of_mem T.2 hw'))
  have hsub (v) (hv : v ∈ Icc (0:ℝ) T) : uIcc (max (v-H) 0) v ⊆ Icc (0:ℝ) T :=
    uIcc_subset_Icc ⟨le_max_right _ _, max_le ((sub_le_self _ hH.le).trans hv.2) T.2⟩ hv
  have ht' := Ioo_subset_Icc_self ht
  have he := vector_window hc hH htH
  rw [hg t ht', intervalIntegral.integral_congr
    (fun w hw' => hg w (hsub _ ht' hw'))] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
  refine intervalIntegral.integral_congr fun w hw' => ?_
  have hm := hsub _ hv hw'
  simp only [hg w hm,Bfield,Fine.cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ ht' hv hm]

theorem Ushift_state_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (I : Finset (Fin N)) (Z : Config d N) (i j : Fin N)
    (ht : t ∈ Icc (0:ℝ) T) (v : Fin N → Pos d) :
    let F := fun z => Ushift K χ r₀ M δ H α f Zf I z i j t
    HasDerivAt (fun x : ℝ => F (Z+(x-1) • Fine.stepV v))
      (∑ k, vDeriv F Z k (v k)) 1 := by
  intro F
  have hB := Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α I
    (fun (_ : ℝ) (z : Config d N) => z)
    (fun k => IsParamC1On.of_contDiff (by fun_prop)) i j t
  have hc : ContinuousOn (fun w : ℝ => 1 - (t - w) / H) (Icc 0 (T : ℝ)) := by fun_prop
  have hsub : uIcc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) :=
    uIcc_subset_Icc ⟨le_max_right _ _, max_le ((sub_le_self _ hH.le).trans ht.2) T.2⟩ ht
  have hf : DifferentiableAt ℝ F Z := ((hB.smul_time hc).hasFDerivAt_integral hsub Z).differentiableAt
  rw [← Fine.sum_update hf]
  have he : Z + ((1:ℝ)-1) • Fine.stepV v = Z := by simp
  have hF := hf.hasFDerivAt
  rw [← he] at hF
  simpa only [he,one_smul] using! hF.comp_hasDerivAt 1
    ((((hasDerivAt_id' (1:ℝ)).sub_const 1).smul_const (Fine.stepV v)).const_add Z)

#print axioms Ushift_flow_deriv
#print axioms Ushift_state_deriv
end KineticRiesz.Pro.MainC
