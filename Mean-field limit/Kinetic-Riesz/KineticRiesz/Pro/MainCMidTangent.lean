module
public import KineticRiesz.Pro.MainCMidR
public import KineticRiesz.Pro.MainPSplit
public import KineticRiesz.Pro.MainPVariable

/-! At a displaced terminal phase, compare to the Vlasov characteristic
through that phase. This uses only the continuous spatial Jacobian of the
backward flow, without assuming time differentiability of the Jacobian. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

theorem curve_diff_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ}
    {g : ℝ → E → F} {J : ℝ → E → E →L[ℝ] F}
    (hg : ∀ v y, HasFDerivAt (g v) (J v y) y)
    (hJ : Continuous (Function.uncurry J))
    {p q : ℝ → E} {a b : E} (hp : HasDerivAt p a t) (hq : HasDerivAt q b t)
    (he : p t = q t) :
    HasDerivAt (fun v => g v (p v) - g v (q v)) (J t (p t) (a-b)) t := by
  let A := J t (p t)
  let R := fun v y => g v y - A y
  have hD : HasDerivAt (fun v => R v (p v) - R v (q v)) 0 t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let C := 1 + ‖a-b‖
    have hC : 0 < C := by unfold C; positivity
    have ho := (Asymptotics.isLittleO_iff.mp
      (hasDerivAt_iff_isLittleO.mp (hp.sub hq))) (show (0:ℝ) < 1 by norm_num)
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.1
      (hJ.continuousAt (x := (t,p t))) (ε/C) (div_pos hε hC)
    have hq' : Tendsto q (𝓝 t) (𝓝 (p t)) := by rw [he]; exact hq.continuousAt
    filter_upwards [ho,ball_mem_nhds t hδ,
      hp.continuousAt.eventually (ball_mem_nhds (p t) hδ),
      hq'.eventually (ball_mem_nhds (p t) hδ)] with v hv hvt hvp hvq
    change ‖p v - q v - (p t - q t) - (v-t) • (a-b)‖ ≤ 1 * ‖v-t‖ at hv
    rw [he,sub_self,sub_zero,one_mul] at hv
    have hvel : ‖p v - q v‖ ≤ C * ‖v-t‖ := by
      calc
        _ ≤ ‖p v - q v - (v-t) • (a-b)‖ + ‖(v-t) • (a-b)‖ :=
          norm_le_norm_sub_add _ _
        _ ≤ ‖v-t‖ + ‖(v-t) • (a-b)‖ := by gcongr
        _ = _ := by rw [norm_smul]; unfold C; ring
    have hr (y) : HasFDerivAt (R v) (J v y - A) y := (hg v y).sub A.hasFDerivAt
    have hbd (y) (hy : y ∈ ball (p t) δ) : ‖J v y - A‖ ≤ ε / C := by
      have hh := hδ' (x := (v,y)) (by rw [Prod.dist_eq]; exact max_lt hvt hy)
      rw [dist_eq_norm] at hh
      exact hh.le
    rw [he,sub_self,sub_zero,smul_zero,sub_zero]
    refine (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (hr y).hasFDerivWithinAt) hbd (convex_ball _ _) hvq hvp).trans ?_
    exact (mul_le_mul_of_nonneg_left hvel (div_pos hε hC).le).trans_eq
      (by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne'])
  have hA := A.hasFDerivAt.comp_hasDerivAt t (hp.sub hq)
  have hsum := hD.add hA
  rw [zero_add] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  change _ = R v (p v) - R v (q v) + A (p v - q v)
  rw [map_sub]; unfold R; abel

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem backward_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (ht : t ∈ Ioo (0:ℝ) T)
    (hu : u ∈ Icc (0:ℝ) T) {p : ℝ → Phase d} {a : Phase d} (hp : HasDerivAt p a t) :
    HasDerivAt (fun v => flowAt Zf u v (p v))
      (fderiv ℝ (flowAt Zf u t) (p t) (a - ((p t).2, vlasovForce K (f t) (p t).1))) t := by
  let q := fun v => flowAt Zf v t (p t)
  have htm := Ioo_subset_Icc_self ht
  have hq : HasDerivAt q ((p t).2, vlasovForce K (f t) (p t).1) t := by
    simpa only [flowAt_self hZ] using
      (flowAt_hasDerivWithinAt hZ htm (p t) htm).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨hD,_,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have h := curve_diff_deriv (g := flowAt Zf u)
    (J := fun v => fderiv ℝ (flowAt Zf u v)) (hD u)
    (hJ.comp (continuous_const.prodMk continuous_id)) hp hq
    (by simp only [q,flowAt_self hZ])
  refine (h.add_const (flowAt Zf u t (p t))).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
  simp only [q,Fine.cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ htm hv hu,sub_add_cancel]

#print axioms backward_deriv
end KineticRiesz.Pro.MainC
