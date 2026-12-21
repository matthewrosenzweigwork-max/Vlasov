module
public import KineticRiesz.Pro.MainCH
public import KineticRiesz.Pro.MainCMoment

/-! Fixed-scale phase Lipschitz norm and absolute integrability of
the three-label kernel. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

variable {t : ℝ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {B L : ℝ}

theorem project_lip_at {ν : ℝ → Measure (Phase d)} [IsProbabilityMeasure (ν t)]
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : ∀ p, |U (t,p)| ≤ B)
    (hl : ∀ p q, |U (t,p)-U (t,q)| ≤ L * ‖p-q‖) :
    ∀ p q, |project ν U (t,p)-project ν U (t,q)| ≤ 4*(B+L) * ‖p-q‖ := by
  let W := fun p : ℝ × Phase d × Phase d => U (t,p.2)
  have h : PairBound 0 W (B+0+L) :=
    pairBound_of_ordered hB le_rfl hL (fun _ _ => hb)
      (fun _ _ _ _ _ => by simp [W])
      (fun _ _ p q => by rw [dist_eq_norm]; exact hl p q)
  have hp := h.projection (ν t)
  intro p q
  have h' := hp.2.2 0 ⟨le_rfl,le_rfl⟩ 0 ⟨le_rfl,le_rfl⟩ p q
  rw [sub_self,abs_zero,zero_add,dist_eq_norm,add_zero] at h'
  exact h'

theorem spatial_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ × E × E → ℝ} (hL : 0 ≤ L)
    (hl : ∀ p q, |V (t,p)-V (t,q)| ≤ L * ‖p-q‖) (p w : E × E) :
    |spatial V t p w| ≤ L * ‖w‖ := by
  by_cases hd : DifferentiableAt ℝ V (t,p)
  · let J := (ContinuousLinearMap.inr ℝ ℝ (E × E))
    have hj : HasFDerivAt (fun x : E × E => (t,x)) J p := by
      have h := J.hasFDerivAt (x := p)
      simpa [J, Function.comp_def] using h.const_add (t,0)
    have hD := hd.hasFDerivAt.comp p hj
    have hbd : ‖(fderiv ℝ V (t,p)).comp J‖ ≤ L := hD.le_of_lip' hL
      (Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hl q p))
    rw [← Real.norm_eq_abs]
    exact (((fderiv ℝ V (t,p)).comp J).le_of_opNorm_le hbd w)
  · simp only [spatial, fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.zero_apply,
      abs_zero]
    exact mul_nonneg hL (norm_nonneg _)

theorem H_bound (hL : 0 ≤ L) (hl : ∀ p q, |U (t,p)-U (t,q)| ≤ L * ‖p-q‖)
    (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (x y z : Phase d) :
    |H K f U t x y z| ≤ (2*L) * ‖K (x.1-z.1) - vlasovForce K (f t) x.1‖ := by
  refine (abs_add_le _ _).trans ((add_le_add (spatial_bound hL hl _ _)
    (spatial_bound hL hl _ _)).trans ?_)
  simp [kick,Prod.norm_def,max_eq_left,max_eq_right,norm_nonneg,two_mul,add_mul]

theorem H_meas (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    (U : ℝ × Phase d × Phase d → ℝ) :
    Measurable fun p : Phase d × Phase d × Phase d => H K f U t p.1 p.2.1 p.2.2 := by
  have hD := measurable_fderiv ℝ U
  have hk : Measurable (fun p : Phase d × Phase d × Phase d => kick K (f t) p.1 p.2.2) :=
    measurable_const.prodMk ((hK.comp (measurable_fst.fst.sub measurable_snd.snd.fst)).sub
      (hf.comp measurable_fst.fst))
  refine Measurable.add ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.measurable.comp
      ((hD.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst))).prodMk
        (measurable_const.prodMk (hk.prodMk measurable_const)))
  · exact isBoundedBilinearMap_apply.continuous.measurable.comp
      ((hD.comp (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_fst))).prodMk
        (measurable_const.prodMk (measurable_const.prodMk hk)))

#print axioms H_bound
#print axioms H_meas
end KineticRiesz.Pro.MainC
