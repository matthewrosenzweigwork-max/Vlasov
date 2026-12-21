module
public import KineticRiesz.Ext.ICLocal.Weight

/-! Integration by parts with a compact C¹ weight.
The constant vector q drops out on the derivative side. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.IC
open MeasureTheory Filter Set Metric Topology
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem integrableOn_unit_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} (hg : Continuous g) : IntegrableOn g (ball 0 1) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem weight_le_one (x : X) : traceWeight x ≤ 1 :=
  max_le (sub_le_self _ (sq_nonneg _)) zero_le_one

private theorem integral_coordinate (f : X → ℝ) (hf : ContDiff ℝ 1 f)
    (q : ℝ) (i : Fin n)
    (hder : ∀ x, 0 ≤ fderiv ℝ f x (EuclideanSpace.single i 1)) :
    (∫ x in ball (0:X) 1, 4 * traceWeight x * (f x - q) * x i) ≤
      ∫ x in ball (0:X) 1, fderiv ℝ f x (EuclideanSpace.single i 1) := by
  let e : X := EuclideanSpace.single i 1
  let w : X → ℝ := fun x => traceWeight x ^ 2
  let g : X → ℝ := fun x => f x - q
  have hwc : Continuous w := traceWeight_continuous.pow 2
  have hgd : Differentiable ℝ g := (hf.differentiable one_ne_zero).sub_const q
  have hge : ∀ x, fderiv ℝ g x = fderiv ℝ f x := by
    intro x
    exact ((hf.differentiable one_ne_zero x).hasFDerivAt.sub_const q).fderiv
  have hwe (x : X) : fderiv ℝ w x e = -(4 * traceWeight x * x i) :=
    traceWeight_square_partial x i
  have hf' : Continuous fun x => fderiv ℝ f x e :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgi : Integrable (fun x => fderiv ℝ w x e * g x) := by
    simp_rw [hwe]
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.intro (isCompact_closedBall 0 1) ?_)
    · exact (((continuous_const.mul traceWeight_continuous).mul
        (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous).neg).mul hgd.continuous
    · intro x hx
      simp [traceWeight_zero (fun h => hx (ball_subset_closedBall h))]

  have hwg : Integrable (fun x => w x * fderiv ℝ g x e) := by
    simp_rw [hge]
    refine (hwc.mul hf').integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) ?_)
    intro x hx
    simp [w, traceWeight_zero (fun h => hx (ball_subset_closedBall h))]
  have hwf : Integrable (fun x => w x * g x) := by
    refine (hwc.mul hgd.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) ?_)
    intro x hx
    simp [w, traceWeight_zero (fun h => hx (ball_subset_closedBall h))]
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := w) (g := g) (v := e) hgi hwg hwf (fun x _ => traceWeight_square_diff x)
    (fun x _ => hgd x)
  have hs (x : X) (hx : x ∉ ball (0:X) 1) :
      w x * fderiv ℝ g x e = 0 := by simp [w, traceWeight_zero hx]
  have ht (x : X) (hx : x ∉ ball (0:X) 1) :
      fderiv ℝ w x e * g x = 0 := by simp [hwe, traceWeight_zero hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero ht, ← integral_neg] at hb
  calc
    _ = ∫ x in ball (0:X) 1, -(fderiv ℝ w x e * g x) := by
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      rw [hwe]
      dsimp only [g]
      ring
    _ = _ := hb.symm
    _ ≤ _ := by
      refine integral_mono hwg.integrableOn (integrableOn_unit_ball hf') fun x => ?_
      rw [hge]
      have h0 : 0 ≤ traceWeight x := le_max_right _ _
      exact mul_le_of_le_one_left (hder x) (pow_le_one₀ h0 (weight_le_one x))

theorem weighted_trace (F : X → X) (hF : ContDiff ℝ 1 F)
    (hD : ∀ x i, 0 ≤ fderiv ℝ (fun z => F z i) x (EuclideanSpace.single i 1))
    (q : X) :
    (∫ x in ball (0:X) 1, 4 * traceWeight x * inner ℝ (F x - q) x) ≤
      ∫ x in ball (0:X) 1, ∑ i, fderiv ℝ (fun z => F z i) x (EuclideanSpace.single i 1) := by
  have hFi (i) : ContDiff ℝ 1 (fun z => F z i) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hF
  have hl (i) : IntegrableOn (fun x => 4 * traceWeight x * (F x i - q i) * x i)
      (ball (0:X) 1) :=
    integrableOn_unit_ball (((continuous_const.mul traceWeight_continuous).mul
      ((hFi i).continuous.sub continuous_const)).mul (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous)
  have hr (i) : IntegrableOn (fun x => fderiv ℝ (fun z => F z i) x (EuclideanSpace.single i 1))
      (ball (0:X) 1) :=
    integrableOn_unit_ball (((hFi i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have he (x : X) : 4 * traceWeight x * inner ℝ (F x - q) x =
      ∑ i, 4 * traceWeight x * (F x i - q i) * x i := by
    simp only [PiLp.inner_apply, Real.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    <;> ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hl i), integral_finsetSum _ (fun i _ => hr i)]
  exact Finset.sum_le_sum fun i _ => integral_coordinate _ (hFi i) (q i) i (fun x => hD x i)

#print axioms weighted_trace
end KineticRiesz.Pro.IC
