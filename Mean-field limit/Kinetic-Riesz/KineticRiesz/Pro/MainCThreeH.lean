module
public import KineticRiesz.Pro.MainCThreeProj

/-! Apply the mixed bound to the actual projected gradient, with two
measurable majorants taken before symmetrizing its phase arguments. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {p : ℝ} {G : Phase d → Phase d → Phase d → ℝ}

variable {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ} {t : ℝ}
  {U : ℝ × Phase d × Phase d → ℝ}
open KineticRiesz.Impl.LaneE.Criterion

def msym (A : Phase d × Phase d → ℝ) (q : Phase d × Phase d) : ℝ :=
  ‖A q‖ + ‖A q.swap‖

theorem sym_norm {A : Phase d × Phase d → ℝ} (hp : 1 ≤ p) (ha : Measurable A) :
    eLpNorm (msym A) (ENNReal.ofReal p) (μ.prod μ) ≤
      2 * eLpNorm A (ENNReal.ofReal p) (μ.prod μ) := by
  change eLpNorm ((fun q => ‖A q‖) + (fun q => ‖A q‖) ∘ Prod.swap) _ _ ≤ _
  refine (eLpNorm_add_le (mge hp)).trans ?_
  rw [eLpNorm_comp_measurePreserving ha.norm.aestronglyMeasurable Measure.measurePreserving_swap,
    two_mul,eLpNorm_norm A ha.aestronglyMeasurable]

theorem mixed_H (N : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    {C : ℝ} (hM : ∀ x : Pos d,
      ∫⁻ y, ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal C)
    {V : ℝ × Phase d × Phase d → ℝ}
    (hI : Integrable (fun q : Phase d × Phase d × Phase d => H K f V t q.1 q.2.1 q.2.2) (μ.prod (μ.prod μ)))
    (hc : CanonicalThree μ (remainder μ (H K f V t)))
    (hdiff : ∀ᵐ q ∂μ.prod μ, DifferentiableAt ℝ U (t,q))
    (hd : ∀ᵐ q ∂μ.prod μ, ∀ v w : Phase d,
      Integrable (fun x => spatial U t (x,q.2) (0,w)) μ ∧
      Integrable (fun y => spatial U t (q.1,y) (v,0)) μ ∧
      spatial V t q (v,w) =
        spatial U t q (v,w) -
          (∫ x, spatial U t (x,q.2) (0,w) ∂μ) -
          (∫ y, spatial U t (q.1,y) (v,0) ∂μ))
    (he : ∀ᵐ q ∂μ.prod μ, ∀ z, H K f V t q.1 q.2 z =
      H K f U t q.1 q.2 z - ∫ y, H K f U t q.1 y z ∂μ)
    {A B : Phase d × Phase d → ℝ} {X Y : ℝ≥0∞}
    (ha : Measurable A) (hb : Measurable B)
    (hcst : ∀ᵐ q ∂μ.prod μ, ‖velocity U t q‖ ≤ ‖A q‖ + ‖B q‖)
    (hA : eLpNorm A (ENNReal.ofReal 2) (μ.prod μ) ≤ X)
    (hB : eLpNorm B (ENNReal.ofReal p) (μ.prod μ) ≤ Y) :
    eLpNorm (tripleStatistic (N := N) (remainder μ (H K f V t))) (ENNReal.ofReal p)
      (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (432 * (N:ℝ) ^ (2/p-2)) *
      (2 * mcost N p (ENNReal.ofReal C ^ (1/p)) (2 * X) (2 * Y)) := by
  let W := fun (x z : Phase d) => ‖K (x.1-z.1) - vlasovForce K (f t) x.1‖
  have hw (x) : Measurable (W x) := by unfold W; fun_prop
  have hw' (x) : eLpNorm (W x) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C ^ (1/p) := by
    apply mroot hp
    rw [mpow hp (hw x),one_div,ENNReal.rpow_inv_rpow (by linarith : p ≠ 0)]
    simpa only [W,enorm_norm] using hM x.1
  have ha' : Measurable (msym A) := ha.norm.add (ha.norm.comp measurable_swap)
  have hb' : Measurable (msym B) := hb.norm.add (hb.norm.comp measurable_swap)
  refine (middle_triple N hp hp2 hI hc ha' hb' hw (fun _ _ => norm_nonneg _) hw'
    (H_meas hK hf V) ?_).trans ?_
  · have hsec := Measure.ae_ae_of_ae_prod (he.and ((hd.and (ae_swap_of_ae hd)).and
      ((hdiff.and (ae_swap_of_ae hdiff)).and (hcst.and (ae_swap_of_ae hcst)))))
    filter_upwards [hsec] with x hx
    intro z
    refine ⟨fun y => H K f U t x y z, (H_meas hK hf U).comp
      (show Measurable fun y => (x,y,z) by fun_prop), ?_,?_,hx.mono fun y hy => hy.1 z⟩
    obtain ⟨y,hy⟩ := hx.exists
    let v := kick K (f t) x z
    exact ((hy.2.1.1 v 0).2.1).add ((hy.2.1.2 0 v).1)
    filter_upwards [hx] with y hy
    rw [Real.norm_eq_abs, mul_comm]
    refine (H_velocity_bound x y z hy.2.2.1.1 hy.2.2.1.2 K f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simp only [msym,Prod.swap_prod_mk,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : ‖velocity U t (x,y)‖ ≤ ‖A (x,y)‖ + ‖B (x,y)‖ := hy.2.2.2.1
    have h2 : ‖velocity U t (y,x)‖ ≤ ‖A (y,x)‖ + ‖B (y,x)‖ := hy.2.2.2.2
    linarith
  · have hx := (sym_norm (μ := μ) (by norm_num : (1:ℝ) ≤ 2) ha).trans (mul_le_mul_right hA 2)
    have hy := (sym_norm (μ := μ) hp hb).trans (mul_le_mul_right hB 2)
    unfold mcost
    gcongr

#print axioms mixed_H
end KineticRiesz.Pro.MainC
