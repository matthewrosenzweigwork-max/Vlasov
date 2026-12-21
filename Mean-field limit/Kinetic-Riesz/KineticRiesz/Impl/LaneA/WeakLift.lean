module
public import KineticRiesz.Impl.LaneA.WeakShear
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

def obs (t : ℝ) (z : Z d) := z.1+t • z.2

theorem obs_cont (t : ℝ) : Continuous (obs t : Z d → E d) := by unfold obs; fun_prop

theorem map_obs (μ : ℝ → ProbabilityMeasure (Z d)) (t : ℝ) :
    (ms (relativeLaw μ) t).map (obs t) = rho μ t := by
  unfold ms relativeLaw rho
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (obs_cont _).measurable
    (shear _).continuous.measurable]
  have he : obs t ∘ (shear t : Z d ≃ₜ Z d) = Prod.fst := by
    funext z; simp [Function.comp,obs,shear]
  rw [he]

theorem obs_dist (ht : t ∈ Icc 0 T) (x y : Z d) :
    dist (obs t x) (obs t y) ≤ (1+T) * dist x y := by
  have h1 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have h2 : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  apply (dist_add_add_le x.1 (t • x.2) y.1 (t • y.2)).trans
  rw [dist_eq_norm_sub (t • x.2),← smul_sub,norm_smul,Real.norm_of_nonneg ht.1,
    ← dist_eq_norm_sub,add_mul,one_mul]
  exact add_le_add h1 (mul_le_mul ht.2 h2 dist_nonneg (ht.1.trans ht.2))

theorem relvel_size (ht : t ∈ Icc 0 T) (x : Z d) :
    ‖relvel G t x‖ ≤ (1+T)^2 * ‖G t (obs t x)‖ := by
  change ‖(-(t • G t (obs t x)),G t (obs t x))‖ ≤ _
  rw [Prod.norm_def,norm_neg,norm_smul,Real.norm_of_nonneg ht.1]
  have hT := ht.1.trans ht.2
  exact max_le (mul_le_mul_of_nonneg_right (by nlinarith [ht.2]) (norm_nonneg _))
    (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith))

theorem relvel_dist (ht : t ∈ Icc 0 T) (x y : Z d) :
    dist (relvel G t x) (relvel G t y) ≤ (1+T) * dist (G t (obs t x)) (G t (obs t y)) := by
  change max (dist (-(t • G t (obs t x))) (-(t • G t (obs t y))))
    (dist (G t (obs t x)) (G t (obs t y))) ≤ _
  rw [dist_neg_neg,dist_eq_norm_sub (t • _),← smul_sub,norm_smul,Real.norm_of_nonneg ht.1,
      ← dist_eq_norm_sub]
  have hT := ht.1.trans ht.2
  exact max_le (mul_le_mul_of_nonneg_right (by linarith [ht.2]) dist_nonneg)
    (le_mul_of_one_le_left dist_nonneg (by linarith))

def liftB (T t : ℝ) (B : E d → ℝ) (x : Z d) := (1+T)^2 * B (obs t x)

theorem liftB_data {B : E d → ℝ} (T : ℝ) (hB : Integrable B (rho μ t)) :
    Integrable (liftB T t B) (ms (relativeLaw μ) t) ∧
    (∫ x, liftB T t B x ∂ms (relativeLaw μ) t) = (1+T)^2 * ∫ x, B x ∂rho μ t := by
  rw [← map_obs] at hB ⊢
  refine ⟨(hB.comp_measurable (obs_cont t).measurable).const_mul _,?_⟩
  unfold liftB
  rw [integral_const_mul,integral_map (obs_cont t).measurable.aemeasurable hB.aestronglyMeasurable]

theorem lift_ae {P : E d → Prop} (h : ∀ᵐ x ∂rho μ t,P x) :
    ∀ᵐ z ∂ms (relativeLaw μ) t,P (obs t z) := by
  rw [← map_obs] at h
  exact ae_of_ae_map (obs_cont _).measurable.aemeasurable h

theorem relvel_reg (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (relvel F)) := by
  have h : Measurable (fun z : ℝ × Z d => F z.1 (obs z.1 z.2)) :=
    hm.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).add
      (measurable_fst.smul (measurable_snd.comp measurable_snd))))
  exact ((measurable_fst.smul h).neg.prodMk h)

theorem relvel_eq (he : F t =ᵐ[rho μ t] G t) :
    relvel F t =ᵐ[ms (relativeLaw μ) t] relvel G t := by
  filter_upwards [lift_ae he] with z hz
  simp only [relvel,← show obs t z = z.1 + t • z.2 from rfl,hz]

theorem ForceBudget.lifted (h : ForceBudget (rho μ t) (rho ν t) (G t) L)
    (ht : t ∈ Icc 0 T) (hm : Measurable (Function.uncurry F))
    (hu : F t =ᵐ[rho μ t] G t) (hv : F t =ᵐ[rho ν t] G t) :
    PairBound (relativeLaw μ) (relativeLaw ν) (relvel G) t ((1+T)^2 * L) ∧
    Integrable (relvel G t) (ms (relativeLaw μ) t) ∧
    Integrable (relvel G t) (ms (relativeLaw ν) t) ∧
    speed (relativeLaw μ) (relativeLaw ν) (relvel G) t ≤ (1+T)^2 * L := by
  obtain ⟨B,h1,h2,A,h3,h4,h5,h6,h7⟩ := h
  obtain ⟨hi,he⟩ := liftB_data T h1
  obtain ⟨hj,hf⟩ := liftB_data T h2
  have hreg : Measurable (relvel F t) :=
    (relvel_reg hm).comp (measurable_const.prodMk measurable_id)
  have h8 (z : Z d) (hz : obs t z ∈ A) : ‖relvel G t z‖ ≤ liftB T t B z :=
    (relvel_size ht z).trans (mul_le_mul_of_nonneg_left (h5 _ hz) (sq_nonneg _))
  have h9 := (lift_ae h3).mono h8
  have h10 := (lift_ae h4).mono h8
  have hi' := hi.mono' (hreg.aestronglyMeasurable.congr (relvel_eq hu)) h9
  have hj' := hj.mono' (hreg.aestronglyMeasurable.congr (relvel_eq hv)) h10
  have hsum : sumInt (ms (relativeLaw μ) t) (ms (relativeLaw ν) t) (liftB T t B) ≤ (1+T)^2 * L := by
    unfold sumInt
    rw [he,hf,← mul_add]
    exact mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
  refine ⟨⟨liftB T t B,hi,hj,obs t ⁻¹' A,lift_ae h3,lift_ae h4,fun z hz =>
    (norm_nonneg _).trans (h8 z hz),?_,hsum⟩,hi',hj',?_⟩
  · intro x hx y hy
    have ha := ht.1.trans ht.2
    have hb := add_nonneg ((norm_nonneg _).trans (h5 _ hx)) ((norm_nonneg _).trans (h5 _ hy))
    apply (relvel_dist ht x y).trans
    apply (mul_le_mul_of_nonneg_left ((h6 _ hx _ hy).trans
      (mul_le_mul_of_nonneg_left (obs_dist ht x y) hb)) (by linarith : 0 ≤ 1+T)).trans_eq
    unfold liftB
    ring
  · exact (add_le_add (integral_mono_ae hi'.norm hi h9) (integral_mono_ae hj'.norm hj h10)).trans hsum

end KineticRiesz.Impl.LaneA.WeakEnvelope
