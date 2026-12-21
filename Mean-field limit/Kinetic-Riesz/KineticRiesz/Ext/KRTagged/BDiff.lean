module
public import KineticRiesz.Ext.KRTagged.Regular
public import KineticRiesz.Ext.SF14.Variation

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.SF KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {L : ℝ≥0} {χ : Pos d → ℝ} {r h : ℝ}


private def rawB (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (r u t : ℝ) (p : Phase d × Phase d) :=
  dyadicPiece K χ r ((flow Zf u t p.1).1 - (flow Zf u t p.2).1)

variable {M : ℝ} {D P : ℝ≥0}
    (H : Regular K χ f₀ f Zf r M D P)
include H

private theorem Regular.rawB_cont (t : ℝ) : Continuous (fun p : ℝ × Phase d × Phase d =>
    rawB K χ Zf r p.1 t p.2) := by
  exact H.kdiff.continuous.comp
    ((H.zcont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.fst))).fst.sub
     (H.zcont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd))).fst)



theorem Regular.center_diff {t : ℝ} {c : Phase d → Phase d → Pos d}
    {B A : ℝ} (ha : 0 ≤ A) (hb : ∀ z z', ‖c z z'‖ ≤ B)
    (hd : Differentiable ℝ (Function.uncurry c))
    (hD : ∀ p, ‖fderiv ℝ (Function.uncurry c) p‖ ≤ A) :
    Differentiable ℝ (Function.uncurry (centerSecond (f (clampT T t)) c)) ∧
    ∀ p, ‖fderiv ℝ (Function.uncurry (centerSecond (f (clampT T t)) c)) p‖ ≤ A + A := by
  have hp := H.prob
  have hl : LipschitzWith A.toNNReal (Function.uncurry c) :=
    lipschitzWith_of_nnnorm_fderiv_le hd fun y => by
      rw [← NNReal.coe_le_coe,coe_nnnorm,Real.coe_toNNReal _ ha]; exact hD y
  let G := fun y (p : Phase d × Phase d) => c p.1 (flow Zf t 0 y)
  have hg : Continuous (Function.uncurry G) :=
    hl.continuous.comp (continuous_snd.fst.prodMk (H.zcont.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_fst))))
  have hgl (y) : LipschitzWith A.toNNReal (G y) := by
    refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
    refine (hl.dist_le_mul (p.1,flow Zf t 0 y) (q.1,flow Zf t 0 y)).trans ?_
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Prod.dist_eq]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) A.toNNReal.2
  let F := fun p => ∫ y, G y p ∂densMeas f₀
  obtain ⟨hdF,hF⟩ := diff_integral (μ := densMeas f₀) (g := G) hg
    (Eventually.of_forall fun _ _ => hb _ _) (Eventually.of_forall hgl)
    (fun _ => hd.comp (differentiable_fst.prodMk (differentiable_const _)))
  have he : Function.uncurry (centerSecond (f (clampT T t)) c) =
      (Function.uncurry c - F) := by
    funext p
    exact H.center t (c := c) p.1 p.2 (hl.continuous.comp (continuous_const.prodMk continuous_id))
  rw [he]
  refine ⟨hd.sub hdF, fun p => ?_⟩
  rw [fderiv_sub (hd p) (hdF p)]
  exact (norm_sub_le _ _).trans (add_le_add (hD p) (by simpa [Real.coe_toNNReal _ ha] using! hF p))

private theorem Regular.rawB_lip (u t : ℝ) :
    LipschitzWith (D * (P + P)) (rawB K χ Zf r u t) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  unfold rawB
  rw [NNReal.coe_mul,mul_assoc]
  refine (H.klip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ D.2)
  rw [NNReal.coe_add,add_mul]
  have hf {X Y : Type} [MetricSpace X] [MetricSpace Y] (x y : X × Y) :
      dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hs {X Y : Type} [MetricSpace X] [MetricSpace Y] (x y : X × Y) :
      dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  refine (dist_sub_sub_le _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (hf _ _).trans (((H.zlip u t).dist_le_mul p.1 q.1).trans
      (mul_le_mul_of_nonneg_left (hf p q) P.2))
  · exact (hf _ _).trans (((H.zlip u t).dist_le_mul p.2 q.2).trans
      (mul_le_mul_of_nonneg_left (hs p q) P.2))

theorem Regular.b_diff (hh : 0 < h) :
    ∃ B : ℝ, ∀ t ∈ Icc (0:ℝ) T,
      let b := centerSecond (f (clampT T t)) (scoreFreeB K χ Zf r h (clampT T t))
      Differentiable ℝ (Function.uncurry b) ∧ ∀ p, ‖fderiv ℝ (Function.uncurry b) p‖ ≤ B := by
  let A := D * (P+P)
  refine ⟨A*(T:ℝ) + A*(T:ℝ),fun t ht => ?_⟩
  let a := max (t-h) 0
  let g := fun u (p : Phase d × Phase d) => (1 - (t-u)/h) • rawB K χ Zf r u t p
  let ν := volume.restrict (Ioc a t)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Ioc]⟩
  have hat : a ≤ t := max_le (by linarith) ht.1
  have hat' : 0 ≤ a := le_max_right _ _
  have he : Function.uncurry (scoreFreeB K χ Zf r h (clampT T t)) =
      fun p => ∫ u, g u p ∂ν := by
    have ht' : (clampT T t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
    funext p
    simp only [Function.uncurry,scoreFreeB,ht']
    rw [intervalIntegral.integral_of_le (show max (t-h) 0 ≤ t from hat)]
    rfl
  have hb : ∀ᵐ u ∂ν, ‖1-(t-u)/h‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact taper_bound (⟨t,ht⟩ : Icc (0:ℝ) T) hh u (Ioc_subset_Icc_self hu)
  have hm : ∀ᵐ u ∂ν, ∀ p, ‖g u p‖ ≤ M := by
    filter_upwards [hb] with u hu p
    unfold g; rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (H.bound _)
  have hL : ∀ᵐ u ∂ν, LipschitzWith A (g u) := by
    filter_upwards [hb] with u hu
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [g,dist_eq_norm,← smul_sub,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((H.rawB_lip u t).norm_sub_le p q)
  have hd (u) : Differentiable ℝ (g u) := by
    have h₁ : Differentiable ℝ (fun q : Phase d × Phase d => (flow Zf u t q.1).1) :=
      ((H.zdiff u t).comp differentiable_fst).fst
    have h₂ : Differentiable ℝ (fun q : Phase d × Phase d => (flow Zf u t q.2).1) :=
      ((H.zdiff u t).comp differentiable_snd).fst
    exact (differentiable_const (1-(t-u)/h)).smul (H.kdiff.comp (h₁.sub h₂))
  have hg : Continuous (Function.uncurry g) :=
    (show Continuous (fun q : ℝ × Phase d × Phase d => 1-(t-q.1)/h) by fun_prop).smul (H.rawB_cont t)
  obtain ⟨hi,hD⟩ := diff_integral hg hm hL hd
  refine H.center_diff (B := M*ν.real univ) (A := A*(T:ℝ)) (by positivity) ?_ ?_ ?_
  · intro z z'
    change ‖Function.uncurry (scoreFreeB K χ Zf r h (clampT T t)) (z,z')‖ ≤ _
    rw [he]
    exact (norm_integral_le_of_norm_le_const (hm.mono fun _ hu => hu (z,z'))).trans_eq
      (by simp [mul_comm])
  · rw [he]; exact hi
  · rw [he]
    intro p
    refine (hD p).trans (mul_le_mul_of_nonneg_left ?_ A.2)
    simp [ν,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hat)]
    linarith [ht.2]

#print axioms Regular.b_diff
end KineticRiesz.Pro.Tagged.Material
