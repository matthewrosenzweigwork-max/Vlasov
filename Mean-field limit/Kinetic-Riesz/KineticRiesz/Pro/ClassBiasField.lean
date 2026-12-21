module
public import KineticRiesz.Pro.ClassQExpand
public import KineticRiesz.Pro.ClassBiasRow
public import KineticRiesz.Impl.LaneF.FieldUnif
/-! The missing diagonal gives a measurable field of size O(1/n). -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneT.LemEst

theorem bias_field (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {t M R W : ℝ} (ht : t ∈ Icc (0:ℝ) Tst) (hn : 0 < n)
    (hM : ∀ i x, compDens f₀ Ψ i t x ≤ M)
    (hR : ∀ i x, compDens f₀ Ψ i t x ≠ 0 → ‖x‖ ≤ R)
    (hW : ∀ i, (n:ℝ) * gridWeight N side i ≤ W)
    (hp : ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t))) (i : Fin n) :
    Measurable (bias s f₀ N side Ψ t i) ∧
    ∀ x, ‖bias s f₀ N side Ψ t i x‖ ≤ |W| * |M * fieldConst d s R| / n := by
  obtain ⟨_,_,hr⟩ := hΨ.regular
  let μ := densMeas (compDens f₀ Ψ i t)
  letI : IsProbabilityMeasure μ := hp i
  have hm : Measurable (fun x : Pos d => ∫ y, rieszForce s (x-y.1) ∂μ) := by
    have h : Measurable (Function.uncurry (fun (x : Pos d) (y : Phase d) => rieszForce s (x-y.1))) :=
      (LaneA.measurable_rieszForce s).comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨(hm.const_smul (gridWeight N side i)).neg,fun x => ?_⟩
  have hg := Impl.LaneA.LemEst.gridWeight_nonneg N side i
  have hu := (norm_densMeas_field_le hd hs hsd (f := compDens f₀ Ψ i t)
    (hr i t ht).1.continuous.measurable (fun y => by
      rw [abs_of_nonneg (show 0 ≤ compDens f₀ Ψ i t y from LaneA.bumpWith_nonneg hb _)]
      exact hM i y) (hR i) x).trans (le_abs_self _)
  rw [bias,norm_neg,norm_smul,Real.norm_of_nonneg hg,le_div_iff₀' (by positivity : (0:ℝ) < n),
    ←mul_assoc]
  exact mul_le_mul ((hW i).trans (le_abs_self _)) hu (norm_nonneg _) (abs_nonneg _)

theorem bias_score (hb : BumpWith q hq c₀ h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {t A B R : ℝ} (ht : t ∈ Icc (0:ℝ) Tst) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)))
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hd : ∀ i, ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)})
    (hR : ∀ i x, compDens f₀ Ψ i t x ≠ 0 → ‖x‖ ≤ R)
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hH : 0 ≤ H)
    (hsc : ∀ i x, 0 < compDens f₀ Ψ i t x → ‖scoreCLM f₀ h χ H Ψ i t x‖ ≤ B)
    (J : Fin n → Pos d → Pos d) (hJ : ∀ i, Measurable (J i)) (hJA : ∀ i x, ‖J i x‖ ≤ A) :
    let g := fun z : Config d n => ∑ i, scoreCLM f₀ h χ H Ψ i t (z i) (J i (z i).1)
    Measurable g ∧ ∫⁻ z, ‖g z‖ₑ ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal (2 * Real.sqrt n * (A*B)) := by
  let F := fun i (x : Phase d) => scoreCLM f₀ h χ H Ψ i t x (J i x.1)
  have hm (i) : Measurable (F i) := by
    have h := (cutScore_continuous hΨ hb (ht.1.trans ht.2) i (hg i) hχ hχ0 hH).measurable.comp
      (show Measurable (fun x : Phase d => (t,x,J i x.1)) from
        measurable_const.prodMk (measurable_id.prodMk ((hJ i).comp measurable_fst)))
    simpa only [Function.comp_def,clampT_of_mem ht, F,cutScore_apply,scoreCLM] using h
  have hc (i) : ∫ y, F i y ∂densMeas (compDens f₀ Ψ i t) = 0 := by
    have hg' : Continuous (fun z => h (Ψ i t 0 z)) := by
      simpa only [Function.comp_def,clampT_of_mem ht] using
        (hg i).comp (show Continuous (fun x : Phase d => (t,x)) by fun_prop)
    simpa only [F,cutScore_apply,scoreCLM] using
      integral_cutScore_zero hb hχ hχ0 hH i (J i) hg' (hd i) (hR i)
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (hm i).comp (measurable_pi_apply i)),
    bias_single (fun i => densMeas (compDens f₀ Ψ i t)) F (mul_nonneg hA hB) hm hc ?_⟩
  intro i
  filter_upwards [Est.ae_compDens_pos hΨ ht i] with y hy
  rw [←Real.norm_eq_abs,mul_comm]
  exact ((scoreCLM f₀ h χ H Ψ i t y).le_opNorm _).trans
    (mul_le_mul (hsc i y hy) (hJA i _) (norm_nonneg _) hB)

#print axioms bias_score
#print axioms bias_field
