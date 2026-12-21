module
public import KineticRiesz.Pro.ClassOmitScore
public import KineticRiesz.Pro.ClassOmitBudget
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
open KineticRiesz.Impl.LaneT.LemEst

theorem far_data (hb : BumpWith q hq c₀ h f₀)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (ht : t ∈ Icc (0:ℝ) Tst)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hd : ∀ j, ContDiffOn ℝ 2 (fun z => h (Ψ j t 0 z)) {z | 0 < h (Ψ j t 0 z)})
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hH : 0 ≤ H)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hδ : ∃ δ, 0 < δ ∧ ∀ r < δ, ψ r = 0)
    [hp : ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t))]
    {V W J G : ℝ} {K : Set (Pos d)}
    (hV : ∀ i x, compDens f₀ Ψ i t x ≠ 0 → x.1 ∈ K ∧ ‖x‖ ≤ V)
    (hW : 0 ≤ W) (hJ : 0 ≤ J) (hG : 0 ≤ G)
    (hw : ∀ i, (n:ℝ) * gridWeight N side i ≤ W)
    (hj : ∀ x ∈ K, ∀ y ∈ K, ‖dyadicPiece s q hq ψ 1 x y‖ ≤ J)
    (hs : ∀ i x, 0 < compDens f₀ Ψ i t x →
      ‖scoreCLM f₀ h χ H Ψ i t x‖ ≤ G * (h (Ψ i t 0 x))⁻¹ ^ 2 ∧
      ‖scoreCLM f₀ h χ H Ψ i t x‖ ≤ G * (2*(H*Real.log n))^2) :
    let M := c₀ * (Nat.factorial 4 : ℝ) * volume.real (Metric.closedBall (0 : Phase d) V)
    let C := G * (W * (J+J))
    let B := 2*C*(2*H)^2 * (Real.log n)^2
    PairData (fun i => densMeas (compDens f₀ Ψ i t))
      (fun i j => pairKernel s hq f₀ h χ H ψ N side Ψ 1 i j t)
      (Real.sqrt (2*C^2*(M+M))) B B := by
  intro M C B
  let f := fun i => compDens f₀ Ψ i t
  let μ := fun i => densMeas (f i)
  let A := fun i => scoreCLM f₀ h χ H Ψ i t
  let Y := fun i => centeredKernel f₀ N side Ψ (dyadicPiece s q hq ψ 1) i t
  let P := fun i j => pairKernel s hq f₀ h χ H ψ N side Ψ 1 i j t
  have hC : 0 ≤ C := by unfold C; positivity
  have hM : 0 ≤ M := by have := bump_c_pos hb; unfold M; positivity
  have hv (i) : ∀ᵐ x ∂μ i, 0 < f i x := Est.ae_compDens_pos hΨ ht i
  have hY (i j) (x y) (hx : 0 < f i x) (hy : 0 < f j y) :
      ‖Y j x y‖ ≤ W * (J+J) := by
    have hx' := (hV i _ hx.ne').1
    have hm : ‖∫ z, dyadicPiece s q hq ψ 1 x.1 z.1 ∂μ j‖ ≤ J := by
      refine (norm_integral_le_of_norm_le (integrable_const (μ := μ j) J)
        ((hv j).mono (fun z hz => hj _ hx' _ (hV j _ hz.ne').1))).trans ?_
      rw [integral_const,probReal_univ,one_smul]
    unfold Y centeredKernel
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (ThClassFb.gridWeight_nonneg _ _ _))]
    exact mul_le_mul (hw j) ((norm_sub_le _ _).trans
      (add_le_add (hj _ hx' _ (hV j _ hy.ne').1) hm)) (norm_nonneg _) hW
  have hP (i j) (x y) (hx : 0 < f i x) (hy : 0 < f j y) :
      |P i j x y| ≤ (‖A i x‖ + ‖A j y‖) * (W * (J+J)) := by
    unfold P pairKernel
    rw [cutScore_apply,cutScore_apply,← Real.norm_eq_abs,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((A i x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hY i j x y hx hy) (norm_nonneg _))
    · exact ((A j y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hY j i y x hy hx) (norm_nonneg _))
  have hB (i j x y) (hx : 0 < f i x) (hy : 0 < f j y) : |P i j x y| ≤ B := by
    refine (hP i j x y hx hy).trans ((mul_le_mul_of_nonneg_right
      (add_le_add (hs i x hx).2 (hs j y hy).2) (by positivity)).trans ?_)
    unfold B C
    exact le_of_eq (by ring)
  have hPm (i j) : Measurable (Function.uncurry (P i j)) := by
    have hpc := far_pair_continuous hΨ hb (ht.1.trans ht.2) i j hg hχ hχ0 hH one_pos hψ hδ
    have hpc' := hpc.comp (by fun_prop : Continuous (fun p : Phase d × Phase d => (t,p)))
    simp only [Function.comp_def,clampT_of_mem ht] at hpc'
    exact hpc'.measurable
  have hzero (i j x) : ∫ y, P i j x y ∂μ j = 0 :=
    (far_pair_zero hΨ hb i j hg hχ hχ0 hH one_pos hψ hδ ht (hd j) x).2
  have he (i j) : ∀ᵐ z ∂(μ i).prod (μ j), 0 < f i z.1 ∧ 0 < f j z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (hv i)).and
      (Measure.quasiMeasurePreserving_snd.ae (hv j))
  have hrow (i j) (x) (hx : 0 < f i x) :
      eLpNorm (P i j x) 2 (μ j) ≤ ENNReal.ofReal B := by
    have hpm : Measurable (P i j x) := (hPm i j).comp (measurable_const.prodMk measurable_id)
    simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := μ j) (f := P i j x) (C := B)
      hpm.aestronglyMeasurable ((hv j).mono fun y hy => Real.norm_eq_abs _ |>.trans_le (hB i j x y hx hy))
  have hsym (i j y) : (fun x => P i j x y) = P j i y :=
    funext fun x => pair_symm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply PairData.of_pointwise
  intro i j _
  have hb' := (he i j).mono fun z hz => hB i j z.1 z.2 hz.1 hz.2
  refine ⟨⟨Integrable.of_bound (hPm i j).aestronglyMeasurable B
      (hb'.mono fun z hz => Real.norm_eq_abs _ |>.trans_le hz),
    ae_of_all _ (hzero i j),ae_of_all _ (fun y => by rw [hsym]; exact hzero j i y)⟩,
    hPm i j,?_, (hv i).mono fun x hx => hrow i j x hx, (hv j).mono fun y hy => ?_,hb'⟩
  · have hmeas (l) : Measurable (fun x => (h (Ψ l t 0 x))⁻¹) :=
      (hb.1.continuous.comp (hΨ.flow_continuous l t ht 0 ⟨le_rfl,ht.1.trans ht.2⟩)).measurable.inv
    refine far_joint (μ i) (μ j) _ _ _ (hPm i j) (hmeas i) (hmeas j) hC hM ?_
      (far_mass hb hΨ i ht (fun x hx => (hV i x hx).2))
      (far_mass hb hΨ j ht (fun x hx => (hV j x hx).2))
    filter_upwards [he i j] with z hz
    refine (hP i j z.1 z.2 hz.1 hz.2).trans ((mul_le_mul_of_nonneg_right
      (add_le_add (hs i _ hz.1).1 (hs j _ hz.2).1) (by positivity)).trans ?_)
    unfold C
    exact le_of_eq (by ring)
  · change eLpNorm (fun x => P i j x y) 2 (μ i) ≤ ENNReal.ofReal B
    rw [hsym]
    exact hrow j i y hy

#print axioms far_data
end KineticRiesz.Pro.Class
