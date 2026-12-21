module
public import KineticRiesz.Pro.MainCEqualProject
public import KineticRiesz.Pro.MainCDeleteCenter
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

open KineticRiesz.Pro.Class

/- The two single-coordinate projections of the uncentered partner
force derivative, including the exact ordered-pair normalization. -/
theorem off_sum (V W : Fin N → ℝ) :
    (∑ p ∈ offPairs N, (V p.1 + W p.2)) =
      ((N:ℝ)-1) * ((∑ i, V i) + (∑ i, W i)) := by
  have he (i j : Fin N) : (if i ≠ j then V i + W j else 0) =
      (V i + W j) - (if i = j then V i + W j else 0) := by
    by_cases h : i = j <;> simp [h]
  simp only [offPairs,touchPairs,Finset.sum_filter,Finset.mem_univ,or_self,and_true,
    Fintype.sum_prod_type,he]
  simp only [Finset.mem_univ,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
    ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  ring

variable {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {V : Phase d → Phase d → ℝ}

/- This is (1−Proj)V in the notation of lines 1576–1598. -/
def projDiff (μ : Measure (Phase d)) (V : Phase d → Phase d → ℝ) :=
  fun x y => V x y - recenter μ V x y

def centeredFirst (μ : Measure (Phase d)) (V : Phase d → Phase d → ℝ) :=
  fun x => (∫ y, V x y ∂μ) - pairMean μ V

def centeredSecond (μ : Measure (Phase d)) (V : Phase d → Phase d → ℝ) :=
  fun y => (∫ x, V x y ∂μ) - pairMean μ V

theorem projDiff_mean (hi : Integrable (Function.uncurry V) (μ.prod μ)) :
    pairMean μ (projDiff μ V) = pairMean μ V ∧
      (∫ x, centeredFirst μ V x ∂μ) = 0 ∧ (∫ y, centeredSecond μ V y ∂μ) = 0 := by
  let X := fun x => ∫ y, V x y ∂μ
  let Y := fun y => ∫ x, V x y ∂μ
  have hX : Integrable X μ := hi.integral_prod_left
  have hY : Integrable Y μ := hi.integral_prod_right
  have eX : (∫ x, X x ∂μ) = pairMean μ V := (integral_prod _ hi).symm
  have eY : (∫ y, Y y ∂μ) = pairMean μ V := (integral_prod_symm _ hi).symm
  have h₁ : (∫ x, centeredFirst μ V x ∂μ) = 0 := by
    change (∫ x, X x - pairMean μ V ∂μ) = 0
    rw [integral_sub hX (integrable_const _),eX,integral_const,probReal_univ,one_smul,sub_self]
  have h₂ : (∫ y, centeredSecond μ V y ∂μ) = 0 := by
    change (∫ y, Y y - pairMean μ V ∂μ) = 0
    rw [integral_sub hY (integrable_const _),eY,integral_const,probReal_univ,one_smul,sub_self]
  refine ⟨?_,h₁,h₂⟩
  have hE : Function.uncurry (projDiff μ V) =
      fun z => X z.1 + Y z.2 - pairMean μ V := by
    funext z
    unfold Function.uncurry projDiff recenter
    rw [← eX]
    unfold X Y
    ring
  have hXY : Integrable (fun z : Phase d × Phase d => X z.1 + Y z.2 - pairMean μ V) (μ.prod μ) :=
    ((measurePreserving_fst.integrable_comp_of_integrable hX).add
      (measurePreserving_snd.integrable_comp_of_integrable hY)).sub (integrable_const _)
  change (∫ z, Function.uncurry (projDiff μ V) z ∂μ.prod μ) = _
  rw [hE,integral_prod _ hXY]
  have hx (x) : (∫ y, X x + Y y - pairMean μ V ∂μ) = X x := by
    have hi : Integrable (fun y => X x + Y y) μ := (integrable_const _).add hY
    rw [integral_sub hi (integrable_const _),
      integral_add (integrable_const _) hY,eY,integral_const,integral_const,
      probReal_univ,one_smul,one_smul,add_sub_cancel_right]
  simp only [hx,eX]

theorem projDiff_dev (hN : 2 ≤ N) (hi : Integrable (Function.uncurry V) (μ.prod μ))
    (Z : Config d N) :
    sameDev μ (projDiff μ V) Z =
      ((N:ℝ)-1)⁻¹ * ((∑ i, centeredFirst μ V (Z i)) + (∑ i, centeredSecond μ V (Z i))) := by
  have h0 : 0 < (N:ℝ)-1 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hV : (∫ x, ∫ y, V x y ∂μ ∂μ) = pairMean μ V := (integral_prod _ hi).symm
  have hp (p : Fin N × Fin N) :
      pairEval (pairAdj μ (projDiff μ V)) p Z =
        centeredFirst μ V (Z p.1) + centeredSecond μ V (Z p.2) := by
    unfold pairEval pairAdj
    rw [(projDiff_mean hi).1]
    simp only [projDiff,recenter,centeredFirst,centeredSecond,hV]
    ring
  rw [sameDev_sum μ hN, Finset.sum_congr rfl (fun p _ => hp p),
    off_sum (fun i => centeredFirst μ V (Z i)) (fun i => centeredSecond μ V (Z i))]
  field_simp

theorem projDiff_bound (hN : 2 ≤ N) (hi : Integrable (Function.uncurry V) (μ.prod μ))
    (hm : Measurable (Function.uncurry V)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : ∫⁻ x, ‖centeredFirst μ V x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (A^2))
    (hY : ∫⁻ y, ‖centeredSecond μ V y‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (B^2)) :
    (∫⁻ Z, ‖sameDev μ (projDiff μ V) Z‖ₑ ∂sameProd μ N) ≤
      ENNReal.ofReal (((N:ℝ)-1)⁻¹ * Real.sqrt N * (A+B)) := by
  have h0 : 0 < (N:ℝ)-1 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hx : Measurable (centeredFirst μ V) :=
    hm.stronglyMeasurable.integral_prod_right.measurable.sub measurable_const
  have hy : Measurable (centeredSecond μ V) :=
    hm.stronglyMeasurable.integral_prod_left.measurable.sub measurable_const
  have hu := sum_centered_L1 μ hx (projDiff_mean hi).2.1 hA hX N
  have hv := sum_centered_L1 μ hy (projDiff_mean hi).2.2 hB hY N
  have hms : Measurable fun Z : Config d N => ∑ i, centeredFirst μ V (Z i) :=
    Finset.measurable_sum _ fun i _ => hx.comp (measurable_pi_apply i)
  simp_rw [projDiff_dev hN hi,enorm_mul,Real.enorm_eq_ofReal (inv_nonneg.mpr h0.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc,
    ENNReal.ofReal_mul (by positivity),mul_add,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_right ((lintegral_mono fun _ => enorm_add_le _ _).trans ?_) _
  rw [lintegral_add_left hms.enorm]
  exact add_le_add hu hv

#print axioms projDiff_mean
#print axioms projDiff_bound
end KineticRiesz.Pro.MainC.Equal
