module

public import KineticRiesz.Pro.ClassSameMean

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneB.LemStats

variable {n : ℕ} {E : Type*} [MeasurableSpace E]

variable (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

theorem diag_clip (hn : 1 ≤ (n:ℝ)) {ξ : ℝ} (hξ : ξ ≤ 1/2)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (F : Fin n → Fin n → E → E → ℝ)
    (hm : ∀ i j, i ≠ j → Measurable (Function.uncurry (F i j)))
    (hF : ∀ i j, i ≠ j → ∀ z y, 0 ≤ F i j z y)
    (hb : ∀ i j, i ≠ j →
        ∫⁻ z, ENNReal.ofReal (F i j z.1 z.2) ∂(μ i).prod (μ j) ≤ ENNReal.ofReal B)
    (hd : ∀ i j, i ≠ j → ∫⁻ z, ENNReal.ofReal
        (F i j z.1 z.2 - min (F i j z.1 z.2) ((n:ℝ)^(1/4:ℝ))) ∂(μ i).prod (μ j)
          ≤ ENNReal.ofReal (D*(n:ℝ)^(-ξ))) :
    ∃ G : (Fin n → E) → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      (∫⁻ z, ENNReal.ofReal (G z) ∂Measure.pi μ) ≤ ENNReal.ofReal ((D+4)*(n:ℝ)^(-ξ)) ∧
      ∀ z, diagonal (fun i j => F i j (z i) (z j)) ≤ B+1+G z := by
  let L := (n:ℝ)^(1/4:ℝ)
  let P := Measure.pi μ
  let T := fun i j z y => min (F i j z y) L
  let b := fun i j => ∫ z : Fin n → E, T i j (z i) (z j) ∂P
  let R := fun i j z y => F i j z y - T i j z y
  let A := fun i j z y => T i j z y - b i j
  have hTm (i j) (hij : i ≠ j) : Measurable (Function.uncurry (T i j)) :=
    (hm _ _ hij).min measurable_const
  have hT0 (i j) (hij : i ≠ j) (z y) : 0 ≤ T i j z y :=
    le_min (hF _ _ hij z y) (by unfold L; positivity)
  have hT1 (i j z y) : T i j z y ≤ L := min_le_right _ _
  have hTi (i j) (hij : i ≠ j) : Integrable (pairEval T (i,j)) P :=
    Integrable.of_bound (pairEval_meas (hTm _ _ hij)).aestronglyMeasurable L
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ pairEval T (i,j) x from hT0 _ _ hij _ _)]
        exact hT1 _ _ _ _)
  have hb0 (i j) (hij : i ≠ j) : 0 ≤ b i j := integral_nonneg fun _ => hT0 _ _ hij _ _
  have hb1 (i j) (hij : i ≠ j) : b i j ≤ L := by
    refine (integral_mono (hTi _ _ hij) (integrable_const L) (fun _ => hT1 _ _ _ _)).trans ?_
    simp [P]
  have hb2 (i j) (hij : i ≠ j) : b i j ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    change ENNReal.ofReal (∫ x, pairEval T (i,j) x ∂P) ≤ _
    rw [ofReal_integral_eq_lintegral_ofReal (hTi _ _ hij) (Eventually.of_forall fun _ =>
      hT0 _ _ hij _ _)]
    refine (lintegral_mono (g := fun x => ENNReal.ofReal (pairEval F (i,j) x))
      fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    exact ((Triple.mp_pair μ hij).lintegral_comp (hm _ _ hij).ennreal_ofReal).le.trans
      (hb _ _ hij)

  have hZ (p) (hp : p ∈ offPairs n) : ∫ x, pairEval A p x ∂P = 0 := by
    change ∫ x, pairEval T p x - b p.1 p.2 ∂P = 0
    rw [integral_sub (hTi _ _ (mem_offPairs.mp hp)) (integrable_const _),integral_const,
      probReal_univ,one_smul,sub_eq_zero]
    rfl
  obtain ⟨hAm,hA0,hAi⟩ := diag_var μ hn hξ (B := A)
    (fun i j hij => (hTm i j hij).sub measurable_const)
    (fun i j hij z y => abs_le.mpr (by
      change -L ≤ T i j z y - b i j ∧ T i j z y - b i j ≤ L
      constructor <;> linarith [hT1 i j z y, hT0 i j hij z y, hb1 i j hij, hb0 i j hij])) hZ
  obtain ⟨hRm,hR0,hRi⟩ := diag_err μ hn (show 0 ≤ D*(n:ℝ)^(-ξ) by positivity) (F := R)
    (fun i j hij => (hm i j hij).sub (hTm i j hij))
    (fun _ _ _ _ _ => sub_nonneg.mpr (min_le_left _ _)) hd
  let Y := fun x : Fin n → E => diagonal (fun i j => A i j (x i) (x j))
  let Z := fun x : Fin n → E => diagonal (fun i j => R i j (x i) (x j))
  refine ⟨fun x => Z x + (Y x)^2,hRm.add hAm,fun x => add_nonneg (hR0 x) (hA0 x),?_,?_⟩
  · have he (x) := ENNReal.ofReal_add (hR0 x) (hA0 x)
    change (∫⁻ x, ENNReal.ofReal (Z x + (Y x)^2) ∂P) ≤ _
    have he' (x) : ENNReal.ofReal (Z x + (Y x)^2) =
        ENNReal.ofReal (Z x) + ENNReal.ofReal ((Y x)^2) := he x
    simp_rw [he']
    rw [lintegral_add_left hRm.ennreal_ofReal,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hRi hAi
  · intro x
    have h : diagonal (fun i j => F i j (x i) (x j)) = diagonal b + Y x + Z x := by
      simp only [Y,Z,diagonal,R,A,Finset.sum_sub_distrib]
      ring
    rw [h]
    nlinarith [diag_le_const hn hB hb2,sq_nonneg (Y x-1/2)]

#print axioms diag_clip

end KineticRiesz.Pro.Class
