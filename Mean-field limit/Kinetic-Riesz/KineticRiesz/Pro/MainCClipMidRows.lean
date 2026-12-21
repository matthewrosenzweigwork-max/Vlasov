module
public import KineticRiesz.Pro.MainCClipMidDelete
public import KineticRiesz.Impl.LaneC.LemFieldderA1Int

/-! At lines 3060–3064 one can average a row using an unused independent
coordinate. This reduces the entire projection cost to the same one-label estimate
as for the unshifted raw pair, and a product of two first moments. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {U V : Phase d → Phase d → ℝ} {A B D : ℝ≥0∞}

theorem avg_row_contact (hN : 3 ≤ N) (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) (p : Tag N) (hp : p.1 ≠ p.2)
    (hA : ∫⁻ t, ‖Function.uncurry U t‖ₑ ∂μ.prod μ ≤ A)
    (hB : ∫⁻ t, ‖Function.uncurry V t‖ₑ ∂μ.prod μ ≤ B)
    (hD : ∀ i ∈ pairSet p, ∀ k ∉ pairSet p, ∫⁻ Z, tagW V p Z * ‖U (Z i) (Z k)‖ₑ
      ∂Measure.pi (fun _ => μ) ≤ D) (i : Fin N) :
    ∫⁻ Z, tagW V p Z * ‖∫ y, U (Z i) y ∂μ‖ₑ ∂Measure.pi (fun _ => μ) ≤ D + B * A := by
  have hw := tagW_meas hV p
  have hM : Measurable (fun x => ∫ y, U x y ∂μ) :=
    hU.stronglyMeasurable.integral_prod_right.measurable
  by_cases hi : i ∈ pairSet p
  · have hc : (pairSet p).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ,Fintype.card_fin]; exact lt_of_le_of_lt (card_pairSet_le _) hN
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine le_add_right (le_trans ?_ (hD i hi k hk))
    have hki : i ≠ k := fun he => hk ((show i = k from he) ▸ hi)
    have hk₁ : p.1 ≠ k := fun he => hk (mem_pairSet.mpr (Or.inl he.symm))
    have hk₂ : p.2 ≠ k := fun he => hk (mem_pairSet.mpr (Or.inr he.symm))
    have hm : Measurable fun Z : Config d N => tagW V p Z * ‖U (Z i) (Z k)‖ₑ :=
      hw.mul (hU.comp (show Measurable (fun Z : Config d N => (Z i,Z k)) by fun_prop)).enorm
    rw [lintegral_pi_update (fun _ => μ) k hm]
    refine lintegral_mono fun Z => ?_
    simp only [tagW,Function.update_of_ne hk₁,Function.update_of_ne hk₂,
      Function.update_of_ne hki,Function.update_self]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
  · refine le_add_left (le_trans (deleted_indicator μ (pairSet p) (tagW V p)
      (fun Z => ‖∫ y, U (Z i) y ∂μ‖ₑ) hw (hM.enorm.comp (measurable_pi_apply i))
      (tagW_del _ _) (B := A) ?_) ?_)
    · intro Z
      simp only [zdMap_of_notMem hi]
      refine le_trans ((measurePreserving_eval (fun _ : Fin N => μ) i).lintegral_comp hM.enorm).le ?_
      refine le_trans ?_ hA
      rw [lintegral_prod _ hU.enorm.aemeasurable]
      exact lintegral_mono fun x => enorm_integral_le_lintegral_enorm _

    · rw [mass_tag μ hV p hp]
      exact mul_le_mul_left hB _

theorem projection_contact (hN : 3 ≤ N) (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) (p : Tag N) (hp : p.1 ≠ p.2)
    (hA : ∫⁻ t, ‖Function.uncurry U t‖ₑ ∂μ.prod μ ≤ A)
    (hB : ∫⁻ t, ‖Function.uncurry V t‖ₑ ∂μ.prod μ ≤ B)
    (hD : ∀ q : Tag N, q.1 ≠ q.2 → ¬ Disjoint (pairSet p) (pairSet q) →
      q ≠ p → q ≠ p.swap → ∫⁻ Z, tagW V p Z * ‖U (Z q.1) (Z q.2)‖ₑ
      ∂Measure.pi (fun _ => μ) ≤ D) (i j : Fin N) :
    ∫⁻ Z, tagW V p Z * ‖recenter μ U (Z i) (Z j) - U (Z i) (Z j)‖ₑ ∂Measure.pi (fun _ => μ) ≤
      (D + B*A) + (D + B*A) + B*A := by
  have hR := avg_row_contact hN hU hV p hp hA hB (D := D) (fun i hi k hk =>
    hD (i,k) (fun he => hk ((show i = k from he) ▸ hi))
      (Finset.not_disjoint_iff.mpr ⟨i,hi,mem_pairSet.mpr (Or.inl rfl)⟩)
      (fun he => hk (mem_pairSet.mpr (Or.inr (congrArg Prod.snd he))))
      (fun he => hk (mem_pairSet.mpr (Or.inl (congrArg Prod.snd he))))) i
  have hA' : ∫⁻ t, ‖Function.uncurry (fun x y => U y x) t‖ₑ ∂μ.prod μ ≤ A :=
    (Measure.measurePreserving_swap.lintegral_comp hU.enorm).trans_le hA
  have hL := avg_row_contact hN (U := fun x y => U y x) (hU.comp measurable_swap)
    hV p hp hA' hB (D := D) (fun i hi k hk =>
    hD (k,i) (fun he => hk ((show i = k from he.symm) ▸ hi))
      (Finset.not_disjoint_iff.mpr ⟨i,hi,mem_pairSet.mpr (Or.inr rfl)⟩)
      (fun he => hk (mem_pairSet.mpr (Or.inl (congrArg Prod.fst he))))
      (fun he => hk (mem_pairSet.mpr (Or.inr (congrArg Prod.fst he))))) j
  have hC : ‖∫ x, ∫ y, U x y ∂μ ∂μ‖ₑ ≤ A := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ hA)
    rw [lintegral_prod _ hU.enorm.aemeasurable]
    exact lintegral_mono fun x => enorm_integral_le_lintegral_enorm _
  have hw := tagW_meas hV p
  have hM : Measurable (fun Z : Config d N => tagW V p Z * ‖∫ y, U (Z i) y ∂μ‖ₑ) :=
    hw.mul (hU.stronglyMeasurable.integral_prod_right.measurable.enorm.comp (measurable_pi_apply i))
  refine le_trans ?_ (add_le_add (add_le_add hL hR)
    (mul_le_mul' ((mass_tag μ hV p hp).trans_le hB) hC))
  rw [← lintegral_mul_const _ hw]
  rw [← lintegral_add_right _ hM, ← lintegral_add_right _ (show Measurable (fun Z => tagW V p Z * ‖∫ x, ∫ y, U x y ∂μ ∂μ‖ₑ) from hw.mul measurable_const)]
  refine lintegral_mono fun Z => ?_
  simp only [recenter,← mul_add]
  refine mul_le_mul_right ?_ _
  rw [show ∀ a b c d : ℝ, a-b-c+d-a = -b-c+d by intros; ring]
  refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact enorm_sub_le.trans (by rw [enorm_neg])

#print axioms avg_row_contact
#print axioms projection_contact
end KineticRiesz.Pro.MainC
