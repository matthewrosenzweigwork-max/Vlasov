module
public import KineticRiesz.Pro.MainCDeleteRow
public import KineticRiesz.Pro.MainPDef

/-! Difference between the raw endpoint and the centered statistic. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

lemma ustat_nest (k : Phase d → Phase d → ℝ) (Z : Config d N) :
    ustat k Z = ((N:ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), k (Z i) (Z j) := by
  rw [ustat,Finset.sum_filter,Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by simp [ne_comm]

lemma ustat_row (hN : 2 ≤ N) (g : Phase d → ℝ) (Z : Config d N) :
    ustat (fun x _ => g x) Z = ∑ i, g (Z i) := by
  have hN' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  rw [ustat_nest,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.filter_ne' Finset.univ i,Finset.card_erase_of_mem
    (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,
    ← mul_assoc,inv_mul_cancel₀ (sub_pos.mpr hN').ne',one_mul]

def rawPair (F : Pos d → Pos d) (v : Phase d → Pos d) (x y : Phase d) :=
  inner ℝ (v x) (F (x.1-y.1))

lemma rawPair_meas {F : Pos d → Pos d} {v : Phase d → Pos d} (hF : Measurable F)
    (hv : Measurable v) : Measurable (Function.uncurry (rawPair F v)) :=
  (hv.comp measurable_fst).inner (hF.comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

lemma fineC_ustat (Z : Config d N) :
    fineC K χ ψ r b f (aAt a₀ Zf) t Z =
      ustat (rawPair (Kr K χ r) (regScore ψ b (aAt a₀ Zf t) (f t))) Z := by
  rw [ustat_nest];rfl

lemma endpoint_sub (hN : 2 ≤ N) (hg : ContDiff ℝ 1 (f t)) (h0 : ∀ z, 0 ≤ f t z)
    (Z : Config d N) :
    ustat (fluct (Kr K χ r) (f t)) Z - fineC K χ ψ r b f (aAt a₀ Zf) t Z =
    ustat (rawPair (Kr K χ r) (velScore (f t) - regScore ψ b (aAt a₀ Zf t) (f t))) Z -
      ∑ i, scoreRow (f t) (vlasovForce (Kr K χ r) (f t)) (Z i) := by
  rw [fineC_ustat,← ustat_row hN]
  simp only [ustat,← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fluct,← velocity_inner hg h0,rawPair,rawPair,scoreRow,
    Pi.sub_apply,inner_sub_right,inner_sub_left]
  ring

lemma raw_mean_bound (hN : 2 ≤ N) {F : Pos d → Pos d} {v : Phase d → Pos d}
    (hF : Measurable F) (hv : Measurable v) (g : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas g)] {B C : ℝ≥0∞}
    (hB : ∀ x, ∫⁻ y, ‖F (x-y.1)‖ₑ ∂densMeas g ≤ B)
    (hC : ∫⁻ x, ‖v x‖ₑ ∂densMeas g ≤ C) :
    ∫⁻ Z, ‖ustat (rawPair F v) Z‖ₑ ∂prodLaw g N ≤ (N:ℝ≥0∞)*(C*B) := by
  have hm := rawPair_meas hF hv
  refine (ustat_l1 hN (densMeas g) hm).trans (mul_le_mul_right ?_ _)
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  refine le_trans ?_ (mul_le_mul_left hC _)
  rw [← lintegral_mul_const _ hv.enorm]
  refine lintegral_mono fun x => ?_
  refine le_trans ?_ (mul_le_mul_right (hB x.1) _)
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun y => ?_
  simp only [Function.uncurry_apply_pair,rawPair]
  rw [Real.enorm_eq_ofReal_abs,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)

end KineticRiesz.Pro.MainC
