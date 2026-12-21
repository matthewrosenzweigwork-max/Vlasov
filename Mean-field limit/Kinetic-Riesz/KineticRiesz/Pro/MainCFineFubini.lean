module
public import KineticRiesz.Pro.MainPCost
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

theorem ordered_cost {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℝ≥0∞}
    (hN : 2 ≤ N) {F : Fin N → Fin N → X → ℝ} {G : Fin N → Fin N → X → ℝ≥0∞}
    (hm : ∀ i j, Measurable (G i j)) (hF : ∀ i j x, ‖F i j x‖ₑ ≤ G i j x)
    (hG : ∀ i j, i ≠ j → ∫⁻ x, G i j x ∂μ ≤ B) :
    ∫⁻ x, ‖((N:ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), F i j x‖ₑ ∂μ ≤
      ENNReal.ofReal (N:ℝ) * B := by
  let D (i : Fin N) := Finset.univ.filter fun j => j ≠ i
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hcoeff : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hrow (i : Fin N) : ∫⁻ x, ∑ j ∈ D i, G i j x ∂μ ≤ ENNReal.ofReal ((N:ℝ)-1) * B := by
    rw [lintegral_finsetSum _ (fun j _ => hm i j)]
    refine (Finset.sum_le_sum (g := fun _ => B) (fun j hj =>
      hG i j (Ne.symm (Finset.mem_filter.mp hj).2))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast]
    simp only [D,Finset.filter_ne',Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have hl : ∀ i, Measurable (fun x => ∑ j ∈ D i, G i j x) :=
    fun i => Finset.measurable_fun_sum _ (fun j _ => hm i j)
  refine le_trans (b := ∫⁻ x, ENNReal.ofReal ((N:ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ D i, G i j x ∂μ) ?_ ?_
  · refine lintegral_mono fun x => ?_
    rw [enorm_mul,Real.enorm_of_nonneg hcoeff]
    exact mul_le_mul_right ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hF i j x))) _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun i _ => hl i)]
  refine (mul_le_mul_right (Finset.sum_le_sum (fun i _ => hrow i)) _).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    mul_left_comm,← mul_assoc (ENNReal.ofReal ((N:ℝ)-1)⁻¹),← ENNReal.ofReal_mul hcoeff,
    inv_mul_cancel₀ (sub_pos.mpr hn).ne',ENNReal.ofReal_one,one_mul]

/-- Integrate the absolute error at fixed lag before the ordered pair sum.
The lower endpoint at the left of the moving time window is excluded and
the zero-lag point has zero measure. -/
theorem total_lintegral (hN : 2 ≤ N) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (μ : Measure (Config d N)) [SFinite μ] {B : ℝ → ℝ≥0∞}
    (hm : ∀ i j : Fin N, Measurable fun p : Config d N × ℝ =>
      err K χ ψ r₀ M δ α r b h f a₀ Zf i j t (projIcc 0 (T:ℝ) T.2 p.2) p.1)
    (hb : ∀ u ∈ Icc (max (t-h) 0) t, u < t → ∀ i j : Fin N, i ≠ j →
      ∫⁻ z, ‖err K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z‖ₑ ∂μ ≤ B u) :
    ∫⁻ z, ‖totalError K χ ψ r₀ M δ α r b h f a₀ Zf t z‖ₑ ∂μ ≤
      ENNReal.ofReal (N:ℝ) * ∫⁻ u in Ioc (max (t-h) 0) t, B u := by
  let a := max (t-h) 0
  let E (i j : Fin N) (z : Config d N) (u : ℝ) :=
    ‖err K χ ψ r₀ M δ α r b h f a₀ Zf i j t (projIcc 0 (T:ℝ) T.2 u) z‖ₑ
  let G (i j : Fin N) (z : Config d N) := ∫⁻ u in Ioc a t, E i j z u
  have he (u) (hu : u ∈ Ioc a t) : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem T.2 (show u ∈ Icc (0:ℝ) T from
      ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩))
  have hme (i j : Fin N) : Measurable (Function.uncurry (E i j)) := (hm i j).enorm
  refine ordered_cost (G := G) (F := residual K χ ψ r₀ M δ α r b h f a₀ Zf t)
    hN (fun i j => (hme i j).lintegral_prod_right') ?_ ?_
  · intro i j z
    rw [residual,intervalIntegral.integral_of_le (max_le (sub_le_self _ hh.le) ht.1)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hw : ‖1-(t-u)/h‖ₑ ≤ 1 := by
      have hl := (le_max_left (t-h) 0).trans hu.1.le
      have hx : (t-u)/h ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
      rw [Real.enorm_of_nonneg (by linarith),ENNReal.ofReal_le_one]
      exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hu.2) hh.le)
    unfold E
    rw [he u hu,enorm_mul]
    exact mul_le_of_le_one_left zero_le hw
  · intro i j hij
    unfold G
    rw [lintegral_lintegral_swap (hme i j).aemeasurable]
    refine lintegral_mono_ae ?_
    have he' : ∀ᵐ u ∂volume, u ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he'] with u hu hut
    simp only [E,he u hu]
    exact hb u (Ioc_subset_Icc_self hu) (lt_of_le_of_ne hu.2 hut) i j hij

#print axioms ordered_cost
#print axioms total_lintegral
end Fine
end KineticRiesz.Pro.MainC
