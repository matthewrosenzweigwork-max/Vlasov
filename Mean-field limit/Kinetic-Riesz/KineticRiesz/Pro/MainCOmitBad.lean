module
public import KineticRiesz.Impl.LaneC.LemFieldderGeneric
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Restrict the fluctuation field to an arbitrary small event. -/
theorem delta_event {i : Fin N} {μ : Measure (Config d N)}
    {B : Set (Config d N)} (hB : MeasurableSet B) (hN : 2 ≤ N)
    {C : ℝ≥0∞} {g : Phase d → ℝ}
    (hLm : Measurable (Function.uncurry (fun x y : Phase d =>
      K (x.1 - y.1) - vlasovForce K g x.1)))
    (hC : ∀ k : Fin N, i ≠ k →
      ∫⁻ Z, B.indicator 1 Z * ‖K ((Z i).1 - (Z k).1) - vlasovForce K g (Z i).1‖ₑ ∂μ ≤ C) :
    ∫⁻ Z, B.indicator 1 Z * ‖DeltaK K g Z i‖ₑ ∂μ ≤ C := by
  let L := fun k (Z : Config d N) => ‖K ((Z i).1 - (Z k).1) - vlasovForce K g (Z i).1‖ₑ
  let S := Finset.univ.filter fun k => k ≠ i
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < (N:ℝ) - 1 := by linarith
  have hLm' (k) : Measurable (fun Z => B.indicator 1 Z * L k Z) :=
    (measurable_const.indicator hB).mul
      (hLm.comp (show Measurable (fun Z : Config d N => (Z i,Z k)) by fun_prop)).enorm
  refine (lintegral_mono (g := fun Z => ENNReal.ofReal ((N:ℝ)-1)⁻¹ *
      ∑ k ∈ S, B.indicator 1 Z * L k Z) (fun Z => ?_)).trans ?_
  · dsimp only
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_right (enorm_DeltaK_le K g hN Z i) _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun k _ => hLm' k)]
  refine (mul_le_mul_right (Finset.sum_le_sum (fun k hk =>
    hC k (Ne.symm (Finset.mem_filter.mp hk).2))) _).trans_eq ?_
  have hc : (S.card:ℝ) = N - 1 := by
    rw [show S.card = N - 1 from card_filter_ne_eq i,Nat.cast_sub (by omega),Nat.cast_one]
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc,← ENNReal.ofReal_natCast,
    hc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ h1.ne',ENNReal.ofReal_one,one_mul]

theorem bad_weight {i j : Fin N} {μ : Measure (Config d N)}
    {B : Set (Config d N)} (hB : MeasurableSet B)
    {X Y : Config d N → Pos d} {C : ℝ≥0∞} {D : ℝ}
    (hX : ∫⁻ Z, B.indicator 1 Z * ‖X Z‖ₑ ∂μ ≤ C) (hY : ∀ Z, ‖Y Z‖ ≤ D)
    {a : Phase d → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : 0 < b) (hb1 : b ≤ 1)
    {li lj : ℕ} (hli : li ≤ 2) (hlj : lj ≤ 2) :
    ∫⁻ Z, B.indicator 1 Z * ENNReal.ofReal ((a (Z i) + b)⁻¹ ^ li) *
      ENNReal.ofReal ((a (Z j) + b)⁻¹ ^ lj) * ‖X Z - Y Z‖ₑ ∂μ ≤
      ENNReal.ofReal (b⁻¹ ^ 4) * (C + μ B * ENNReal.ofReal D) := by
  have h : (∫⁻ Z, B.indicator 1 Z * ENNReal.ofReal D ∂μ) = μ B * ENNReal.ofReal D := by
    rw [lintegral_mul_const _ (show Measurable (B.indicator (1 : Config d N → ℝ≥0∞)) from measurable_const.indicator hB), lintegral_indicator hB]
    simp
  rw [←h]
  refine le_trans ?_ (mul_le_mul_right (add_le_add hX le_rfl) _)
  rw [←lintegral_add_right _ (show Measurable (fun Z => B.indicator 1 Z * ENNReal.ofReal D) from
    (measurable_const.indicator hB).mul measurable_const),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun Z => ?_
  rw [← mul_add, mul_left_comm (ENNReal.ofReal _) (B.indicator 1 Z), mul_assoc (B.indicator 1 Z) _ _, mul_assoc (B.indicator 1 Z) _ _]
  refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
  · rw [show b⁻¹ ^ 4 = b⁻¹^2 * b⁻¹^2 by ring, ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (score_le_inv_sq (ha _) hb hb1 hli))
      (ENNReal.ofReal_le_ofReal (score_le_inv_sq (ha _) hb hb1 hlj))
  · exact enorm_sub_le.trans (add_le_add le_rfl
      ((ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hY Z))))

#print axioms delta_event
#print axioms bad_weight
end KineticRiesz.Pro.MainC
