module
public import KineticRiesz.Impl.LaneB.LemStatsD1
public import KineticRiesz.Impl.LaneC.LemFieldderA2Color

/-! Two conditional single-moment estimates and the decoupling of manuscript
lines 3305–3311. Compare the three-colour argument in Impl/LaneB/LemStatsD2.
No symmetry of the kernel is required. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {N : ℕ} {b : E → E → ℝ} {p : ℝ}

def cross (b : E → E → ℝ) (I J : Finset (Fin N)) (z : Fin N → E) :=
  ∑ i ∈ I, ∑ j ∈ J, b (z i) (z j)

theorem cross_measurable (hb : IsCentered μ μ b) {I J : Finset (Fin N)} (h : Disjoint I J) :
    AEStronglyMeasurable (cross b I J) (Measure.pi fun _ => μ) := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
    Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
  exact hb.1.aestronglyMeasurable.comp_measurePreserving
    (measurePreserving_pair μ (fun hij : i = j => Finset.disjoint_left.mp h hi (hij.symm ▸ hj)))

theorem cross_moment (hb : IsCentered μ μ b) {I J : Finset (Fin N)} (h : Disjoint I J)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫⁻ z, ‖cross b I J z‖ₑ ^ p ∂(Measure.pi fun _ => μ) ≤
      2 ^ p * (I.card * (2 ^ p * (J.card * ∫⁻ r, ‖b r.1 r.2‖ₑ ^ p ∂μ.prod μ))) := by
  set P := Measure.pi fun _ : Fin N => μ
  set Γ := ∫⁻ r, ‖b r.1 r.2‖ₑ ^ p ∂μ.prod μ
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, i ≠ j := fun i hi j hj hij =>
    Finset.disjoint_left.mp h hi (hij.symm ▸ hj)
  have hterm : ∀ i ∈ I, ∀ j ∈ J,
      AEStronglyMeasurable (fun z : Fin N → E => b (z i) (z j)) P :=
    fun i hi j hj => hb.1.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_pair μ (hIJ i hi j hj))
  have hval : ∀ i ∈ I, ∀ j ∈ J, ∫⁻ z, ‖b (z i) (z j)‖ₑ ^ p ∂P = Γ := by
    intro i hi j hj
    have hmp := measurePreserving_pair μ (hIJ i hi j hj)
    have he := lintegral_map' (μ := P) (f := fun r : E × E => ‖b r.1 r.2‖ₑ ^ p)
      (g := fun z => (z i, z j))
      (by rw [hmp.map_eq]; exact hb.1.aestronglyMeasurable.aemeasurable.enorm.pow_const p)
      hmp.measurable.aemeasurable
    rw [hmp.map_eq] at he
    exact he.symm
  have row : ∀ i ∈ I, ∫⁻ z, ‖∑ j ∈ J, b (z i) (z j)‖ₑ ^ p ∂P ≤ 2 ^ p * (J.card * Γ) := by
    intro i hi
    have he := cond_singlemoment (fun _ : Fin N => μ) J (fun j z => b (z i) (z j)) p hp1 hp2
      (hterm i hi)
      (fun j hj z z' hz hout => by rw [hz, hout i (Finset.disjoint_left.mp h hi)])
      (fun j hj => by
        filter_upwards [ae_coord μ i (hb.1.prod_right_ae.and hb.2.1)] with z hz
        simp only [Function.update_of_ne (hIJ i hi j hj), Function.update_self]
        exact hz)
    refine he.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (g := fun _ => Γ) (hval i hi), Finset.sum_const, nsmul_eq_mul]
  have he := cond_singlemoment (fun _ : Fin N => μ) I
    (fun i z => ∑ j ∈ J, b (z i) (z j)) p hp1 hp2
    (fun i hi => Finset.aestronglyMeasurable_fun_sum J (hterm i hi))
    (fun i hi z z' hz hout => by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hz, hout j (Finset.disjoint_right.mp h hj)])
    (fun i hi => by
      have hall : ∀ᵐ z ∂P, ∀ j ∈ J, Integrable (fun x => b x (z j)) μ ∧
          ∫ x, b x (z j) ∂μ = 0 :=
        (Filter.eventually_all_finset J).2 fun j hj =>
          ae_coord μ j (hb.1.prod_left_ae.and hb.2.2)
      filter_upwards [hall] with z hz
      have e : (fun x => ∑ j ∈ J, b ((Function.update z i x) i) ((Function.update z i x) j)) =
          fun x => ∑ j ∈ J, b x (z j) := by
        funext x
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_self, Function.update_of_ne (hIJ i hi j hj).symm]
      rw [e]
      refine ⟨integrable_finsetSum J fun j hj => (hz j hj).1, ?_⟩
      rw [integral_finsetSum J fun j hj => (hz j hj).1]
      exact Finset.sum_eq_zero fun j hj => (hz j hj).2)
  refine he.trans ?_
  calc
    _ ≤ 2 ^ p * ∑ _i ∈ I, 2 ^ p * (J.card * Γ) := by gcongr with i hi; exact row i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem cross_eLpNorm (hb : IsCentered μ μ b) {I J : Finset (Fin N)} (h : Disjoint I J)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (cross b I J) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤
      4 * ENNReal.ofReal ((N : ℝ) ^ (2 / p)) * eLpNorm (Function.uncurry b) (ENNReal.ofReal p)
        (μ.prod μ) := by
  have hp0 : 0 < p := by linarith
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
      (cross_measurable hb h), hpE]
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [one_div, ENNReal.rpow_inv_rpow hp0.ne', ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
        hb.1.aestronglyMeasurable, hpE, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have h4 : (4 : ℝ≥0∞) ^ p = 2 ^ p * 2 ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; norm_num
  have hN : ENNReal.ofReal ((N : ℝ) ^ (2 / p)) ^ p = (N : ℝ≥0∞) * N := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hp0.ne',
      Real.rpow_two, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, pow_two]
  rw [h4,hN]
  refine (cross_moment hb h hp1 hp2).trans ?_
  calc _ ≤ 2 ^ p * ((N : ℝ≥0∞) * (2 ^ p * (N * ∫⁻ r, ‖b r.1 r.2‖ₑ ^ p ∂μ.prod μ))) := by
          gcongr
          · exact (Finset.card_le_univ _).trans (by simp)
          · exact (Finset.card_le_univ _).trans (by simp)
    _ = _ := by simp only [Function.uncurry]; ring

/-- Both occurrences of the particle number in the denominator have the frozen normalizations. -/
def residual (b : E → E → ℝ) (z : Fin N → E) :=
  (Real.sqrt N)⁻¹ * ((N : ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), b (z i) (z j)

theorem residual_eLpNorm (N : ℕ) (hN : 2 ≤ N)
    (hb : IsCentered μ μ b) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (residual (N := N) b) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal (32 * (N : ℝ) ^ (2 / p - 3 / 2)) *
        eLpNorm (Function.uncurry b) (ENNReal.ofReal p) (μ.prod μ) := by
  let c : ℝ := (Real.sqrt N)⁻¹ * ((N : ℝ)-1)⁻¹ * (4 / 2 ^ N)
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hn1 : (0:ℝ) < N - 1 := by linarith
  have hc : 0 < c := by unfold c; positivity
  let X (a : Fin N → Bool) := cross b (Finset.univ.filter fun i => a i = true)
    (Finset.univ.filter fun i => a i = false)
  have he : residual (N := N) b = c • ∑ a, X a := by
    funext z
    simp only [residual, X, c, Pi.smul_apply, Finset.sum_apply, cross, smul_eq_mul]
    rw [color_decouple Finset.univ (fun i j => b (z i) (z j)), smul_eq_mul]
    ring
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le]
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  let Γ := eLpNorm (Function.uncurry b) (ENNReal.ofReal p) (μ.prod μ)
  let R := (4:ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 / p)) * Γ
  have hsum : eLpNorm (∑ a, X a) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N) * R := by
    refine (eLpNorm_sum_le h1p).trans ?_
    have hX (a : Fin N → Bool) : eLpNorm (X a) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤ R := by
      apply cross_eLpNorm hb _ hp1 hp2
      rw [Finset.disjoint_left]
      simp
    refine (Finset.sum_le_sum fun a _ => hX a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, ENNReal.ofReal_pow (by norm_num)]
    push_cast
    simp
  refine (mul_le_mul_right hsum _).trans ?_
  unfold R
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hnl : ((N : ℝ)-1)⁻¹ ≤ 2 / N := by
    rw [inv_le_iff_one_le_mul₀ hn1, div_mul_eq_mul_div, le_div_iff₀ hn]
    linarith
  have hpow : (N:ℝ) ^ ((3:ℝ)/2) = N * Real.sqrt N := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [Real.rpow_sub hn, hpow]
  unfold c
  calc _ ≤ (Real.sqrt N)⁻¹ * (2 / N) * (4 / 2 ^ N) * 2 ^ N * 4 * (N:ℝ) ^ (2 / p) := by
          gcongr
    _ = _ := by field_simp; ring

#print axioms residual_eLpNorm
end KineticRiesz.Pro.Fluct
