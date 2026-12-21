module
public import KineticRiesz.Ext.KRFluct.PairMoment
public import KineticRiesz.Impl.LaneB.LemStatsD2
/-! The two conditional moment steps of the tagged-particle distinct-label estimate
(manuscript lines 3573–3592). The tagged coordinate is not centered. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {N : ℕ} {G : E → E → E → ℝ} {p : ℝ} {i : Fin N}

def taggedCross (G : E → E → E → ℝ) (i : Fin N) (J K : Finset (Fin N)) (z : Fin N → E) :=
  ∑ j ∈ J, ∑ k ∈ K, G (z i) (z j) (z k)

theorem taggedCross_moment
    (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (hc2 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0)
    (hc3 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0)
    {J K : Finset (Fin N)} (hiJ : i ∉ J) (hiK : i ∉ K) (h : Disjoint J K)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    AEStronglyMeasurable (taggedCross G i J K) (Measure.pi fun _ => μ) ∧
    ∫⁻ z, ‖taggedCross G i J K z‖ₑ ^ p ∂(Measure.pi fun _ => μ) ≤
      2 ^ p * (J.card * (2 ^ p * (K.card *
        ∫⁻ r, ‖G r.1 r.2.1 r.2.2‖ₑ ^ p ∂μ.prod (μ.prod μ)))) := by
  obtain ⟨_,s2,s3⟩ := G_sections μ G hG
  set P := Measure.pi fun _ : Fin N => μ
  let I : Finset (Fin N) := {i}
  set Γ := ∫⁻ r, ‖G r.1 r.2.1 r.2.2‖ₑ ^ p ∂μ.prod (μ.prod μ)
  have hIJ : ∀ j ∈ I, ∀ k ∈ J, j ≠ k := by simp [I,hiJ]
  have hIK : ∀ j ∈ I, ∀ k ∈ K, j ≠ k := by simp [I,hiK]
  have hJK : ∀ j ∈ J, ∀ k ∈ K, j ≠ k := fun j hj k hk he => Finset.disjoint_left.mp h hj (he.symm ▸ hk)
  -- The conditional two-level estimate is specialized from LemStatsD2.fixed_coloring_bound.
  have hterm_m : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K,
      AEStronglyMeasurable (fun z : Fin N → E => G (z i) (z j) (z k)) P :=
    fun i hi j hj k hk => hG.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_triple μ (hIJ i hi j hj) (hIK i hi k hk) (hJK j hj k hk))
  have hterm_l : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K, ∫⁻ z, ‖G (z i) (z j) (z k)‖ₑ ^ p ∂P = Γ := by
    intro i hi j hj k hk
    have hmp := measurePreserving_triple μ (hIJ i hi j hj) (hIK i hi k hk) (hJK j hj k hk)
    have := lintegral_map' (μ := P) (f := fun r : E × E × E => ‖G r.1 r.2.1 r.2.2‖ₑ ^ p)
      (g := fun z => (z i, (z j, z k)))
      (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable.aemeasurable.enorm.pow_const p)
      hmp.measurable.aemeasurable
    rw [hmp.map_eq] at this
    exact this.symm
  -- level 3: the class `K`
  have lev3 : ∀ i ∈ I, ∀ j ∈ J,
      ∫⁻ z, ‖∑ k ∈ K, G (z i) (z j) (z k)‖ₑ ^ p ∂P ≤ 2 ^ p * (K.card * Γ) := by
    intro i hi j hj
    have h := cond_singlemoment (fun _ : Fin N => μ) K (fun k z => G (z i) (z j) (z k)) p hp1 hp2
      (fun k hk => hterm_m i hi j hj k hk)
      (fun k hk z z' hzk hout => by
        have hiK : i ∉ K := fun h => hIK i hi i h rfl
        have hjK : j ∉ K := fun h => hJK j hj j h rfl
        simp only [hzk, hout i hiK, hout j hjK])
      (fun k hk => by
        have hik := hIK i hi k hk
        have hjk := hJK j hj k hk
        filter_upwards [ae_pair μ (hIJ i hi j hj) (s3.and hc3)] with z hz
        simp only [Function.update_self, Function.update_of_ne hik, Function.update_of_ne hjk]
        exact hz)
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun k hk => hterm_l i hi j hj k hk), Finset.sum_const, nsmul_eq_mul]
  -- level 2: the class `J`
  have lev2 : ∀ i ∈ I, ∫⁻ z, ‖∑ j ∈ J, ∑ k ∈ K, G (z i) (z j) (z k)‖ₑ ^ p ∂P ≤
      2 ^ p * (J.card * (2 ^ p * (K.card * Γ))) := by
    intro i hi
    have h := cond_singlemoment (fun _ : Fin N => μ) J
      (fun j z => ∑ k ∈ K, G (z i) (z j) (z k)) p hp1 hp2
      (fun j hj => Finset.aestronglyMeasurable_fun_sum K fun k hk => hterm_m i hi j hj k hk)
      (fun j hj z z' hzj hout => by
        have hiJ : i ∉ J := fun h => hIJ i hi i h rfl
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkJ : k ∉ J := fun h => hJK k h k hk rfl
        simp only [hzj, hout i hiJ, hout k hkJ])
      (fun j hj => by
        have hij := hIJ i hi j hj
        have hall : ∀ᵐ z ∂P, ∀ k ∈ K, Integrable (fun y => G (z i) y (z k)) μ ∧
            ∫ y, G (z i) y (z k) ∂μ = 0 :=
          (Filter.eventually_all_finset K).2 fun k hk => ae_pair μ (hIK i hi k hk) (s2.and hc2)
        filter_upwards [hall] with z hz
        have e' : (fun x => ∑ k ∈ K, G ((Function.update z j x) i) ((Function.update z j x) j)
            ((Function.update z j x) k)) = fun x => ∑ k ∈ K, G (z i) x (z k) := by
          funext x
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Function.update_of_ne hij, Function.update_self,
            Function.update_of_ne (hJK j hj k hk).symm]
        rw [e']
        refine ⟨integrable_finsetSum K fun k hk => (hz k hk).1, ?_⟩
        rw [integral_finsetSum K fun k hk => (hz k hk).1]
        exact Finset.sum_eq_zero fun k hk => (hz k hk).2)
    calc ∫⁻ z, ‖∑ j ∈ J, ∑ k ∈ K, G (z i) (z j) (z k)‖ₑ ^ p ∂P
        ≤ 2 ^ p * ∑ j ∈ J, ∫⁻ z, ‖∑ k ∈ K, G (z i) (z j) (z k)‖ₑ ^ p ∂P := h
      _ ≤ 2 ^ p * ∑ j ∈ J, (2 ^ p * (K.card * Γ)) := by
          gcongr with j hj; exact lev3 i hi j hj
      _ = 2 ^ p * (J.card * (2 ^ p * (K.card * Γ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨Finset.aestronglyMeasurable_fun_sum J fun j hj =>
    Finset.aestronglyMeasurable_fun_sum K (hterm_m i (by simp [I]) j hj), lev2 i (by simp [I])⟩

theorem taggedCross_eLpNorm
    (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (hc2 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0)
    (hc3 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0)
    {J K : Finset (Fin N)} (hiJ : i ∉ J) (hiK : i ∉ K) (h : Disjoint J K)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (taggedCross G i J K) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤
      4 * ENNReal.ofReal ((N : ℝ) ^ (2 / p)) * eLpNorm (fun r : E × E × E => G r.1 r.2.1 r.2.2) (ENNReal.ofReal p)
        (μ.prod (μ.prod μ)) := by
  have hp0 : 0 < p := by linarith
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
      (taggedCross_moment hG hc2 hc3 hiJ hiK h hp1 hp2).1, hpE]
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [one_div, ENNReal.rpow_inv_rpow hp0.ne', ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
        hG.aestronglyMeasurable, hpE, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have h4 : (4 : ℝ≥0∞) ^ p = 2 ^ p * 2 ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; norm_num
  have hN : ENNReal.ofReal ((N : ℝ) ^ (2 / p)) ^ p = (N : ℝ≥0∞) * N := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hp0.ne',
      Real.rpow_two, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, pow_two]
  rw [h4,hN]
  refine (taggedCross_moment hG hc2 hc3 hiJ hiK h hp1 hp2).2.trans ?_
  calc _ ≤ 2 ^ p * ((N : ℝ≥0∞) * (2 ^ p * (N * ∫⁻ r, ‖G r.1 r.2.1 r.2.2‖ₑ ^ p ∂μ.prod (μ.prod μ)))) := by
          gcongr
          · exact (Finset.card_le_univ _).trans (by simp)
          · exact (Finset.card_le_univ _).trans (by simp)
    _ = _ := by ring

/-- Both occurrences of the particle number in the denominator have the frozen normalizations. -/
def distinctResidual (G : E → E → E → ℝ) (i : Fin N) (z : Fin N → E) :=
  Real.sqrt N * (((N : ℝ)-1)⁻¹)^2 * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).filter (· ≠ j), G (z i) (z j) (z k)

theorem distinctResidual_eLpNorm (N : ℕ) (hN : 2 ≤ N)
    
    (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (hc2 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0)
    (hc3 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0)
    (i : Fin N) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (distinctResidual G i) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal (64 * (N : ℝ) ^ (2 / p - 3 / 2)) *
        eLpNorm (fun r : E × E × E => G r.1 r.2.1 r.2.2) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) := by
  let c : ℝ := Real.sqrt N * (((N : ℝ)-1)⁻¹)^2 * (4 / 2 ^ N)
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hn1 : (0:ℝ) < N - 1 := by linarith
  have hc : 0 < c := by unfold c; positivity
  let X (a : Fin N → Bool) := taggedCross G i ((Finset.univ.erase i).filter fun j => a j = true)
    ((Finset.univ.erase i).filter fun j => a j = false)
  have he : distinctResidual G i = c • ∑ a, X a := by
    funext z
    simp only [distinctResidual, X, c, Pi.smul_apply, Finset.sum_apply, taggedCross, smul_eq_mul]
    rw [color_decouple (Finset.univ.erase i) (fun j k => G (z i) (z j) (z k)), smul_eq_mul]
    ring
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le]
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  let Γ := eLpNorm (fun r : E × E × E => G r.1 r.2.1 r.2.2) (ENNReal.ofReal p) (μ.prod (μ.prod μ))
  let R := (4:ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 / p)) * Γ
  have hsum : eLpNorm (∑ a, X a) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N) * R := by
    refine (eLpNorm_sum_le h1p).trans ?_
    have hX (a : Fin N → Bool) : eLpNorm (X a) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤ R := by
      refine taggedCross_eLpNorm hG hc2 hc3 (by simp) (by simp) ?_ hp1 hp2
      rw [Finset.disjoint_left]
      simp_all only [Finset.mem_filter, Bool.false_eq_true, and_false, imp_false, not_and, and_imp]
      grind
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
  calc _ ≤ Real.sqrt N * (2 / N)^2 * (4 / 2 ^ N) * 2 ^ N * 4 * (N:ℝ) ^ (2 / p) := by
          gcongr
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt hn.le]

#print axioms distinctResidual_eLpNorm
end KineticRiesz.Pro.Tagged
