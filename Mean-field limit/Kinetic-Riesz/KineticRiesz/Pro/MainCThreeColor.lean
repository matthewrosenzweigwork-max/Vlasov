module
public import KineticRiesz.Pro.MainCHThird
public import KineticRiesz.Impl.LaneB.LemStatsD2

/-! Mixed moments of the centered three-label statistic, manuscript lines 1686–1704.
The outer two levels and the exact normalization of the coloring argument
adapt LaneB/LemStatsD2. The innermost sum is estimated separately. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {p : ℝ} {G : Phase d → Phase d → Phase d → ℝ}

section
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  (G : E → E → E → ℝ)
theorem mixed_coloring_bound
    (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (hc1 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G z q.1 q.2 ∂μ = 0)
    (hc2 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0)
    (c : Fin N → Fin 3) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {Γ : ℝ≥0∞}
    (lev3 : ∀ i ∈ cls c 0, ∀ j ∈ cls c 1,
        ∫⁻ z, ‖∑ k ∈ cls c 2, G (z i) (z j) (z k)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤ Γ) :
    ∫⁻ z, ‖colSum G c z‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤
      2 ^ p * ((cls c 0).card * (2 ^ p * ((cls c 1).card * Γ))) := by
  obtain ⟨s1, s2, s3⟩ := G_sections μ G hG
  set P := Measure.pi fun _ : Fin N => μ with hP
  set I := cls c 0 with hI
  set J := cls c 1 with hJ
  set K := cls c 2 with hK
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, i ≠ j := fun i hi j hj => ne_of_cls (by decide) hi hj
  have hIK : ∀ i ∈ I, ∀ k ∈ K, i ≠ k := fun i hi k hk => ne_of_cls (by decide) hi hk
  have hJK : ∀ j ∈ J, ∀ k ∈ K, j ≠ k := fun j hj k hk => ne_of_cls (by decide) hj hk
  have hterm_m : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K,
      AEStronglyMeasurable (fun z : Fin N → E => G (z i) (z j) (z k)) P :=
    fun i hi j hj k hk => hG.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_triple μ (hIJ i hi j hj) (hIK i hi k hk) (hJK j hj k hk))
  -- level 2: the class `J`
  have lev2 : ∀ i ∈ I, ∫⁻ z, ‖∑ j ∈ J, ∑ k ∈ K, G (z i) (z j) (z k)‖ₑ ^ p ∂P ≤
      2 ^ p * (J.card * Γ) := by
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
      _ ≤ 2 ^ p * ∑ j ∈ J, Γ := by
          gcongr with j hj; exact lev3 i hi j hj
      _ = 2 ^ p * (J.card * Γ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- level 1: the class `I`
  have h := cond_singlemoment (fun _ : Fin N => μ) I
    (fun i z => ∑ j ∈ J, ∑ k ∈ K, G (z i) (z j) (z k)) p hp1 hp2
    (fun i hi => Finset.aestronglyMeasurable_fun_sum J fun j hj =>
      Finset.aestronglyMeasurable_fun_sum K fun k hk => hterm_m i hi j hj k hk)
    (fun i hi z z' hzi hout => by
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      have hjI : j ∉ I := fun h => hIJ j h j hj rfl
      have hkI : k ∉ I := fun h => hIK k h k hk rfl
      simp only [hzi, hout j hjI, hout k hkI])
    (fun i hi => by
      have hall : ∀ᵐ z ∂P, ∀ j ∈ J, ∀ k ∈ K, Integrable (fun x => G x (z j) (z k)) μ ∧
          ∫ x, G x (z j) (z k) ∂μ = 0 :=
        (Filter.eventually_all_finset J).2 fun j hj =>
          (Filter.eventually_all_finset K).2 fun k hk => ae_pair μ (hJK j hj k hk) (s1.and hc1)
      filter_upwards [hall] with z hz
      have e' : (fun x => ∑ j ∈ J, ∑ k ∈ K, G ((Function.update z i x) i)
          ((Function.update z i x) j) ((Function.update z i x) k)) =
          fun x => ∑ j ∈ J, ∑ k ∈ K, G x (z j) (z k) := by
        funext x
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_self, Function.update_of_ne (hIJ i hi j hj).symm,
          Function.update_of_ne (hIK i hi k hk).symm]
      rw [e']
      have hint : ∀ j ∈ J, Integrable (fun x => ∑ k ∈ K, G x (z j) (z k)) μ := fun j hj =>
        integrable_finsetSum K fun k hk => (hz j hj k hk).1
      refine ⟨integrable_finsetSum J hint, ?_⟩
      rw [integral_finsetSum J hint]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [integral_finsetSum K fun k hk => (hz j hj k hk).1]
      exact Finset.sum_eq_zero fun k hk => (hz j hj k hk).2)
  calc ∫⁻ z, ‖colSum G c z‖ₑ ^ p ∂P
      = ∫⁻ z, ‖∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, G (z i) (z j) (z k)‖ₑ ^ p ∂P := rfl
    _ ≤ 2 ^ p * ∑ i ∈ I, ∫⁻ z, ‖∑ j ∈ J, ∑ k ∈ K, G (z i) (z j) (z k)‖ₑ ^ p ∂P := h
    _ ≤ 2 ^ p * ∑ i ∈ I, (2 ^ p * (J.card * Γ)) := by
        gcongr with i hi; exact lev2 i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
end

theorem mixed_color_last (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hG : CanonicalThree μ G)
    {Eg : ℝ≥0∞}
    (hrow : ∀ (i j : Fin N), i ≠ j → ∀ K : Finset (Fin N), i ∉ K → j ∉ K →
      eLpNorm (fun z => ∑ k ∈ K, G (z i) (z j) (z k)) (ENNReal.ofReal p)
        (Measure.pi fun _ : Fin N => μ) ≤ Eg) :
    eLpNorm (tripleStatistic (N := N) G) (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (432 * (N:ℝ) ^ (2/p-2)) * Eg := by
  simp only [show tripleStatistic (N := N) G = _ from funext (triple_as_filter (N := N) G)]
  obtain ⟨hGi, hc1, hc2, hc3⟩ := hG
  have hp0 : 0 < p := by linarith
  set T := (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
    (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2) with hT
  rcases lt_or_ge N 3 with hN | hN
  · have hT0 : T = ∅ := by
      ext r
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, h3⟩
      have := r.1.isLt; have := r.2.1.isLt; have := r.2.2.isLt
      rw [Ne, Fin.ext_iff] at h1 h2 h3
      omega
    rw [hT0]; simp
  set P := Measure.pi fun _ : Fin N => μ with hP
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := (N : ℝ) ^ (2 / p) with hX
  have hX0 : 0 ≤ X := by positivity
  set R : ℝ≥0∞ := 4 * ENNReal.ofReal X * Eg with hR
  -- one colouring
  have hRc : ∀ c : Fin N → Fin 3, eLpNorm (colSum G c) (ENNReal.ofReal p) P ≤ R := by
    intro c
    have hb := mixed_coloring_bound μ G hGi hc1 hc2 c p hp1 hp2 (Γ := Eg ^ p) (by
        intro i hi j hj
        have h := hrow i j (ne_of_cls (by decide) hi hj) (cls c 2)
          (fun hi' => ne_of_cls (by decide) hi hi' rfl)
          (fun hj' => ne_of_cls (by decide) hj hj' rfl)
        have hm : AEStronglyMeasurable (fun z => ∑ k ∈ cls c 2, G (z i) (z j) (z k)) P :=
          Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
            hGi.aestronglyMeasurable.comp_measurePreserving (measurePreserving_triple μ
              (ne_of_cls (by decide) hi hj) (ne_of_cls (by decide) hi hk) (ne_of_cls (by decide) hj hk))
        have h' := ENNReal.rpow_le_rpow h hp0.le
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top hm, hpE, one_div,
          ENNReal.rpow_inv_rpow hp0.ne'] at h'
        exact h')
    have hb' : ∫⁻ z, ‖colSum G c z‖ₑ ^ p ∂P ≤ R ^ p := by
      refine hb.trans ?_
      have h4 : (4 : ℝ≥0∞) ^ p = 2 ^ p * 2 ^ p := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        norm_num
      have hN2 : ENNReal.ofReal X ^ p = (N : ℝ≥0∞) * N := by
        rw [hX, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hp0.ne', Real.rpow_two,
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq]
      rw [hR, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, h4, hN2]
      calc
        _ ≤ 2 ^ p * ((N : ℝ≥0∞) * (2 ^ p * (N * Eg ^ p))) := by
            gcongr
            · exact (Finset.card_le_univ _).trans (by simp)
            · exact (Finset.card_le_univ _).trans (by simp)
        _ = _ := by ring
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
      (colSum_aesm μ G hGi c), hpE]
    calc (∫⁻ z, ‖colSum G c z‖ₑ ^ p ∂P) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hb' (by positivity)
      _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  -- decoupling identity
  set c1 : ℝ := (((N : ℝ) - 1) ^ 2)⁻¹ with hc1
  set c2 : ℝ := ((3 : ℝ) ^ (N - 3))⁻¹ with hc2
  have hN1' : (0 : ℝ) < N - 1 := by linarith
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  have hc20 : 0 < c2 := by positivity
  have hfun : (fun Z : Config d N => c1 * ∑ r ∈ T, G (Z r.1) (Z r.2.1) (Z r.2.2)) =
      c1 • (c2 • ∑ c : Fin N → Fin 3, colSum G c) := by
    funext Z
    have h := decouple3 (fun i j k => G (Z i) (Z j) (Z k))
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, colSum]
    rw [h, hc2, ← mul_assoc ((3 : ℝ) ^ (N - 3))⁻¹,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [hfun, eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal hc10.le,
    Real.enorm_eq_ofReal hc20.le]
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hsum : eLpNorm (∑ c : Fin N → Fin 3, colSum G c) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((3 : ℝ) ^ N) * R := by
    refine (eLpNorm_sum_le h1p).trans ?_
    refine (Finset.sum_le_sum fun c _ => hRc c).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_pow (by norm_num)]
    push_cast
    simp
  calc ENNReal.ofReal c1 * (ENNReal.ofReal c2 *
        eLpNorm (∑ c : Fin N → Fin 3, colSum G c) (ENNReal.ofReal p) P)
      ≤ ENNReal.ofReal c1 * (ENNReal.ofReal c2 * (ENNReal.ofReal ((3 : ℝ) ^ N) * R)) := by
        gcongr
    _ = ENNReal.ofReal (c1 * c2 * (3 : ℝ) ^ N * 4 * X) * Eg := by
        rw [hR, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
        rw [show ENNReal.ofReal c1 * (ENNReal.ofReal c2 * (ENNReal.ofReal ((3 : ℝ) ^ N) *
            (ENNReal.ofReal 4 * ENNReal.ofReal X * Eg))) =
            ENNReal.ofReal c1 * ENNReal.ofReal c2 * ENNReal.ofReal ((3 : ℝ) ^ N) *
              ENNReal.ofReal 4 * ENNReal.ofReal X * Eg by ring]
        rw [← ENNReal.ofReal_mul hc10.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (432 * (N : ℝ) ^ (2 / p - 2)) * Eg := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hN0 : (0 : ℝ) < N := by linarith
        have e3 : c2 * (3 : ℝ) ^ N = 27 := by
          rw [hc2, show N = (N - 3) + 3 by omega, pow_add]
          rw [show N - 3 + 3 - 3 = N - 3 by omega]
          field_simp
          norm_num
        have eX : (N : ℝ) ^ (2 / p - 2) = X / (N : ℝ) ^ 2 := by
          rw [Real.rpow_sub hN0, hX, Real.rpow_two]
        rw [eX]
        have hN1 : (0 : ℝ) < N - 1 := by linarith
        have hkey : c1 ≤ 4 / (N : ℝ) ^ 2 := by
          rw [hc1, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        calc c1 * c2 * (3 : ℝ) ^ N * 4 * X = c1 * (c2 * (3 : ℝ) ^ N) * 4 * X := by ring
          _ = c1 * 108 * X := by rw [e3]; ring
          _ ≤ 4 / (N : ℝ) ^ 2 * 108 * X := by gcongr
          _ = 432 * (X / (N : ℝ) ^ 2) := by ring


#print axioms mixed_color_last
end KineticRiesz.Pro.MainC
