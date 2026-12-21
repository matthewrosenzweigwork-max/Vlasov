module
public import KineticRiesz.Pro.MainCCanonRemSplit
public import KineticRiesz.Impl.LaneC.LemFieldderA2Color

/-! Pair version of LemStatsD2.fixed_coloring_bound, using the
two-colour identity LemFieldderA2Color.color_decouple. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {G : Phase d → Phase d → ℝ}

theorem two_color_power (hG : IsCentered μ μ G)
    (I J : Finset (Fin N)) (hIJ : ∀ i ∈ I, ∀ j ∈ J, i ≠ j)
    (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫⁻ z, ‖∑ i ∈ I, ∑ j ∈ J, G (z i) (z j)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤
      2 ^ p * (I.card * (2 ^ p * (J.card * ∫⁻ r, ‖G r.1 r.2‖ₑ ^ p ∂(μ.prod μ)))) := by
  set P := Measure.pi fun _ : Fin N => μ
  set Γ := ∫⁻ r, ‖G r.1 r.2‖ₑ ^ p ∂(μ.prod μ)
  have hterm_m : ∀ i ∈ I, ∀ j ∈ J,
      AEStronglyMeasurable (fun z : Config d N => G (z i) (z j)) P :=
    fun i hi j hj => hG.1.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_pair μ (hIJ i hi j hj))
  have hterm_l : ∀ i ∈ I, ∀ j ∈ J, ∫⁻ z, ‖G (z i) (z j)‖ₑ ^ p ∂P = Γ := by
    intro i hi j hj
    have hmp := measurePreserving_pair μ (hIJ i hi j hj)
    have := lintegral_map' (μ := P) (f := fun r : Phase d × Phase d => ‖G r.1 r.2‖ₑ ^ p)
      (g := fun z => (z i,z j))
      (by rw [hmp.map_eq]; exact hG.1.aestronglyMeasurable.aemeasurable.enorm.pow_const p)
      hmp.measurable.aemeasurable
    rw [hmp.map_eq] at this
    exact this.symm
  have lev2 : ∀ i ∈ I, ∫⁻ z, ‖∑ j ∈ J, G (z i) (z j)‖ₑ ^ p ∂P ≤ 2 ^ p * (J.card * Γ) := by
    intro i hi
    have h := cond_singlemoment (fun _ : Fin N => μ) J (fun j z => G (z i) (z j)) p hp1 hp2
      (fun j hj => hterm_m i hi j hj)
      (fun j hj z z' hzj hout => by
        have hiJ : i ∉ J := fun h => hIJ i hi i h rfl
        simp only [hzj, hout i hiJ])
      (fun j hj => by
        have hij := hIJ i hi j hj
        filter_upwards [(measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae
          (hG.1.prod_right_ae.and hG.2.1)] with z hz
        simp only [Function.update_self, Function.update_of_ne hij]
        exact hz)
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun j hj => hterm_l i hi j hj), Finset.sum_const, nsmul_eq_mul]
  have h := cond_singlemoment (fun _ : Fin N => μ) I
    (fun i z => ∑ j ∈ J, G (z i) (z j)) p hp1 hp2
    (fun i hi => Finset.aestronglyMeasurable_fun_sum J fun j hj => hterm_m i hi j hj)
    (fun i hi z z' hzi hout => by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjI : j ∉ I := fun h => hIJ j h j hj rfl
      simp only [hzi, hout j hjI])
    (fun i hi => by
      have hall : ∀ᵐ z ∂P, ∀ j ∈ J, Integrable (fun x => G x (z j)) μ ∧
          ∫ x, G x (z j) ∂μ = 0 :=
        (Filter.eventually_all_finset J).2 fun j _ =>
          (measurePreserving_eval (fun _ : Fin N => μ) j).quasiMeasurePreserving.ae
            (hG.1.prod_left_ae.and hG.2.2)
      filter_upwards [hall] with z hz
      have e' : (fun x => ∑ j ∈ J, G ((Function.update z i x) i) ((Function.update z i x) j))
          = fun x => ∑ j ∈ J, G x (z j) := by
        funext x
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_self, Function.update_of_ne (hIJ i hi j hj).symm]
      rw [e']
      refine ⟨integrable_finsetSum J fun j hj => (hz j hj).1, ?_⟩
      rw [integral_finsetSum J fun j hj => (hz j hj).1]
      exact Finset.sum_eq_zero fun j hj => (hz j hj).2)
  refine h.trans (mul_le_mul_right ?_ _)
  exact (Finset.sum_le_sum lev2).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem centered_pair_p (hN : 2 ≤ N) (hG : IsCentered μ μ G)
    (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (ustat (N := N) G) (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (32 * (N : ℝ) ^ (2 / p - 1)) *
        eLpNorm (Function.uncurry G) (ENNReal.ofReal p) (μ.prod μ) := by
  have hp0 : 0 < p := by linarith
  set P := Measure.pi fun _ : Fin N => μ with hP
  let I := fun (c : Fin N → Bool) (b : Bool) => Finset.univ.filter (fun i => c i = b)
  let F := fun (c : Fin N → Bool) (z : Config d N) =>
    ∑ i ∈ I c true, ∑ j ∈ I c false, G (z i) (z j)
  set g2 := Function.uncurry G
  set Eg := eLpNorm g2 (ENNReal.ofReal p) (μ.prod μ) with hEg
  set Γ := ∫⁻ r, ‖g2 r‖ₑ ^ p ∂(μ.prod μ) with hΓdef
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hΓ : Γ = Eg ^ p := by
    rw [hEg, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
      hG.1.aestronglyMeasurable, hpE, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := (N : ℝ) ^ (2 / p) with hX
  have hX0 : 0 ≤ X := by positivity
  set R : ℝ≥0∞ := 4 * ENNReal.ofReal X * Eg with hR
  have hRc : ∀ c : Fin N → Bool, eLpNorm (F c) (ENNReal.ofReal p) P ≤ R := by
    intro c
    have hIJ : ∀ i ∈ I c true, ∀ j ∈ I c false, i ≠ j := by
      rintro i hi j hj rfl
      have hai := (Finset.mem_filter.mp hi).2
      have haj := (Finset.mem_filter.mp hj).2
      simp [hai] at haj
    have hb := two_color_power hG _ _ hIJ p hp1 hp2
    have hb' : ∫⁻ z, ‖F c z‖ₑ ^ p ∂P ≤ R ^ p := by
      refine hb.trans ?_
      have h4 : (4 : ℝ≥0∞) ^ p = 2 ^ p * 2 ^ p := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        norm_num
      have hN2 : ENNReal.ofReal X ^ p = (N : ℝ≥0∞) * N := by
        rw [hX, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hp0.ne',
          Real.rpow_two, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,sq]
      rw [hR, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, h4,
        hN2, ← hΓ]
      change 2 ^ p * ((I c true).card * (2 ^ p * ((I c false).card * Γ))) ≤ _
      calc 2 ^ p * ((I c true).card * (2 ^ p * ((I c false).card * Γ)))
          ≤ 2 ^ p * ((N : ℝ≥0∞) * (2 ^ p * (N * Γ))) := by
            gcongr
            · exact (Finset.card_le_univ _).trans (by simp)
            · exact (Finset.card_le_univ _).trans (by simp)
        _ = 2 ^ p * 2 ^ p * (N * N) * Γ := by ring
    have hm : AEStronglyMeasurable (F c) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
      Finset.aestronglyMeasurable_fun_sum _ fun j hj =>
      hG.1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_pair μ (hIJ i hi j hj))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top hm,hpE]
    exact (ENNReal.rpow_le_rpow hb' (by positivity : 0 ≤ 1/p)).trans_eq (by
      rw [← ENNReal.rpow_mul,mul_one_div_cancel hp0.ne',ENNReal.rpow_one])
  set c1 : ℝ := ((N : ℝ) - 1)⁻¹ with hc1
  set c2 : ℝ := 4 / 2 ^ N with hc2
  have hN1' : (0 : ℝ) < N - 1 := by linarith
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  have hc20 : 0 < c2 := by positivity
  have hfun : ustat (N := N) G = c1 • (c2 • ∑ c : Fin N → Bool, F c) := by
    funext Z
    have h := color_decouple Finset.univ (fun i j => G (Z i) (Z j))
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, F, I]
    rw [ustat,Finset.sum_filter,Fintype.sum_prod_type]
    congr 1
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]; simp only [ne_comm]
  rw [hfun, eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal hc10.le,
    Real.enorm_eq_ofReal hc20.le]
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hsum : eLpNorm (∑ c : Fin N → Bool, F c) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((2 : ℝ) ^ N) * R := by
    refine (eLpNorm_sum_le h1p).trans ?_
    refine (Finset.sum_le_sum fun c _ => hRc c).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_pow (by norm_num)]
    push_cast
    simp
  calc ENNReal.ofReal c1 * (ENNReal.ofReal c2 *
        eLpNorm (∑ c : Fin N → Bool, F c) (ENNReal.ofReal p) P)
      ≤ ENNReal.ofReal c1 * (ENNReal.ofReal c2 * (ENNReal.ofReal ((2 : ℝ) ^ N) * R)) := by
        gcongr
    _ = ENNReal.ofReal (c1 * c2 * (2 : ℝ) ^ N * 4 * X) * Eg := by
        rw [hR, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
        rw [show ENNReal.ofReal c1 * (ENNReal.ofReal c2 * (ENNReal.ofReal ((2 : ℝ) ^ N) *
            (ENNReal.ofReal 4 * ENNReal.ofReal X * Eg))) =
            ENNReal.ofReal c1 * ENNReal.ofReal c2 * ENNReal.ofReal ((2 : ℝ) ^ N) *
              ENNReal.ofReal 4 * ENNReal.ofReal X * Eg by ring]
        rw [← ENNReal.ofReal_mul hc10.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (32 * (N : ℝ) ^ (2 / p - 1)) * Eg := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hN0 : (0 : ℝ) < N := by linarith
        have eX : (N : ℝ) ^ (2 / p - 1) = X / N := by
          rw [Real.rpow_sub hN0, hX, Real.rpow_one]
        rw [eX]
        have hkey : c1 ≤ 2 / (N : ℝ) := by
          rw [hc1, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        calc c1 * c2 * (2 : ℝ) ^ N * 4 * X = c1 * 16 * X := by rw [hc2]; field_simp; ring
          _ ≤ 2 / (N : ℝ) * 16 * X := by gcongr
          _ = 32 * (X / N) := by ring

#print axioms centered_pair_p
end KineticRiesz.Pro.MainC
