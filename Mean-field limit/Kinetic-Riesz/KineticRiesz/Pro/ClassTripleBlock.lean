module
public import KineticRiesz.Pro.ClassTripleBase

/-! TC-7, distinct labels. The argument of LemStatsD2 generalizes to different
coordinate laws and a different kernel on each triple. For p > 3/2 the full
force admits a conditional p moment, so no second-moment truncation is needed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable (μ : Fin N → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

variable (G : Fin N → Fin N → Fin N → E → E → E → ℝ)
def block (c : Fin N → Fin 3) (z : Fin N → E) : ℝ :=
  ∑ i ∈ cls c 0, ∑ j ∈ cls c 1, ∑ k ∈ cls c 2, G i j k (z i) (z j) (z k)
variable {p : ℝ} {Eg : ℝ≥0∞}
lemma block_aesm 
    (hG : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Term μ G p Eg i j k)
    (c : Fin N → Fin 3) :
    AEStronglyMeasurable (block G c) (Measure.pi μ) := by
  unfold block
  refine Finset.aestronglyMeasurable_fun_sum _ fun i hi => ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun k hk => ?_
  exact (hG i j k (ne_of_cls (by decide) hi hj) (ne_of_cls (by decide) hi hk) (ne_of_cls (by decide) hj hk)).1.aestronglyMeasurable.comp_measurePreserving (mp_triple μ
    (ne_of_cls (by decide) hi hj) (ne_of_cls (by decide) hi hk) (ne_of_cls (by decide) hj hk))

/-- Three conditional applications of eq:singlemoment (l.830-836). -/
theorem fixed_coloring_bound
    
    (hG : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Term μ G p Eg i j k)
    (c : Fin N → Fin 3) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫⁻ z, ‖block G c z‖ₑ ^ p ∂(Measure.pi μ) ≤
      2 ^ p * ((cls c 0).card * (2 ^ p * ((cls c 1).card * (2 ^ p * ((cls c 2).card *
        Eg ^ p))))) := by
  have hp0 : 0 < p := by linarith
  set P := Measure.pi μ with hP
  set I := cls c 0 with hI
  set J := cls c 1 with hJ
  set K := cls c 2 with hK
  set Γ := Eg ^ p with hΓ
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, i ≠ j := fun i hi j hj => ne_of_cls (by decide) hi hj
  have hIK : ∀ i ∈ I, ∀ k ∈ K, i ≠ k := fun i hi k hk => ne_of_cls (by decide) hi hk
  have hJK : ∀ j ∈ J, ∀ k ∈ K, j ≠ k := fun j hj k hk => ne_of_cls (by decide) hj hk
  have hallG := fun i hi j hj k hk => hG i j k (hIJ i hi j hj) (hIK i hi k hk) (hJK j hj k hk)
  have hterm_m : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K,
      AEStronglyMeasurable (fun z : Fin N → E => G i j k (z i) (z j) (z k)) P :=
    fun i hi j hj k hk => (hallG i hi j hj k hk).1.aestronglyMeasurable.comp_measurePreserving
      (mp_triple μ (hIJ i hi j hj) (hIK i hi k hk) (hJK j hj k hk))
  have hterm_l : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K, ∫⁻ z, ‖G i j k (z i) (z j) (z k)‖ₑ ^ p ∂P ≤ Γ := by
    intro i hi j hj k hk
    obtain ⟨hGi,-,-,-,hle⟩ := hallG i hi j hj k hk
    have hmp := mp_triple μ (hIJ i hi j hj) (hIK i hi k hk) (hJK j hj k hk)
    have := lintegral_map' (μ := P) (f := fun r : E × E × E => ‖G i j k r.1 r.2.1 r.2.2‖ₑ ^ p)
      (g := fun z => (z i, (z j, z k)))
      (by rw [hmp.map_eq]; exact hGi.aestronglyMeasurable.aemeasurable.enorm.pow_const p)
      hmp.measurable.aemeasurable
    rw [hmp.map_eq] at this
    rw [← this]
    have hh := ENNReal.rpow_le_rpow hle hp0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hGi.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, one_div,
      ENNReal.rpow_inv_rpow hp0.ne'] at hh
    exact hh
  -- level 3: the class `K`
  have lev3 : ∀ i ∈ I, ∀ j ∈ J,
      ∫⁻ z, ‖∑ k ∈ K, G i j k (z i) (z j) (z k)‖ₑ ^ p ∂P ≤ 2 ^ p * (K.card * Γ) := by
    intro i hi j hj
    have h := cond_singlemoment μ K (fun k z => G i j k (z i) (z j) (z k)) p hp1 hp2
      (fun k hk => hterm_m i hi j hj k hk)
      (fun k hk z z' hzk hout => by
        have hiK : i ∉ K := fun h => hIK i hi i h rfl
        have hjK : j ∉ K := fun h => hJK j hj j h rfl
        simp only [hzk, hout i hiK, hout j hjK])
      (fun k hk => by
        have hik := hIK i hi k hk
        have hjk := hJK j hj k hk
        filter_upwards [ae_two μ (hIJ i hi j hj) (((sections (μ i) (μ j) (μ k) (G i j k) (hallG i hi j hj k hk).1).2.2).and (hallG i hi j hj k hk).2.2.2.1)] with z hz
        simp only [Function.update_self, Function.update_of_ne hik, Function.update_of_ne hjk]
        exact hz)
    refine h.trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact mul_le_mul_right (Finset.sum_le_sum fun k hk => hterm_l i hi j hj k hk) _
  -- level 2: the class `J`
  have lev2 : ∀ i ∈ I, ∫⁻ z, ‖∑ j ∈ J, ∑ k ∈ K, G i j k (z i) (z j) (z k)‖ₑ ^ p ∂P ≤
      2 ^ p * (J.card * (2 ^ p * (K.card * Γ))) := by
    intro i hi
    have h := cond_singlemoment μ J
      (fun j z => ∑ k ∈ K, G i j k (z i) (z j) (z k)) p hp1 hp2
      (fun j hj => Finset.aestronglyMeasurable_fun_sum K fun k hk => hterm_m i hi j hj k hk)
      (fun j hj z z' hzj hout => by
        have hiJ : i ∉ J := fun h => hIJ i hi i h rfl
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkJ : k ∉ J := fun h => hJK k h k hk rfl
        simp only [hzj, hout i hiJ, hout k hkJ])
      (fun j hj => by
        have hij := hIJ i hi j hj
        have hall : ∀ᵐ z ∂P, ∀ k ∈ K, Integrable (fun y => G i j k (z i) y (z k)) (μ j) ∧
            ∫ y, G i j k (z i) y (z k) ∂μ j = 0 :=
          (Filter.eventually_all_finset K).2 fun k hk => ae_two μ (hIK i hi k hk) (((sections (μ i) (μ j) (μ k) (G i j k) (hallG i hi j hj k hk).1).2.1).and (hallG i hi j hj k hk).2.2.1)
        filter_upwards [hall] with z hz
        have e' : (fun x => ∑ k ∈ K, G i j k ((Function.update z j x) i) ((Function.update z j x) j)
            ((Function.update z j x) k)) = fun x => ∑ k ∈ K, G i j k (z i) x (z k) := by
          funext x
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Function.update_of_ne hij, Function.update_self,
            Function.update_of_ne (hJK j hj k hk).symm]
        rw [e']
        refine ⟨integrable_finsetSum K fun k hk => (hz k hk).1, ?_⟩
        rw [integral_finsetSum K fun k hk => (hz k hk).1]
        exact Finset.sum_eq_zero fun k hk => (hz k hk).2)
    calc ∫⁻ z, ‖∑ j ∈ J, ∑ k ∈ K, G i j k (z i) (z j) (z k)‖ₑ ^ p ∂P
        ≤ 2 ^ p * ∑ j ∈ J, ∫⁻ z, ‖∑ k ∈ K, G i j k (z i) (z j) (z k)‖ₑ ^ p ∂P := h
      _ ≤ 2 ^ p * ∑ j ∈ J, (2 ^ p * (K.card * Γ)) := by
          gcongr with j hj; exact lev3 i hi j hj
      _ = 2 ^ p * (J.card * (2 ^ p * (K.card * Γ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- level 1: the class `I`
  have h := cond_singlemoment μ I
    (fun i z => ∑ j ∈ J, ∑ k ∈ K, G i j k (z i) (z j) (z k)) p hp1 hp2
    (fun i hi => Finset.aestronglyMeasurable_fun_sum J fun j hj =>
      Finset.aestronglyMeasurable_fun_sum K fun k hk => hterm_m i hi j hj k hk)
    (fun i hi z z' hzi hout => by
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      have hjI : j ∉ I := fun h => hIJ j h j hj rfl
      have hkI : k ∉ I := fun h => hIK k h k hk rfl
      simp only [hzi, hout j hjI, hout k hkI])
    (fun i hi => by
      have hall : ∀ᵐ z ∂P, ∀ j ∈ J, ∀ k ∈ K, Integrable (fun x => G i j k x (z j) (z k)) (μ i) ∧
          ∫ x, G i j k x (z j) (z k) ∂μ i = 0 :=
        (Filter.eventually_all_finset J).2 fun j hj =>
          (Filter.eventually_all_finset K).2 fun k hk => ae_two μ (hJK j hj k hk) (((sections (μ i) (μ j) (μ k) (G i j k) (hallG i hi j hj k hk).1).1).and (hallG i hi j hj k hk).2.1)
      filter_upwards [hall] with z hz
      have e' : (fun x => ∑ j ∈ J, ∑ k ∈ K, G i j k ((Function.update z i x) i)
          ((Function.update z i x) j) ((Function.update z i x) k)) =
          fun x => ∑ j ∈ J, ∑ k ∈ K, G i j k x (z j) (z k) := by
        funext x
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_self, Function.update_of_ne (hIJ i hi j hj).symm,
          Function.update_of_ne (hIK i hi k hk).symm]
      rw [e']
      have hint : ∀ j ∈ J, Integrable (fun x => ∑ k ∈ K, G i j k x (z j) (z k)) (μ i) := fun j hj =>
        integrable_finsetSum K fun k hk => (hz j hj k hk).1
      refine ⟨integrable_finsetSum J hint, ?_⟩
      rw [integral_finsetSum J hint]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [integral_finsetSum K fun k hk => (hz j hj k hk).1]
      exact Finset.sum_eq_zero fun k hk => (hz j hj k hk).2)
  calc ∫⁻ z, ‖block G c z‖ₑ ^ p ∂P
      = ∫⁻ z, ‖∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, G i j k (z i) (z j) (z k)‖ₑ ^ p ∂P := rfl
    _ ≤ 2 ^ p * ∑ i ∈ I, ∫⁻ z, ‖∑ j ∈ J, ∑ k ∈ K, G i j k (z i) (z j) (z k)‖ₑ ^ p ∂P := h
    _ ≤ 2 ^ p * ∑ i ∈ I, (2 ^ p * (J.card * (2 ^ p * (K.card * Γ)))) := by
        gcongr with i hi; exact lev2 i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]


end KineticRiesz.Pro.Class.Triple
