module

public import KineticRiesz.Impl.LaneB.LemStatsD1

/-!
# lem:stats, clause (d) (eq:triple), node S-d (part 2) (lane B)

Source l.783-786, proof l.829-836. Colour the indices by `c : Fin N → Fin 3`; every ordered triple of
distinct indices lies in `I × J × K` for exactly `3^{N-3}` colourings (`count_colorings`,
`decouple3`). For a fixed colouring, `cond_singlemoment` is applied three times (conditionally on
the other two classes), giving `E|∑_{I×J×K} G|^p ≤ 2^{3p} |I||J||K| ‖G‖_p^p`
(`fixed_coloring_bound`). Averaging and the factor `(N-1)^{-2} ≤ 4N^{-2}` give `C = 864`.
Consumed by: lem:stats clause (d) only.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.LemStats

section triple

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

lemma measurePreserving_triple {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    MeasurePreserving (fun z : Fin N → E => (z i, (z j, z k))) (Measure.pi fun _ : Fin N => μ)
      (μ.prod (μ.prod μ)) := by
  have hind := (iIndepFun_coord μ (N := N)).indepFun_prodMk (fun l => measurable_pi_apply l)
    j k i hij.symm hik.symm
  have hm1 : Measurable (fun z : Fin N → E => (z j, z k)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable
    (measurable_pi_apply i).aemeasurable).1 hind
  have e1 : Measure.map (fun z : Fin N → E => (z j, z k)) (Measure.pi fun _ : Fin N => μ) =
      μ.prod μ := (measurePreserving_pair μ hjk).map_eq
  have e2 : Measure.map (fun z : Fin N → E => z i) (Measure.pi fun _ : Fin N => μ) = μ :=
    (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
  rw [e1, e2] at hmap
  have hmp1 : MeasurePreserving (fun z : Fin N → E => ((z j, z k), z i))
      (Measure.pi fun _ : Fin N => μ) ((μ.prod μ).prod μ) :=
    ⟨hm1.prodMk (measurable_pi_apply i), hmap⟩
  exact Measure.measurePreserving_swap.comp hmp1

lemma ae_pair {j k : Fin N} (hjk : j ≠ k) {Q : E × E → Prop} (h : ∀ᵐ q ∂(μ.prod μ), Q q) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin N => μ), Q (z j, z k) := by
  have hmp := measurePreserving_pair μ hjk (N := N)
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h

variable (G : E → E → E → ℝ)

lemma G_sections (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ))) :
    (∀ᵐ q ∂(μ.prod μ), Integrable (fun x => G x q.1 q.2) μ) ∧
    (∀ᵐ q ∂(μ.prod μ), Integrable (fun y => G q.1 y q.2) μ) ∧
    (∀ᵐ q ∂(μ.prod μ), Integrable (fun z => G q.1 q.2 z) μ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmp : MeasurePreserving (Prod.swap : (E × E) × E → E × (E × E)) ((μ.prod μ).prod μ)
        (μ.prod (μ.prod μ)) := Measure.measurePreserving_swap
    exact (hmp.integrable_comp_of_integrable hG).prod_right_ae
  · have hmp : MeasurePreserving (fun w : (E × E) × E => (w.1.1, (w.2, w.1.2)))
        ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) := by
      have h1 := ((MeasurePreserving.id μ).prod
        (Measure.measurePreserving_swap (μ := μ) (ν := μ))).comp (measurePreserving_prodAssoc μ μ μ)
      convert h1 using 1
      funext w; rfl
    exact (hmp.integrable_comp_of_integrable hG).prod_right_ae
  · have hmp : MeasurePreserving (fun w : (E × E) × E => (w.1.1, (w.1.2, w.2)))
        ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) := by
      convert measurePreserving_prodAssoc μ μ μ using 1
      funext w; rfl
    exact (hmp.integrable_comp_of_integrable hG).prod_right_ae

/-- The colour classes. -/
@[expose] def cls (c : Fin N → Fin 3) (t : Fin 3) : Finset (Fin N) :=
  Finset.univ.filter fun l => c l = t

lemma ne_of_cls {c : Fin N → Fin 3} {t s : Fin 3} (hts : t ≠ s) {i j : Fin N}
    (hi : i ∈ cls c t) (hj : j ∈ cls c s) : i ≠ j := by
  rintro rfl
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact hts (hi.symm.trans hj)

/-- The decoupled sum for a colouring. -/
@[expose] noncomputable def colSum (c : Fin N → Fin 3) (z : Fin N → E) : ℝ :=
  ∑ i ∈ cls c 0, ∑ j ∈ cls c 1, ∑ k ∈ cls c 2, G (z i) (z j) (z k)

lemma colSum_aesm (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (c : Fin N → Fin 3) :
    AEStronglyMeasurable (colSum G c) (Measure.pi fun _ : Fin N => μ) := by
  unfold colSum
  refine Finset.aestronglyMeasurable_fun_sum _ fun i hi => ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun k hk => ?_
  exact hG.aestronglyMeasurable.comp_measurePreserving (measurePreserving_triple μ
    (ne_of_cls (by decide) hi hj) (ne_of_cls (by decide) hi hk) (ne_of_cls (by decide) hj hk))

/-- Three conditional applications of eq:singlemoment (l.830-836). -/
theorem fixed_coloring_bound
    (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (hc1 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G z q.1 q.2 ∂μ = 0)
    (hc2 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0)
    (hc3 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0)
    (c : Fin N → Fin 3) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫⁻ z, ‖colSum G c z‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤
      2 ^ p * ((cls c 0).card * (2 ^ p * ((cls c 1).card * (2 ^ p * ((cls c 2).card *
        ∫⁻ r, ‖G r.1 r.2.1 r.2.2‖ₑ ^ p ∂(μ.prod (μ.prod μ))))))) := by
  obtain ⟨s1, s2, s3⟩ := G_sections μ G hG
  set P := Measure.pi fun _ : Fin N => μ with hP
  set I := cls c 0 with hI
  set J := cls c 1 with hJ
  set K := cls c 2 with hK
  set Γ := ∫⁻ r, ‖G r.1 r.2.1 r.2.2‖ₑ ^ p ∂(μ.prod (μ.prod μ)) with hΓ
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, i ≠ j := fun i hi j hj => ne_of_cls (by decide) hi hj
  have hIK : ∀ i ∈ I, ∀ k ∈ K, i ≠ k := fun i hi k hk => ne_of_cls (by decide) hi hk
  have hJK : ∀ j ∈ J, ∀ k ∈ K, j ≠ k := fun j hj k hk => ne_of_cls (by decide) hj hk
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
    _ ≤ 2 ^ p * ∑ i ∈ I, (2 ^ p * (J.card * (2 ^ p * (K.card * Γ)))) := by
        gcongr with i hi; exact lev2 i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end triple

lemma count_colorings {N : ℕ} (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ c : Fin N → Fin 3, (if c i = 0 ∧ c j = 1 ∧ c k = 2 then (1 : ℝ) else 0) = 3 ^ (N - 3) := by
  classical
  set g : Fin N → Fin 3 → ℝ := fun l t =>
    if l = i then (if t = 0 then 1 else 0) else if l = j then (if t = 1 then 1 else 0)
    else if l = k then (if t = 2 then 1 else 0) else 1 with hg
  have hpt : ∀ c : Fin N → Fin 3, (if c i = 0 ∧ c j = 1 ∧ c k = 2 then (1 : ℝ) else 0) =
      ∏ l, g l (c l) := by
    intro c
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      ← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) _
        (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩⟩)]
    rw [Finset.prod_eq_one fun l hl => by
      have h1 : l ≠ k := (Finset.mem_erase.1 hl).1
      have h2 : l ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      have h3 : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).2).1
      simp [hg, h1, h2, h3]]
    by_cases h0 : c i = 0 <;> by_cases h1 : c j = 1 <;> by_cases h2 : c k = 2 <;>
      simp [hg, hij.symm, hik.symm, hjk.symm, h0, h1, h2]
  simp_rw [hpt]
  rw [← Fintype.prod_sum g]
  have hs : ∀ l, ∑ t : Fin 3, g l t = if l = i ∨ l = j ∨ l = k then 1 else 3 := by
    intro l
    by_cases h1 : l = i
    · subst h1; simp [hg, Fin.sum_univ_three]
    · by_cases h2 : l = j
      · subst h2; simp [hg, h1, Fin.sum_univ_three]
      · by_cases h3 : l = k
        · subst h3; simp [hg, h1, h2, Fin.sum_univ_three]
        · simp [hg, h1, h2, h3, Fin.sum_univ_three]
  simp_rw [hs]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have : Finset.univ.filter (fun l : Fin N => ¬(l = i ∨ l = j ∨ l = k)) =
      Finset.univ \ {i, j, k} := by
    ext l; simp
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]

lemma decouple3 {N : ℕ} (F : Fin N → Fin N → Fin N → ℝ) :
    ∑ c : Fin N → Fin 3, ∑ i ∈ cls c 0, ∑ j ∈ cls c 1, ∑ k ∈ cls c 2, F i j k =
      3 ^ (N - 3) * ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
        (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2), F r.1 r.2.1 r.2.2 := by
  classical
  have hin : ∀ c : Fin N → Fin 3,
      ∑ i ∈ cls c 0, ∑ j ∈ cls c 1, ∑ k ∈ cls c 2, F i j k =
        ∑ i, ∑ j, ∑ k, (if c i = 0 ∧ c j = 1 ∧ c k = 2 then F i j k else 0) := by
    intro c
    simp only [cls, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : c i = 0
    · rw [if_pos h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : c j = 1
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h2 : c k = 2 <;> simp [h0, h1, h2]
      · rw [if_neg h1]; symm; exact Finset.sum_eq_zero fun k _ => by simp [h1]
    · rw [if_neg h0]; symm
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [h0]
  simp_rw [hin]
  calc ∑ c : Fin N → Fin 3, ∑ i, ∑ j, ∑ k,
        (if c i = 0 ∧ c j = 1 ∧ c k = 2 then F i j k else 0)
      = ∑ i, ∑ j, ∑ k, ∑ c : Fin N → Fin 3,
          (if c i = 0 ∧ c j = 1 ∧ c k = 2 then F i j k else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then 3 ^ (N - 3) * F i j k else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        by_cases hd : i ≠ j ∧ j ≠ k ∧ i ≠ k
        · rw [if_pos hd]
          have e : ∀ c : Fin N → Fin 3,
              (if c i = 0 ∧ c j = 1 ∧ c k = 2 then F i j k else 0) =
                F i j k * (if c i = 0 ∧ c j = 1 ∧ c k = 2 then (1 : ℝ) else 0) := by
            intro c; split_ifs <;> simp
          simp_rw [e]
          rw [← Finset.mul_sum, count_colorings i j k hd.1 hd.2.2 hd.2.1, mul_comm]
        · rw [if_neg hd]
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [if_neg]
          rintro ⟨h0, h1, h2⟩
          apply hd
          refine ⟨?_, ?_, ?_⟩
          · rintro rfl; rw [h0] at h1; exact absurd h1 (by decide)
          · rintro rfl; rw [h1] at h2; exact absurd h2 (by decide)
          · rintro rfl; rw [h0] at h2; exact absurd h2 (by decide)
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]

/-- **lem:stats (d)** (eq:triple). -/
theorem lem_stats_d {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (G : Phase d → Phase d → Phase d → ℝ) (p : ℝ),
      (Integrable (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G z q.1 q.2 ∂μ = 0) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0) ∧
        ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0) →
      1 ≤ p → p ≤ 2 →
      eLpNorm (fun Z : Config d N => (((N : ℝ) - 1) ^ 2)⁻¹ *
          ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
            (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2), G (Z r.1) (Z r.2.1) (Z r.2.2))
          (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / p - 2)) *
          eLpNorm (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (ENNReal.ofReal p)
            (μ.prod (μ.prod μ)) := by
  refine ⟨864, by norm_num, ?_⟩
  intro N μ _ G p hG hp1 hp2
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
  set g3 : Phase d × Phase d × Phase d → ℝ := fun r => G r.1 r.2.1 r.2.2 with hg3
  set Eg := eLpNorm g3 (ENNReal.ofReal p) (μ.prod (μ.prod μ)) with hEg
  set Γ := ∫⁻ r, ‖g3 r‖ₑ ^ p ∂(μ.prod (μ.prod μ)) with hΓdef
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hΓ : Γ = Eg ^ p := by
    rw [hEg, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
      hGi.aestronglyMeasurable, hpE, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := (N : ℝ) ^ (3 / p) with hX
  have hX0 : 0 ≤ X := by positivity
  set R : ℝ≥0∞ := 8 * ENNReal.ofReal X * Eg with hR
  -- one colouring
  have hRc : ∀ c : Fin N → Fin 3, eLpNorm (colSum G c) (ENNReal.ofReal p) P ≤ R := by
    intro c
    have hb := fixed_coloring_bound μ G hGi hc1 hc2 hc3 c p hp1 hp2
    have hcard : ∀ t, ((cls c t).card : ℝ≥0∞) ≤ N := fun t => by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have hb' : ∫⁻ z, ‖colSum G c z‖ₑ ^ p ∂P ≤ R ^ p := by
      refine hb.trans ?_
      have h8 : (8 : ℝ≥0∞) ^ p = 2 ^ p * (2 ^ p * 2 ^ p) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        norm_num
      have hN3 : ENNReal.ofReal X ^ p = (N : ℝ≥0∞) * (N * N) := by
        rw [hX, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hp0.ne',
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        ring
      rw [hR, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, h8,
        hN3, ← hΓ]
      calc 2 ^ p * ((cls c 0).card * (2 ^ p * ((cls c 1).card * (2 ^ p * ((cls c 2).card *
            ∫⁻ r, ‖G r.1 r.2.1 r.2.2‖ₑ ^ p ∂(μ.prod (μ.prod μ)))))))
          ≤ 2 ^ p * ((N : ℝ≥0∞) * (2 ^ p * (N * (2 ^ p * (N * Γ))))) := by
            gcongr
            · exact (Finset.card_le_univ _).trans (by simp)
            · exact (Finset.card_le_univ _).trans (by simp)
            · exact (Finset.card_le_univ _).trans (by simp)
        _ = 2 ^ p * (2 ^ p * 2 ^ p) * (N * (N * N)) * Γ := by ring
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
    _ = ENNReal.ofReal (c1 * c2 * (3 : ℝ) ^ N * 8 * X) * Eg := by
        rw [hR, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
        rw [show ENNReal.ofReal c1 * (ENNReal.ofReal c2 * (ENNReal.ofReal ((3 : ℝ) ^ N) *
            (ENNReal.ofReal 8 * ENNReal.ofReal X * Eg))) =
            ENNReal.ofReal c1 * ENNReal.ofReal c2 * ENNReal.ofReal ((3 : ℝ) ^ N) *
              ENNReal.ofReal 8 * ENNReal.ofReal X * Eg by ring]
        rw [← ENNReal.ofReal_mul hc10.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (864 * (N : ℝ) ^ (3 / p - 2)) * Eg := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hN0 : (0 : ℝ) < N := by linarith
        have e3 : c2 * (3 : ℝ) ^ N = 27 := by
          rw [hc2, show N = (N - 3) + 3 by omega, pow_add]
          rw [show N - 3 + 3 - 3 = N - 3 by omega]
          field_simp
          norm_num
        have eX : (N : ℝ) ^ (3 / p - 2) = X / (N : ℝ) ^ 2 := by
          rw [Real.rpow_sub hN0, hX, Real.rpow_two]
        rw [eX]
        have hN1 : (0 : ℝ) < N - 1 := by linarith
        have hkey : c1 ≤ 4 / (N : ℝ) ^ 2 := by
          rw [hc1, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        calc c1 * c2 * (3 : ℝ) ^ N * 8 * X = c1 * (c2 * (3 : ℝ) ^ N) * 8 * X := by ring
          _ = c1 * 216 * X := by rw [e3]; ring
          _ ≤ 4 / (N : ℝ) ^ 2 * 216 * X := by gcongr
          _ = 864 * (X / (N : ℝ) ^ 2) := by ring

end KineticRiesz.Impl.LaneB.LemStats
