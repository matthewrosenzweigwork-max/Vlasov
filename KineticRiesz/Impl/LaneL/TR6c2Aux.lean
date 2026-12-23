module

public import KineticRiesz.Impl.LaneL.TR6c2Matching
public import KineticRiesz.Impl.LaneL.TR6c2PairMerge
public import KineticRiesz.Impl.LaneL.TR6c2MergeInv
public import KineticRiesz.Impl.LaneL.TR6c2Restrict

/-!
# th:round, node TR6c2 (Lane L): tr6c2_aux (induction on r) and tr6c2_bound.
Imports the staged TR6c2Matching and the three impl modules TR6c2PairMerge, TR6c2MergeInv, TR6c2Restrict (each gated on its own bytes).
Body: identical to the aux section of probes/trm3/I05_TR6c2AuxCombined.lean (gate rc=0 there, dependency check in I06).
Gate on own bytes pending staging of the three impl modules.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneL.Round

open MeasureTheory Function Finset
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

section Aux

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [SigmaFinite P]
variable {ι : Type*} [LinearOrder ι]

theorem mem_matchings_iff [Fintype ι] {U : Finset ι} {τ : ι → ι} :
    τ ∈ matchings U ↔ IsMatchOn U τ := by
  simp [matchings]

theorem fm_erase2 {U : Finset ι} {σ : ι → ι} (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i)
    {a : ι} (ha : a ∈ U) :
    ∀ i ∈ (U.erase a).erase (σ a), σ i ∈ (U.erase a).erase (σ a) ∧ σ i ≠ i ∧ σ (σ i) = i := by
  intro i hi
  have hi' := Finset.mem_erase.mp hi
  have hi'' := Finset.mem_erase.mp hi'.2
  obtain ⟨hsU, hne, hss⟩ := hσ i hi''.2
  have hsa' : σ (σ a) = a := (hσ a ha).2.2
  refine ⟨?_, hne, hss⟩
  rw [Finset.mem_erase, Finset.mem_erase]
  refine ⟨?_, ?_, hsU⟩
  · intro h
    exact hi''.1 (hss.symm.trans (by rw [h, hsa']))
  · intro h
    exact hi'.1 (hss.symm.trans (by rw [h]))

theorem tr6c2_aux [Fintype ι] (k : α → α → ℝ≥0∞) (hk : Measurable (uncurry k))
    (hsym : ∀ x y, k x y = k y x) (m M : ℝ≥0∞) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) :
    ∀ (r : ℕ) (U : Finset ι), U.card = 2 * r → ∀ (σ : ι → ι),
      (∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) →
      ∀ (O : ι → α → α → ℝ≥0∞) (ℓ : ι → ℕ), (∀ i, Measurable (uncurry (O i))) →
      (∀ i ∈ U, ℓ (σ i) = ℓ i) → (∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x) →
      (∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i) →
      (∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i) →
      (∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M) →
      ∀ y, ∑ τ ∈ matchings U, pairInt P k U σ O τ y ≤
        m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) * ∏ j ∈ Finset.range r, (M + 2 * j) := by
  intro r
  induction r with
  | zero =>
    intro U hU σ _ O ℓ _ _ _ _ _ _ y
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by simpa using hU)
    subst hU0
    have hsub : matchings (∅ : Finset ι) ⊆ {id} := by
      intro τ hτ
      rw [Finset.mem_singleton]
      funext i
      exact (mem_matchings_iff.mp hτ).2 i (by simp)
    have hpi : ∀ τ : ι → ι, pairInt P k (∅ : Finset ι) σ O τ y = 1 := fun τ => by
      simp [pairInt, edgeProd]
    have h1 : ∑ τ ∈ matchings (∅ : Finset ι), pairInt P k ∅ σ O τ y ≤ 1 := by
      calc ∑ τ ∈ matchings (∅ : Finset ι), pairInt P k ∅ σ O τ y
          ≤ ∑ τ ∈ ({id} : Finset (ι → ι)), pairInt P k ∅ σ O τ y :=
            Finset.sum_le_sum_of_subset hsub
        _ = 1 := by simp [hpi]
    simpa using h1
  | succ r ih =>
    intro U hU σ hσ O ℓ hO hℓ hcons hrowU hcolU hHSU y
    have hne : U.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨a, ha, hmin⟩ : ∃ a ∈ U, ∀ i ∈ U, a ≤ i :=
      ⟨U.min' hne, Finset.min'_mem U hne, fun i hi => Finset.min'_le U i hi⟩
    have hsaU : σ a ∈ U := (hσ a ha).1
    have hsa_ne : σ a ≠ a := (hσ a ha).2.1
    have hsa_mem : σ a ∈ U.erase a := Finset.mem_erase.mpr ⟨hsa_ne, hsaU⟩
    have hlt : a < σ a := lt_of_le_of_ne (hmin (σ a) hsaU) (Ne.symm hsa_ne)
    have hcard1 : ((U.erase a).erase (σ a)).card = 2 * r := by
      rw [Finset.card_erase_of_mem hsa_mem, Finset.card_erase_of_mem ha]; omega
    have memU : ∀ i ∈ (U.erase a).erase (σ a), i ∈ U := fun i hi =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hne2 : ∀ i ∈ (U.erase a).erase (σ a), i ≠ a ∧ i ≠ σ a := fun i hi =>
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩
    have hmaps : ∀ τ ∈ matchings U, τ a ∈ U.erase a := by
      intro τ hτ
      obtain ⟨h1, _⟩ := mem_matchings_iff.mp hτ
      obtain ⟨hτU, hτne, _⟩ := h1 a ha
      exact Finset.mem_erase.mpr ⟨hτne, hτU⟩
    have hdecomp : ∑ τ ∈ matchings U, pairInt P k U σ O τ y =
        ∑ c ∈ U.erase a, ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y :=
      (Finset.sum_fiberwise_of_maps_to (g := fun τ : ι → ι => τ a) (t := U.erase a) hmaps
        (fun τ => pairInt P k U σ O τ y)).symm
    have hsplit : ∑ c ∈ U.erase a, ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y =
        (∑ τ ∈ (matchings U).filter (fun τ => τ a = σ a), pairInt P k U σ O τ y) +
          ∑ c ∈ (U.erase a).erase (σ a), ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y :=
      (Finset.add_sum_erase (U.erase a)
        (fun c => ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y) hsa_mem).symm
    have hS : ∑ i ∈ U.filter (fun i => i < σ i), ℓ i =
        ℓ a + ∑ i ∈ ((U.erase a).erase (σ a)).filter (fun i => i < σ i), ℓ i :=
      edgeSum_split_any hσ hℓ ha
    have hC : (∫⁻ x, ∫⁻ z, O a x z * k x z ∂P ∂P) ≤ m ^ ℓ a * M := by
      apply ennreal_le_of_sq_le
      have h2 : (m ^ ℓ a * M) ^ 2 = m ^ (2 * ℓ a) * M * M := by
        rw [mul_pow, ← pow_mul, mul_comm (ℓ a) 2]; ring
      calc (∫⁻ x, ∫⁻ z, O a x z * k x z ∂P ∂P) ^ 2
          ≤ (∫⁻ x, ∫⁻ z, O a x z ^ 2 ∂P ∂P) * ∫⁻ x, ∫⁻ z, k x z ^ 2 ∂P ∂P :=
            sq_close_le P (hO a) hk
        _ ≤ (m ^ (2 * ℓ a) * M) * M := mul_le_mul' (hHSU a ha) hHS
        _ = (m ^ ℓ a * M) ^ 2 := h2.symm
    have hfib_clo : ∑ τ ∈ (matchings U).filter (fun τ => τ a = σ a),
          pairInt P k ((U.erase a).erase (σ a)) σ O τ y ≤
        ∑ τ ∈ matchings ((U.erase a).erase (σ a)), pairInt P k ((U.erase a).erase (σ a)) σ O τ y := by
      apply sum_fiber_le (g := rst a (σ a))
      · intro τ hτ τ' hτ' h
        obtain ⟨hτm, hτa⟩ := Finset.mem_filter.mp hτ
        obtain ⟨hτm', hτa'⟩ := Finset.mem_filter.mp hτ'
        exact rst_eq_imp (mem_matchings_iff.mp hτm) (mem_matchings_iff.mp hτm') ha hτa hτa' h
      · intro τ hτ
        obtain ⟨hτm, hτa⟩ := Finset.mem_filter.mp hτ
        have hr := rst_isMatchOn (mem_matchings_iff.mp hτm) ha
        rw [hτa] at hr
        exact mem_matchings_iff.mpr hr
      · intro τ _
        have hcg : pairInt P k ((U.erase a).erase (σ a)) σ O (rst a (σ a) τ) y =
            pairInt P k ((U.erase a).erase (σ a)) σ O τ y :=
          pairInt_congr P (U := (U.erase a).erase (σ a)) (σ := σ) (σ' := σ) (O := O) (O' := O)
            (τ := τ) (τ' := rst a (σ a) τ) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun i hi => rst_apply (hne2 i hi).1 (hne2 i hi).2) y
        exact hcg.symm
    have hclo : ∑ τ ∈ (matchings U).filter (fun τ => τ a = σ a), pairInt P k U σ O τ y ≤
        (m ^ ℓ a * M) * (m ^ ((∑ i ∈ ((U.erase a).erase (σ a)).filter (fun i => i < σ i), ℓ i) + r) *
          ∏ j ∈ Finset.range r, (M + 2 * j)) := by
      have hrw : ∑ τ ∈ (matchings U).filter (fun τ => τ a = σ a), pairInt P k U σ O τ y =
          (∫⁻ x, ∫⁻ z, O a x z * k x z ∂P ∂P) *
            ∑ τ ∈ (matchings U).filter (fun τ => τ a = σ a),
              pairInt P k ((U.erase a).erase (σ a)) σ O τ y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ hτ
        obtain ⟨hτm, hτa⟩ := Finset.mem_filter.mp hτ
        exact pairInt_close P hk hO hσ (mem_matchings_iff.mp hτm).1 ha hlt hτa y
      have hX := hfib_clo.trans (ih ((U.erase a).erase (σ a)) hcard1 σ (fm_erase2 hσ ha) O ℓ hO
        (fun i hi => hℓ i (memU i hi)) (fun i hi x z => hcons i (memU i hi) x z)
        (fun i hi x => hrowU i (memU i hi) x) (fun i hi z => hcolU i (memU i hi) z)
        (fun i hi => hHSU i (memU i hi)) y)
      rw [hrw]
      exact mul_le_mul' hC hX
    have hmerge_c : ∀ c ∈ (U.erase a).erase (σ a),
        ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y ≤
          m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) * ∏ j ∈ Finset.range r, (M + 2 * j) := by
      intro c hc
      have hcσ : c ≠ σ a := (Finset.mem_erase.mp hc).1
      have hcU' : c ∈ U.erase a := (Finset.mem_erase.mp hc).2
      have hca : c ≠ a := (Finset.mem_erase.mp hcU').1
      have hcU : c ∈ U := (Finset.mem_erase.mp hcU').2
      have hac : a < c := lt_of_le_of_ne (hmin c hcU) (Ne.symm hca)
      have hU' : ((U.erase a).erase c).card = 2 * r := by
        rw [Finset.card_erase_of_mem hcU', Finset.card_erase_of_mem ha]; omega
      obtain ⟨hmO, hrowM, hcolM, hHSM⟩ :=
        mergeO_inv P hσ hO hk hsym hrow hrowU hcolU hHSU ha hcU hca hcσ
      have hfib : ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y ≤
          ∑ τ ∈ matchings ((U.erase a).erase c),
            pairInt P k ((U.erase a).erase c) (mergeσ σ a c) (mergeO P k O σ a c) τ y := by
        apply sum_fiber_le (g := rst a c)
        · intro τ hτ τ' hτ' h
          obtain ⟨hτm, hτa⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτm', hτa'⟩ := Finset.mem_filter.mp hτ'
          exact rst_eq_imp (mem_matchings_iff.mp hτm) (mem_matchings_iff.mp hτm') ha hτa hτa' h
        · intro τ hτ
          obtain ⟨hτm, hτa⟩ := Finset.mem_filter.mp hτ
          have hr := rst_isMatchOn (mem_matchings_iff.mp hτm) ha
          rw [hτa] at hr
          exact mem_matchings_iff.mpr hr
        · intro τ hτ
          obtain ⟨hτm, hτa⟩ := Finset.mem_filter.mp hτ
          exact pairInt_merge P hk hO hσ (mem_matchings_iff.mp hτm).1 hcons ha hcU hac hτa hcσ y
      have hfin := hfib.trans (ih ((U.erase a).erase c) hU' (mergeσ σ a c)
        (mergeσ_match hσ ha hcU hca hcσ) (mergeO P k O σ a c) (mergeℓ ℓ σ a c) hmO
        (mergeℓ_cons hσ hℓ ha hcU hca hcσ) (mergeO_cons P hσ hcons ha hcU hca hcσ)
        hrowM hcolM hHSM y)
      rw [merge_sum hσ hℓ ha hcU hca hcσ] at hfin
      exact hfin
    have hmerge_total : ∑ c ∈ (U.erase a).erase (σ a),
        ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y ≤
          (2 * (r : ℝ≥0∞)) * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            ∏ j ∈ Finset.range r, (M + 2 * j)) := by
      calc _ ≤ ∑ c ∈ (U.erase a).erase (σ a), (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            ∏ j ∈ Finset.range r, (M + 2 * j)) := Finset.sum_le_sum hmerge_c
        _ = ((U.erase a).erase (σ a)).card • (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            ∏ j ∈ Finset.range r, (M + 2 * j)) := Finset.sum_const _
        _ = (2 * (r : ℝ≥0∞)) * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            ∏ j ∈ Finset.range r, (M + 2 * j)) := by
          rw [hcard1, nsmul_eq_mul]; norm_num
    have hkey : (m ^ ℓ a * M) * (m ^ ((∑ i ∈ ((U.erase a).erase (σ a)).filter (fun i => i < σ i), ℓ i) + r) *
          ∏ j ∈ Finset.range r, (M + 2 * j)) ≤
        M * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) * ∏ j ∈ Finset.range r, (M + 2 * j)) := by
      have hpow : m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) ≤
          m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) :=
        pow_le_pow_right₀ hm (by omega)
      have hexp : (m ^ ℓ a * M) * (m ^ ((∑ i ∈ ((U.erase a).erase (σ a)).filter (fun i => i < σ i), ℓ i) + r) *
          ∏ j ∈ Finset.range r, (M + 2 * j)) =
          M * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) * ∏ j ∈ Finset.range r, (M + 2 * j)) := by
        rw [hS]; ring
      rw [hexp]
      exact mul_le_mul' le_rfl (mul_le_mul' hpow le_rfl)
    rw [hdecomp, hsplit]
    refine (add_le_add hclo hmerge_total).trans ?_
    refine (add_le_add hkey (le_refl _)).trans (le_of_eq ?_)
    rw [show (∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + (r + 1) =
        (∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r by omega, Finset.prod_range_succ]
    ring

end Aux

section Bound

variable {α : Type*} [MeasurableSpace α] {ι : Type*} [LinearOrder ι]

theorem tr6c2_bound [Fintype ι] (P : Measure α) [IsProbabilityMeasure P]
    (k : α → α → ℝ≥0∞) (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) (m M : ℝ≥0∞)
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) :
    ∀ (r : ℕ) (U : Finset ι), U.card = 2 * r → ∀ (σ : ι → ι), IsMatchOn U σ →
    ∀ (O : ι → α → α → ℝ≥0∞) (ℓ : ι → ℕ), (∀ i, Measurable (uncurry (O i))) → (∀ i ∈ U, ℓ (σ i) = ℓ i) →
    (∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x) → (∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i) →
    (∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i) → (∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M) →
    ∀ y, ∑ τ ∈ matchings U, pairInt P k U σ O τ y ≤
      m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) * ∏ j ∈ Finset.range r, (M + 2 * j) := by
  intro r U hU σ hσ O ℓ hO hℓ hcons hrowU hcolU hHSU y
  exact tr6c2_aux P k hk hsym m M hm hM hrow hHS r U hU σ hσ.1 O ℓ hO hℓ hcons hrowU hcolU hHSU y

end Bound


end KineticRiesz.Impl.LaneL.Round
end
end
