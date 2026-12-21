module

public import KineticRiesz.Impl.LaneL.TR6c2Aux
public import KineticRiesz.LaneG.RoundMatchRec

/-!
# th:round, node TR6b1 F-wiring (Lane L): the sequential-exposure recurrence for the matching sum

H condition 2 (Workers/H/REVIEW_G_THROUND.md, Addenda 3-5). Define
`matchNorm r := sup over states (U, sigma, O, ell, y) with U.card = 2r, the first-matching hypotheses and the
row/column/HS bounds of tr6c2_aux, of (matching sum) / m^(sum_{i in U, i < sigma i} ell i + r)`.
Then `matchNorm 0 <= 1` (tr6c2_aux at r = 0), and `matchNorm (r+1) <= (M + 2r) * matchNorm r` (the step
`step_gen`: the succ case of tr6c2_aux with its induction hypothesis replaced by the hypothesis `hIH` at level r
with constant `K`; the body is copied verbatim from TR6c2Aux.lean l.84-222, the TR6c2Aux file is not changed).
`le_prod_of_matching_recurrence` (RoundMatchRec, staged) then gives `matchNorm r <= prod_{j<r} (M + 2j)`, and
`tr6c2_bound_F` is the matching-sum bound in the consumed form. Finite m only (`m != top`), the consumer TR6c3
uses finite m. No statement is weakened; no hypothesis is added to tr6c2_bound.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneL.Round

open MeasureTheory Function Finset
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

section TR6b1

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [SigmaFinite P]
variable {ι : Type*} [LinearOrder ι]

/-- Generic succ step (copy of the succ case of `tr6c2_aux`, induction hypothesis replaced by `hIH`
with constant `K`): the level-(r+1) matching sum is at most `m^(S+(r+1)) * ((M+2r) * K)`. -/
theorem step_gen [Fintype ι] (k : α → α → ℝ≥0∞) (hk : Measurable (uncurry k))
    (hsym : ∀ x y, k x y = k y x) (m M : ℝ≥0∞) (hm : 1 ≤ m)
    (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M)
    (K : ℝ≥0∞) (r : ℕ)
    (hIH : ∀ (U : Finset ι), U.card = 2 * r → ∀ (σ : ι → ι),
      (∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) →
      ∀ (O : ι → α → α → ℝ≥0∞) (ℓ : ι → ℕ), (∀ i, Measurable (uncurry (O i))) →
      (∀ i ∈ U, ℓ (σ i) = ℓ i) → (∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x) →
      (∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i) →
      (∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i) →
      (∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M) →
      ∀ y, ∑ τ ∈ matchings U, pairInt P k U σ O τ y ≤
        m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) * K)
    (U : Finset ι) (hU : U.card = 2 * (r + 1)) (σ : ι → ι)
    (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) (O : ι → α → α → ℝ≥0∞) (ℓ : ι → ℕ)
    (hO : ∀ i, Measurable (uncurry (O i))) (hℓ : ∀ i ∈ U, ℓ (σ i) = ℓ i)
    (hcons : ∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x)
    (hrowU : ∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i)
    (hcolU : ∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i)
    (hHSU : ∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M) (y : ι → α) :
    ∑ τ ∈ matchings U, pairInt P k U σ O τ y ≤
      m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + (r + 1)) * ((M + 2 * (r : ℝ≥0∞)) * K) := by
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
          K) := by
      have hrw : ∑ τ ∈ (matchings U).filter (fun τ => τ a = σ a), pairInt P k U σ O τ y =
          (∫⁻ x, ∫⁻ z, O a x z * k x z ∂P ∂P) *
            ∑ τ ∈ (matchings U).filter (fun τ => τ a = σ a),
              pairInt P k ((U.erase a).erase (σ a)) σ O τ y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ hτ
        obtain ⟨hτm, hτa⟩ := Finset.mem_filter.mp hτ
        exact pairInt_close P hk hO hσ (mem_matchings_iff.mp hτm).1 ha hlt hτa y
      have hX := hfib_clo.trans (hIH ((U.erase a).erase (σ a)) hcard1 σ (fm_erase2 hσ ha) O ℓ hO
        (fun i hi => hℓ i (memU i hi)) (fun i hi x z => hcons i (memU i hi) x z)
        (fun i hi x => hrowU i (memU i hi) x) (fun i hi z => hcolU i (memU i hi) z)
        (fun i hi => hHSU i (memU i hi)) y)
      rw [hrw]
      exact mul_le_mul' hC hX
    have hmerge_c : ∀ c ∈ (U.erase a).erase (σ a),
        ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y ≤
          m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) * K := by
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
      have hfin := hfib.trans (hIH ((U.erase a).erase c) hU' (mergeσ σ a c)
        (mergeσ_match hσ ha hcU hca hcσ) (mergeO P k O σ a c) (mergeℓ ℓ σ a c) hmO
        (mergeℓ_cons hσ hℓ ha hcU hca hcσ) (mergeO_cons P hσ hcons ha hcU hca hcσ)
        hrowM hcolM hHSM y)
      rw [merge_sum hσ hℓ ha hcU hca hcσ] at hfin
      exact hfin
    have hmerge_total : ∑ c ∈ (U.erase a).erase (σ a),
        ∑ τ ∈ (matchings U).filter (fun τ => τ a = c), pairInt P k U σ O τ y ≤
          (2 * (r : ℝ≥0∞)) * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            K) := by
      calc _ ≤ ∑ c ∈ (U.erase a).erase (σ a), (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            K) := Finset.sum_le_sum hmerge_c
        _ = ((U.erase a).erase (σ a)).card • (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            K) := Finset.sum_const _
        _ = (2 * (r : ℝ≥0∞)) * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) *
            K) := by
          rw [hcard1, nsmul_eq_mul]; norm_num
    have hkey : (m ^ ℓ a * M) * (m ^ ((∑ i ∈ ((U.erase a).erase (σ a)).filter (fun i => i < σ i), ℓ i) + r) *
          K) ≤
        M * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) * K) := by
      have hpow : m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) ≤
          m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r) :=
        pow_le_pow_right₀ hm (by omega)
      have hexp : (m ^ ℓ a * M) * (m ^ ((∑ i ∈ ((U.erase a).erase (σ a)).filter (fun i => i < σ i), ℓ i) + r) *
          K) =
          M * (m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) * K) := by
        rw [hS]; ring
      rw [hexp]
      exact mul_le_mul' le_rfl (mul_le_mul' hpow le_rfl)
    rw [hdecomp, hsplit]
    refine (add_le_add hclo hmerge_total).trans ?_
    refine (add_le_add hkey (le_refl _)).trans (le_of_eq ?_)
    rw [show (∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + (r + 1) =
        (∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + 1 + r by omega]
    ring

/-- The F-wiring sup (H condition 2): over states at level `r` (card `2r`, first-matching form, invariants of
`tr6c2_aux`) and over `y`, the normalised matching sum. -/
noncomputable def matchNorm [Fintype ι] (k : α → α → ℝ≥0∞) (m M : ℝ≥0∞) (r : ℕ) : ℝ≥0∞ :=
  ⨆ (U : Finset ι) (σ : ι → ι) (O : ι → α → α → ℝ≥0∞) (ℓ : ι → ℕ)
    (_ : U.card = 2 * r ∧ (∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) ∧
      (∀ i, Measurable (uncurry (O i))) ∧ (∀ i ∈ U, ℓ (σ i) = ℓ i) ∧
      (∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x) ∧ (∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i) ∧
      (∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i) ∧
      (∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M))
    (y : ι → α),
    (∑ τ ∈ matchings U, pairInt P k U σ O τ y) / m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r)

theorem ratio_le_matchNorm [Fintype ι] (k : α → α → ℝ≥0∞) (m M : ℝ≥0∞) (r : ℕ)
    {U : Finset ι} {σ : ι → ι} {O : ι → α → α → ℝ≥0∞} {ℓ : ι → ℕ}
    (hU : U.card = 2 * r) (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i)
    (hO : ∀ i, Measurable (uncurry (O i))) (hℓ : ∀ i ∈ U, ℓ (σ i) = ℓ i)
    (hcons : ∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x)
    (hrowU : ∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i)
    (hcolU : ∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i)
    (hHSU : ∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M) (y : ι → α) :
    (∑ τ ∈ matchings U, pairInt P k U σ O τ y) /
        m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) ≤ matchNorm (ι := ι) P k m M r := by
  unfold matchNorm
  exact le_iSup_of_le U (le_iSup_of_le σ (le_iSup_of_le O (le_iSup_of_le ℓ
    (le_iSup_of_le ⟨hU, hσ, hO, hℓ, hcons, hrowU, hcolU, hHSU⟩ (le_iSup_of_le y le_rfl)))))

theorem sum_le_of_ratio_le {x z m : ℝ≥0∞} {n : ℕ} (hm0 : m ≠ 0) (hmfin : m ≠ ⊤)
    (h : x / m ^ n ≤ z) : x ≤ m ^ n * z :=
  ((ENNReal.div_le_iff (pow_ne_zero n hm0) (ENNReal.pow_ne_top hmfin)).mp h).trans
    (le_of_eq (mul_comm _ _))

theorem matchNorm_zero_le [Fintype ι] (k : α → α → ℝ≥0∞)
    (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) (m M : ℝ≥0∞) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) :
    matchNorm (ι := ι) P k m M 0 ≤ 1 := by
  refine iSup_le fun U => iSup_le fun σ => iSup_le fun O => iSup_le fun ℓ => iSup_le fun h =>
    iSup_le fun y => ?_
  obtain ⟨hU, hσ, hO, hℓ, hcons, hrowU, hcolU, hHSU⟩ := h
  refine ENNReal.div_le_of_le_mul ?_
  simpa using tr6c2_aux P k hk hsym m M hm hM hrow hHS 0 U hU σ hσ O ℓ hO hℓ hcons hrowU hcolU hHSU y

theorem matchNorm_succ_le [Fintype ι] (k : α → α → ℝ≥0∞)
    (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) (m M : ℝ≥0∞) (hm : 1 ≤ m)
    (hmfin : m ≠ ⊤) (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) (r : ℕ) :
    matchNorm (ι := ι) P k m M (r + 1) ≤ (M + 2 * (r : ℝ≥0∞)) * matchNorm (ι := ι) P k m M r := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  refine iSup_le fun U => iSup_le fun σ => iSup_le fun O => iSup_le fun ℓ => iSup_le fun h =>
    iSup_le fun y => ?_
  obtain ⟨hU, hσ, hO, hℓ, hcons, hrowU, hcolU, hHSU⟩ := h
  refine ENNReal.div_le_of_le_mul ?_
  exact (step_gen P k hk hsym m M hm hrow hHS (matchNorm (ι := ι) P k m M r) r
    (fun U' hU' σ' hσ' O' ℓ' hO' hℓ' hcons' hrowU' hcolU' hHSU' y' =>
      sum_le_of_ratio_le hm0 hmfin (ratio_le_matchNorm (ι := ι) P k m M r hU' hσ' hO' hℓ' hcons' hrowU' hcolU'
        hHSU' y'))
    U hU σ hσ O ℓ hO hℓ hcons hrowU hcolU hHSU y).trans (le_of_eq (mul_comm _ _))

theorem matchNorm_le_prod [Fintype ι] (k : α → α → ℝ≥0∞)
    (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) (m M : ℝ≥0∞) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (hmfin : m ≠ ⊤) (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) (r : ℕ) :
    matchNorm (ι := ι) P k m M r ≤ ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞)) :=
  le_prod_of_matching_recurrence (M := M) (F := matchNorm (ι := ι) P k m M)
    (matchNorm_zero_le P k hk hsym m M hm hM hrow hHS)
    (fun r => matchNorm_succ_le P k hk hsym m M hm hmfin hrow hHS r) r

/-- TR6b1 consumed form (H condition 2): the matching sum bound of `tr6c2_aux`, for finite `m`, with the product
`prod_{j<r} (M + 2j)` obtained from the recurrence `F r := matchNorm r` through `le_prod_of_matching_recurrence`. -/
theorem tr6c2_bound_F [Fintype ι] (k : α → α → ℝ≥0∞)
    (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) (m M : ℝ≥0∞)
    (hm : 1 ≤ m) (hmfin : m ≠ ⊤) (hM : 1 ≤ M) (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m)
    (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) (r : ℕ) (U : Finset ι) (hU : U.card = 2 * r) (σ : ι → ι)
    (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) (O : ι → α → α → ℝ≥0∞) (ℓ : ι → ℕ)
    (hO : ∀ i, Measurable (uncurry (O i))) (hℓ : ∀ i ∈ U, ℓ (σ i) = ℓ i)
    (hcons : ∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x)
    (hrowU : ∀ i ∈ U, ∀ x, ∫⁻ z, O i x z ∂P ≤ m ^ ℓ i)
    (hcolU : ∀ i ∈ U, ∀ z, ∫⁻ x, O i x z ∂P ≤ m ^ ℓ i)
    (hHSU : ∀ i ∈ U, ∫⁻ x, ∫⁻ z, O i x z ^ 2 ∂P ∂P ≤ m ^ (2 * ℓ i) * M) (y : ι → α) :
    ∑ τ ∈ matchings U, pairInt P k U σ O τ y ≤
      m ^ ((∑ i ∈ U.filter (fun i => i < σ i), ℓ i) + r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞))
  := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  exact (sum_le_of_ratio_le hm0 hmfin (ratio_le_matchNorm (ι := ι) P k m M r hU hσ hO hℓ hcons hrowU hcolU hHSU y)).trans
    (mul_le_mul' le_rfl (matchNorm_le_prod P k hk hsym m M hm hM hmfin hrow hHS r))

end TR6b1

end KineticRiesz.Impl.LaneL.Round
end
end
