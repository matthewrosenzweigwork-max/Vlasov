module

public import KineticRiesz.Impl.LaneL.TR6b1Wire
public import KineticRiesz.LaneG.RoundMatchProd

/-!
# th:round, node TR6c3a (Lane L): L^2 bound of the symmetrised matching density.

Statement per H's ruling (Workers/H/TR6C3_RULINGS.txt, Part 2, Q1; text in Workers/L/notes/TR6C3A_STATEMENT.txt).
`tr6c3a` concludes `m^(2r) * prod_{j<r} (M+2j)/(2j+1)`; its proof consumes `tr6c2_bound_F` (TR6b1Wire).
`tr6c3a_real` is the real-valued adapter to the TR6b2 product bound (`prod_one_add_div_odd_le`).
Helpers: `c3a_card_ge` (number of perfect matchings is at least `prod_{j<r} (2j+1)`), `c3a_card_r`
(the number of edges `i < s i` of a perfect matching on `2r` labels is `r`), `pairInt_univ_eq`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneL.Round

open MeasureTheory Function Finset
open scoped ENNReal

section Count

variable {ι : Type*} [LinearOrder ι]

theorem c3a_mem [Fintype ι] (U : Finset ι) (τ : ι → ι) : τ ∈ matchings U ↔ IsMatchOn U τ := by
  simp [matchings]

/-- In a fixed-point-free involution, the number of `i` with `i < s i` equals the number with `¬ i < s i`. -/
theorem c3a_card_filter [Fintype ι] (s : ι → ι) (hs : ∀ i, s i ≠ i ∧ s (s i) = i) :
    (Finset.filter (fun i => i < s i) Finset.univ).card =
      (Finset.filter (fun i => ¬ i < s i) Finset.univ).card := by
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn s
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter] at hi
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(hs i).2]
      exact not_lt.2 (le_of_lt hi.2)
    · intro x _ y _ hxy
      have h := congrArg s hxy
      rwa [(hs x).2, (hs y).2] at h
  · apply Finset.card_le_card_of_injOn s
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter] at hi
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : s i < i := lt_of_le_of_ne (not_lt.1 hi.2) (hs i).1
      rw [(hs i).2]
      exact h1
    · intro x _ y _ hxy
      have h := congrArg s hxy
      rwa [(hs x).2, (hs y).2] at h

/-- The number of edges `{i, s i}` of a perfect matching on `2r` labels, counted at the smaller end, is `r`. -/
theorem c3a_card_r [Fintype ι] {r : ℕ} (hcard : Fintype.card ι = 2 * r) (s : ι → ι)
    (hs : ∀ i, s i ≠ i ∧ s (s i) = i) :
    (Finset.filter (fun i => i < s i) Finset.univ).card = r := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => i < s i)
  rw [← c3a_card_filter s hs, Finset.card_univ, hcard] at h
  omega

/-- Extension of a perfect matching on `(U.erase a).erase c` to one on `U` with `a ↔ c` joined. -/
theorem c3a_ext_match [Fintype ι] {U : Finset ι} {a c : ι} (ha : a ∈ U) (hcU : c ∈ U) (hca : c ≠ a)
    {τ' : ι → ι} (hτ' : IsMatchOn ((U.erase a).erase c) τ') :
    IsMatchOn U (update (update τ' a c) c a) := by
  obtain ⟨h1, h2⟩ := hτ'
  have hac : a ≠ c := Ne.symm hca
  have hA : update (update τ' a c) c a a = c := by
    rw [Function.update_of_ne hac, Function.update_self]
  have hC : update (update τ' a c) c a c = a := Function.update_self _ _ _
  have hO : ∀ i, i ≠ a → i ≠ c → update (update τ' a c) c a i = τ' i := fun i hia hic => by
    rw [Function.update_of_ne hic, Function.update_of_ne hia]
  constructor
  · intro i hi
    by_cases hia : i = a
    · rw [hia, hA, hC]
      exact ⟨hcU, hca, rfl⟩
    · by_cases hic : i = c
      · rw [hic, hC, hA]
        exact ⟨ha, hac, rfl⟩
      · have hiU : i ∈ (U.erase a).erase c := Finset.mem_erase.2 ⟨hic, Finset.mem_erase.2 ⟨hia, hi⟩⟩
        obtain ⟨m1, m2, m3⟩ := h1 i hiU
        have hna : τ' i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase m1)
        have hnc : τ' i ≠ c := Finset.ne_of_mem_erase m1
        refine ⟨?_, ?_, ?_⟩
        · rw [hO i hia hic]
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m1)
        · rw [hO i hia hic]
          exact m2
        · rw [hO i hia hic, hO (τ' i) hna hnc, m3]
  · intro i hi
    have hia : i ≠ a := fun h => hi (by rw [h]; exact ha)
    have hic : i ≠ c := fun h => hi (by rw [h]; exact hcU)
    rw [hO i hia hic]
    exact h2 i (fun h => hi (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))

/-- Lower bound on the number of perfect matchings: at least `prod_{j<r} (2j+1)` (equality holds). -/
theorem c3a_card_ge [Fintype ι] (r : ℕ) : ∀ U : Finset ι, U.card = 2 * r →
    ∏ j ∈ Finset.range r, (2 * j + 1) ≤ (matchings U).card := by
  induction r with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hU0
    rw [Finset.prod_range_zero]
    apply Finset.card_pos.mpr
    exact ⟨id, (c3a_mem _ _).2 ⟨by simp, fun i _ => rfl⟩⟩
  | succ r ih =>
    intro U hU
    obtain ⟨a, ha⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have hcardE : (U.erase a).card = 2 * r + 1 := by
      rw [Finset.card_erase_of_mem ha, hU]
      omega
    have hfib : (matchings U).card =
        ∑ c ∈ U.erase a, ((matchings U).filter (fun τ => τ a = c)).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := fun τ : ι → ι => τ a) ?_
      intro τ hτ
      have hτ' := (c3a_mem U τ).1 (Finset.mem_coe.1 hτ)
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(hτ'.1 a ha).2.1, (hτ'.1 a ha).1⟩)
    have hlow : ∀ c ∈ U.erase a, ∏ j ∈ Finset.range r, (2 * j + 1) ≤
        ((matchings U).filter (fun τ => τ a = c)).card := by
      intro c hc
      have hca : c ≠ a := Finset.ne_of_mem_erase hc
      have hcU : c ∈ U := Finset.mem_of_mem_erase hc
      have hU' : ((U.erase a).erase c).card = 2 * r := by
        rw [Finset.card_erase_of_mem hc, hcardE]
        omega
      refine le_trans (ih _ hU') (Finset.card_le_card_of_injOn (fun τ' => update (update τ' a c) c a) ?_ ?_)
      · intro τ' hτ'
        have hm := (c3a_mem _ _).1 (Finset.mem_coe.1 hτ')
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(c3a_mem _ _).2 (c3a_ext_match ha hcU hca hm), ?_⟩)
        show update (update τ' a c) c a a = c
        rw [Function.update_of_ne (Ne.symm hca), Function.update_self]
      · intro τ1 h1 τ2 h2 heq
        have h1' := (c3a_mem _ _).1 (Finset.mem_coe.1 h1)
        have h2' := (c3a_mem _ _).1 (Finset.mem_coe.1 h2)
        funext i
        by_cases hi : i ∈ (U.erase a).erase c
        · have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          have hic : i ≠ c := Finset.ne_of_mem_erase hi
          have hh := congrFun heq i
          dsimp only at hh
          rwa [Function.update_of_ne hic, Function.update_of_ne hia,
            Function.update_of_ne hic, Function.update_of_ne hia] at hh
        · rw [h1'.2 i hi, h2'.2 i hi]
    have hsum : ∏ j ∈ Finset.range (r + 1), (2 * j + 1) = (2 * r + 1) * ∏ j ∈ Finset.range r, (2 * j + 1) := by
      rw [Finset.prod_range_succ, mul_comm]
    rw [hsum, hfib]
    calc (2 * r + 1) * ∏ j ∈ Finset.range r, (2 * j + 1)
        = ∑ c ∈ U.erase a, ∏ j ∈ Finset.range r, (2 * j + 1) := by
          rw [Finset.sum_const, hcardE, smul_eq_mul]
      _ ≤ ∑ c ∈ U.erase a, ((matchings U).filter (fun τ => τ a = c)).card :=
          Finset.sum_le_sum hlow

/-- ENNReal bookkeeping: the inverse count times the product of numerators is at most the product of quotients. -/
theorem c3a_inv_prod_le (r : ℕ) (n M : ℝ≥0∞) (hn0 : n ≠ 0) (hntop : n ≠ ⊤)
    (hD : ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1) ≤ n) :
    n⁻¹ * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞)) ≤
      ∏ j ∈ Finset.range r, ((M + 2 * (j : ℝ≥0∞)) / (2 * (j : ℝ≥0∞) + 1)) := by
  have hg0 : ∀ j : ℕ, (2 * (j : ℝ≥0∞) + 1) ≠ 0 := fun j => by simp
  have hgt : ∀ j : ℕ, (2 * (j : ℝ≥0∞) + 1) ≠ ⊤ := fun j => by simp [ENNReal.mul_ne_top]
  have heD : (∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)⁻¹) *
      ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => ENNReal.inv_mul_cancel (hg0 j) (hgt j)
  have hcle : n⁻¹ ≤ ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)⁻¹ := by
    have hnD : n⁻¹ * ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1) ≤ 1 := by
      calc n⁻¹ * ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1) ≤ n⁻¹ * n := mul_le_mul' le_rfl hD
        _ = 1 := ENNReal.inv_mul_cancel hn0 hntop
    calc n⁻¹ = n⁻¹ * 1 := (mul_one _).symm
      _ = n⁻¹ * ((∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)⁻¹) *
            ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)) := by rw [heD]
      _ = (∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)⁻¹) *
            (n⁻¹ * ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)) := by ring
      _ ≤ (∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)⁻¹) * 1 := mul_le_mul' le_rfl hnD
      _ = _ := mul_one _
  have hprod : ∏ j ∈ Finset.range r, ((M + 2 * (j : ℝ≥0∞)) / (2 * (j : ℝ≥0∞) + 1)) =
      (∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1)⁻¹) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => ENNReal.div_eq_inv_mul
  rw [hprod]
  exact mul_le_mul' hcle le_rfl

end Count

section TR6c3a

variable {α : Type*} [MeasurableSpace α]
variable {ι : Type*} [LinearOrder ι]

/-- The symmetrised matching density (TR6c3a carrier, ruling Q1). -/
@[expose] def symDens [Fintype ι] (P : Measure α) (k : α → α → ℝ≥0∞) (y : ι → α) : ℝ≥0∞ :=
  ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹ *
    ∑ s ∈ matchings (Finset.univ : Finset ι), edgeProd Finset.univ s (fun _ => k) y

/-- The pair integral over all labels is the full product integral (constant in the point `y`). -/
theorem pairInt_univ_eq [Fintype ι] (P : Measure α) [IsProbabilityMeasure P] (k : α → α → ℝ≥0∞)
    (s t : ι → ι) (y : ι → α) :
    ∫⁻ z, edgeProd (Finset.univ : Finset ι) s (fun _ => k) z *
        edgeProd Finset.univ t (fun _ => k) z ∂(Measure.pi fun _ : ι => P) =
      pairInt P k Finset.univ s (fun _ => k) t y := by
  unfold pairInt
  rw [lmarginal_univ]

theorem tr6c3a [Fintype ι] (P : Measure α) [IsProbabilityMeasure P] (k : α → α → ℝ≥0∞)
    (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) {m M : ℝ≥0∞}
    (hm : 1 ≤ m) (hmfin : m ≠ ⊤) (hM : 1 ≤ M) (hMfin : M ≠ ⊤)
    (hrow : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (hHS : ∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) (r : ℕ)
    (hcard : Fintype.card ι = 2 * r) :
    ∫⁻ y, (symDens P k y) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤
      m ^ (2 * r) * ∏ j ∈ Finset.range r, ((M + 2 * (j : ℝ≥0∞)) / (2 * (j : ℝ≥0∞) + 1)) := by
  classical
  have hU : (Finset.univ : Finset ι).card = 2 * r := by
    rw [Finset.card_univ]
    exact hcard
  have hlowN := c3a_card_ge r Finset.univ hU
  have hpos : 0 < (matchings (Finset.univ : Finset ι)).card :=
    lt_of_lt_of_le (Finset.prod_pos fun j _ => by omega) hlowN
  have hNE0 : ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hNtop : ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hDN : ∏ j ∈ Finset.range r, (2 * (j : ℝ≥0∞) + 1) ≤
      ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞) := by
    exact_mod_cast hlowN
  obtain ⟨x0⟩ : Nonempty α := Measure.nonempty_of_neZero P
  have hF : ∀ s : ι → ι, Measurable (edgeProd (Finset.univ : Finset ι) s (fun _ => k)) :=
    fun s => measurable_edgeProd _ _ (fun _ => hk)
  -- per-row bound: sum over the second matching of the pair integrals
  have hbound : ∀ s ∈ matchings (Finset.univ : Finset ι),
      ∑ t ∈ matchings (Finset.univ : Finset ι),
          ∫⁻ z, edgeProd (Finset.univ : Finset ι) s (fun _ => k) z *
            edgeProd Finset.univ t (fun _ => k) z ∂(Measure.pi fun _ : ι => P)
        ≤ m ^ (2 * r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞)) := by
    intro s hs
    have hmatch := (c3a_mem _ _).1 hs
    have hsi : ∀ i, s i ≠ i ∧ s (s i) = i := fun i =>
      ⟨(hmatch.1 i (Finset.mem_univ i)).2.1, (hmatch.1 i (Finset.mem_univ i)).2.2⟩
    have hsumone : ∑ i ∈ Finset.filter (fun i => i < s i) Finset.univ, (fun _ : ι => (1 : ℕ)) i = r := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact c3a_card_r hcard s hsi
    have key := tr6c2_bound_F P k hk hsym m M hm hmfin hM hrow hHS r Finset.univ hU s hmatch.1
      (fun _ => k) (fun _ => 1) (fun _ => hk) (fun _ _ => rfl) (fun _ _ x z => hsym x z)
      (fun _ _ x => by simpa using hrow x)
      (fun _ _ z => by
        simp only [pow_one]
        exact (lintegral_congr fun x => hsym x z).trans_le (hrow z))
      (fun _ _ => le_trans hHS (le_mul_of_one_le_left bot_le (one_le_pow₀ hm)))
      (fun _ => x0)
    calc ∑ t ∈ matchings (Finset.univ : Finset ι),
            ∫⁻ z, edgeProd (Finset.univ : Finset ι) s (fun _ => k) z *
              edgeProd Finset.univ t (fun _ => k) z ∂(Measure.pi fun _ : ι => P)
        = ∑ t ∈ matchings (Finset.univ : Finset ι),
            pairInt P k Finset.univ s (fun _ => k) t (fun _ => x0) :=
          Finset.sum_congr rfl fun t _ => pairInt_univ_eq P k s t (fun _ => x0)
      _ ≤ m ^ ((∑ i ∈ Finset.filter (fun i => i < s i) Finset.univ, (fun _ : ι => (1 : ℕ)) i) + r) *
            ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞)) := key
      _ = m ^ (2 * r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞)) := by
          rw [hsumone, two_mul]
  -- expansion of the square
  have hexpand : ∀ y : ι → α,
      (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹ *
          ∑ s ∈ matchings (Finset.univ : Finset ι), edgeProd (Finset.univ : Finset ι) s (fun _ => k) y) ^ 2 =
        (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹) ^ 2 *
          ∑ s ∈ matchings (Finset.univ : Finset ι), ∑ t ∈ matchings (Finset.univ : Finset ι),
            edgeProd (Finset.univ : Finset ι) s (fun _ => k) y *
              edgeProd Finset.univ t (fun _ => k) y := by
    intro y
    rw [mul_pow, pow_two (∑ s ∈ matchings (Finset.univ : Finset ι),
      edgeProd (Finset.univ : Finset ι) s (fun _ => k) y), Finset.sum_mul_sum]
  have hmeasS : ∀ s : ι → ι, Measurable (fun y : ι → α =>
      ∑ t ∈ matchings (Finset.univ : Finset ι),
        edgeProd (Finset.univ : Finset ι) s (fun _ => k) y * edgeProd Finset.univ t (fun _ => k) y) :=
    fun s => Finset.measurable_sum _ fun t _ => (hF s).mul (hF t)
  have hint : ∫⁻ y, ∑ s ∈ matchings (Finset.univ : Finset ι), ∑ t ∈ matchings (Finset.univ : Finset ι),
        edgeProd (Finset.univ : Finset ι) s (fun _ => k) y * edgeProd Finset.univ t (fun _ => k) y
          ∂(Measure.pi fun _ : ι => P) =
      ∑ s ∈ matchings (Finset.univ : Finset ι), ∑ t ∈ matchings (Finset.univ : Finset ι),
        ∫⁻ y, edgeProd (Finset.univ : Finset ι) s (fun _ => k) y *
          edgeProd Finset.univ t (fun _ => k) y ∂(Measure.pi fun _ : ι => P) := by
    rw [lintegral_finsetSum _ fun s _ => hmeasS s]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact lintegral_finsetSum _ fun t _ => (hF s).mul (hF t)
  have hc2top : (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hNE0)
  have hstep1 : ∫⁻ y, (symDens P k y) ^ 2 ∂(Measure.pi fun _ : ι => P) =
      (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹) ^ 2 *
        ∑ s ∈ matchings (Finset.univ : Finset ι), ∑ t ∈ matchings (Finset.univ : Finset ι),
          ∫⁻ y, edgeProd (Finset.univ : Finset ι) s (fun _ => k) y *
            edgeProd Finset.univ t (fun _ => k) y ∂(Measure.pi fun _ : ι => P) := by
    rw [← hint, ← lintegral_const_mul' _ _ hc2top]
    exact lintegral_congr fun y => by unfold symDens; exact hexpand y
  have hsum_le : ∑ s ∈ matchings (Finset.univ : Finset ι), ∑ t ∈ matchings (Finset.univ : Finset ι),
        ∫⁻ y, edgeProd (Finset.univ : Finset ι) s (fun _ => k) y *
          edgeProd Finset.univ t (fun _ => k) y ∂(Measure.pi fun _ : ι => P)
      ≤ ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞) *
          (m ^ (2 * r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞))) := by
    calc _ ≤ ∑ s ∈ matchings (Finset.univ : Finset ι), (m ^ (2 * r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞))) :=
          Finset.sum_le_sum hbound
      _ = ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞) *
          (m ^ (2 * r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc2 : (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹) ^ 2 *
      ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞) = ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹ := by
    rw [pow_two, mul_assoc, ENNReal.inv_mul_cancel hNE0 hNtop, mul_one]
  rw [hstep1]
  calc (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹) ^ 2 *
          ∑ s ∈ matchings (Finset.univ : Finset ι), ∑ t ∈ matchings (Finset.univ : Finset ι),
            ∫⁻ y, edgeProd (Finset.univ : Finset ι) s (fun _ => k) y *
              edgeProd Finset.univ t (fun _ => k) y ∂(Measure.pi fun _ : ι => P)
      ≤ (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹) ^ 2 *
          (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞) *
            (m ^ (2 * r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞)))) :=
        mul_le_mul' le_rfl hsum_le
    _ = ((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹ *
          (m ^ (2 * r) * ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞))) := by
        rw [← mul_assoc, hc2]
    _ = m ^ (2 * r) * (((matchings (Finset.univ : Finset ι)).card : ℝ≥0∞)⁻¹ *
          ∏ j ∈ Finset.range r, (M + 2 * (j : ℝ≥0∞))) := by ring
    _ ≤ m ^ (2 * r) * ∏ j ∈ Finset.range r, ((M + 2 * (j : ℝ≥0∞)) / (2 * (j : ℝ≥0∞) + 1)) :=
        mul_le_mul' le_rfl (c3a_inv_prod_le r _ M hNE0 hNtop hDN)

end TR6c3a

end KineticRiesz.Impl.LaneL.Round

end

end
