module

public import KineticRiesz.Impl.LaneC.LemFieldderUE
public import KineticRiesz.Impl.LaneC.LemFieldderRowFacts
public import KineticRiesz.Impl.LaneC.LemFieldderConj1

/-!
# lem:fieldder provider core: all rows at once (l.2189-2280)

`fieldder_core`: the conclusion of the frozen `lem_fieldder_v2` after the row of eq:table is fixed (from `∃ κ₁ > 0`
on, copied byte-for-byte by tools/mk_fieldder_core.py), for any row satisfying the per-row facts of `row_facts`.
Choices: `κ₁ = (1 - c₂(α-1))/c₂` (so `b ≤ 1`), `δ₁` from the row, `h̄₀ = 1`, `r̄ = 1/2`; `N₀` absorbs
`N^{-κ_S}, N^{-ac₀} ≤ τ₀`, `N^{-m_lo} ≤ r₀` and `N^{-g} ≤ h₀^α`. Conjunct 1: `fieldder_conj1`.
Second range (`N^{-c₁} ≤ r`): `fieldder_U` with `regime_range2`; third range: `fieldder_E` with `regime_range3`;
`r = N^{-c}` with `c = -log r/log N` (`rpow_neg_logdiv`). Consumer: the provider (LemFieldderV2).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2

variable {d : ℕ}

theorem fin_nonneg {H N τ η α : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ) :
    0 ≤ H ^ 2 * N ^ (-η) + H ^ 2 / N * τ ^ (-α) + 1 / N := by
  have h1 : 0 ≤ N ^ (-η) := Real.rpow_nonneg hN.le _
  have h2 : 0 ≤ τ ^ (-α) := Real.rpow_nonneg hτ _
  positivity

open Classical in
/-- The provider core: the frozen conclusion from `∃ κ₁ > 0` on, for a row with the facts of `row_facts`. -/
theorem fieldder_core (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ) (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ)
    {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hxs : d = 5 → 0 < xs ∧ xs < 1 / 4) (he0 : 0 ≤ e) (he : e < 1 / 2) (hα1 : 1 < alpha d e)
    (hαs : 1 + s ≤ alpha d e) (hαd : alpha d e + 1 < d) (hρ1 : 1 < rho d e)
    (hρα : rho d e < alpha d e * ((d : ℝ) - 1)) (ha : 0 < a) (hc₀ : 0 < c₀) (hc₁0 : 0 < c₁)
    (hc12 : c₁ ≤ c₂) (hc2α : c₂ * (alpha d e - 1) < 1)
    {κS δ₁ mlo g : ℝ} (hκS : 0 < κS) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hmlo : 0 < mlo) (hg : 0 < g)
    (hr2 : ∀ c q m₀ : ℝ, IsParamsRow d xs c₀ c₁ c q m₀ → c ≤ c₁ →
        mlo ≤ m₀ ∧ m₀ ≤ 1 ∧ q ≤ m₀ ∧ κS ≤ q ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
          -1 + δ - q + alpha d e * m₀ ≤ -κS ∧
          ((d : ℝ) - 1) * (-1 + δ - q) - m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ -q ∧
          δ / 3 + κS ≤ 2 * q ∧ -1 + δ + alpha d e * q ≤ 0)
    (hr3 : ∀ c q m₀ : ℝ, IsParamsRow d xs c₀ c₁ c q m₀ → c₁ < c →
        mlo ≤ m₀ ∧ m₀ ≤ 1 ∧ g ≤ m₀ - a * c₂ ∧ κS ≤ a * c₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
          -1 + δ - a * c₁ + alpha d e * m₀ ≤ -κS ∧
          ((d : ℝ) - 1) * (-1 + δ) - m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ 0 ∧
          δ / 3 + κS ≤ 2 * (a * c₁) ∧ g ≤ 1 - δ - a * c₂ * alpha d e) :
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C : ℝ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t,
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁) → u < t) →
      ∀ i j : Fin N, i ≠ j → ∀ kind : HitKind,
        (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
        (kind = (Sum.inr (Sum.inr ()) : HitKind) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁)) →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let Pf : Config d N → Pos d := fun Z =>
          if (N : ℝ) ^ (-c₁) ≤ r then Ushift K χ r₀ M δ H α f Zf Finset.univ Z i j t
          else (t - u)⁻¹ • Eshift K χ r₀ M δ H α f Zf Finset.univ Z i j t u
        (∀ᵐ Z ∂(densAtN f t N), ∀ k : Fin N,
          DifferentiableAt ℝ (fun v : Pos d => Pf (Function.update Z k ((Z k).1, v))) (Z k).2) ∧
        ∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖∑ k : Fin N, vDeriv Pf Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
            H ^ 2 / N * (r + (t - u)) ^ (-α) + 1 / N)) := by
  have hd : 2 ≤ d := by omega
  have hc₂0 : 0 < c₂ := hc₁0.trans_le hc12
  have hβ : 0 ≤ beta e := by unfold beta; linarith
  refine ⟨(1 - c₂ * (alpha d e - 1)) / c₂, div_pos (by linarith) hc₂0, fun κ hκ => ?_⟩
  have hκc : c₂ * (alpha d e - 1 + κ) ≤ 1 := by
    have h := (lt_div_iff₀ hc₂0).1 hκ.2
    nlinarith
  refine ⟨δ₁, hδ₁, fun δ hδ => ?_⟩
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 hδ₁1
  refine ⟨1, one_pos, fun h₀ hh₀ => ?_⟩
  refine ⟨1 / 2, by norm_num, fun n₀ hn₀ => ?_⟩
  have hr₀ : (0 : ℝ) < (2 : ℝ) ^ (-(n₀ : ℝ)) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨τU, hτU, CU, NU, hU⟩ := fieldder_U hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ ha₀ T hT
    f Φ hf Zf hZ χ hχ ((2 : ℝ) ^ (-(n₀ : ℝ))) hr₀ hn₀ ⟨n₀, rfl⟩ e κS 1 hκS he hα1 hαs hαd hrow
    hxs δ hδ.1 hδ1 c₂ (c₂ * beta e) hc₂0.le (mul_nonneg hc₂0.le hβ)
  obtain ⟨τE, hτE, CE, NE, hE⟩ := fieldder_E hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ ha₀ T hT
    f Φ hf Zf hZ χ hχ ((2 : ℝ) ^ (-(n₀ : ℝ))) hr₀ hn₀ ⟨n₀, rfl⟩ e κS 1 hκS he hα1 hαs hαd hrow
    hxs δ hδ.1 hδ1 c₂ (c₂ * beta e) hc₂0.le (mul_nonneg hc₂0.le hβ)
  have hτ : 0 < min τU τE := lt_min hτU hτE
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((((eventually_rpow_neg_le hκS hτ).and (eventually_rpow_neg_le (mul_pos ha hc₀) hτ)).and
      (eventually_rpow_neg_le hmlo hr₀)).and
      (eventually_rpow_neg_le hg (Real.rpow_pos_of_pos hh₀.1 (alpha d e))))
  refine ⟨max N₁ (max NU NE), max CU CE, ?_⟩
  intro N hN hN2 n hn hrc₂ hrc₀ q m₀ hpar t ht u hu hut i j hij kind hkind hpos li lj hli hlj
  obtain ⟨⟨⟨hNκ, hNa⟩, hNm⟩, hNg⟩ := hN₁ N ((le_max_left _ _).trans hN)
  have hNU : NU ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNE : NE ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hM0 : (0 : ℝ) < (N : ℝ) ^ (-m₀) := Real.rpow_pos_of_pos hN0 _
  set r : ℝ := (2 : ℝ) ^ (-(n : ℝ)) with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  set c : ℝ := -Real.log r / Real.log N with hcdef
  have hNc : (N : ℝ) ^ (-c) = r := rpow_neg_logdiv hN1 hr0
  have hcc₂ : c ≤ c₂ := by
    have h' : (N : ℝ) ^ (-c₂) ≤ (N : ℝ) ^ (-c) := by rw [hNc]; exact hrc₂
    have := (Real.rpow_le_rpow_left_iff hN1).1 h'
    linarith
  obtain ⟨hb1, hb2⟩ := bb_bounds (d := d) (e := e) (κ := κ) hN1.le hr0 hr1 hrc₂ hc₂0.le hβ
    (by linarith [hκ.1]) hκc
  have hu0 : 0 ≤ u := le_trans (le_max_right _ _) hu.1
  have hut' : u ≤ t := hu.2
  have hthu : t - h₀ * r ^ a ≤ u := le_trans (le_max_left _ _) hu.1
  have hra : r ^ a ≤ (N : ℝ) ^ (-(a * c₀)) := by
    rw [show -(a * c₀) = -c₀ * a by ring, Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow hr0.le hrc₀.le ha.le
  have hhra : h₀ * r ^ a ≤ min τU τE :=
    ((mul_le_of_le_one_left (Real.rpow_nonneg hr0.le _) hh₀.2).trans hra).trans hNa
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut'.trans ht.2⟩
  dsimp only
  refine ⟨fieldder_conj1 hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ _ (alpha d e)
    Finset.univ i j ht huT ((N : ℝ) ^ (-c₁) ≤ r) (fun hc => by
      rw [if_pos hc]; exact (Real.rpow_pos_of_pos hN0 _).le), ?_⟩
  have hX : ∀ H : ℝ, 0 ≤ H ^ 2 * (N : ℝ) ^ (-etaStar d) +
      H ^ 2 / N * (r + (t - u)) ^ (-alpha d e) + 1 / N := fun H =>
    fin_nonneg hN0 (by linarith)
  by_cases hc : (N : ℝ) ^ (-c₁) ≤ r
  · -- second range: `H = N^{-q}`, `P_i = U_i^{ij}`
    have hcc₁ : c ≤ c₁ := by
      have h' : (N : ℝ) ^ (-c₁) ≤ (N : ℝ) ^ (-c) := by rw [hNc]; exact hc
      have := (Real.rpow_le_rpow_left_iff hN1).1 h'
      linarith
    obtain ⟨hm, hm1, hqm, hκq, hδq⟩ := hr2 c q m₀ hpar hcc₁
    obtain ⟨h1, h2, h3, h4⟩ := hδq δ hδ.1 hδ.2
    obtain ⟨hR, hN4, hHτ⟩ := regime_range2 hd hN2r hρ1 hρα hδ.1 hδ1 hm hm1 hqm hκq h1 h2 h3 h4
      hNm (hNκ.trans (min_le_left _ _))
    simp only [if_pos hc]
    refine (hU N hNU hN2 _ _ hR hHτ hN4 t ht u hu0 hut' (by linarith [min_le_left τU τE]) kind
      hkind (fun hk => absurd (hpos hk) (not_lt.2 hc)) i j hij r hr0 hr1 hrc₂ _ hb1 hb2 li lj hli
      hlj).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg hr0.le _)) (hX _))
  · -- third range: `H = h = h₀ r^a`, `P_i = E_i^{ij}(u)/(t-u)`
    have hc1 : r < (N : ℝ) ^ (-c₁) := not_le.1 hc
    have hcc₁ : c₁ < c := by
      have h' : (N : ℝ) ^ (-c) < (N : ℝ) ^ (-c₁) := by rw [hNc]; exact hc1
      have := (Real.rpow_lt_rpow_left_iff hN1).1 h'
      linarith
    obtain ⟨hm, hm1, hgm, hκa, hδq⟩ := hr3 c q m₀ hpar hcc₁
    obtain ⟨h1, h2, h3, h4⟩ := hδq δ hδ.1 hδ.2
    have hreg := regime_range3 hd hN2r hρ1 hρα hα1.le hδ.1 hδ1 ha hc₁0 hcc₁ hcc₂ hh₀.1 hh₀.2 hm
      hm1 hgm hκa h1 h2 h3 h4 hNm hNg
    rw [hNc] at hreg
    obtain ⟨hR, hN4, -⟩ := hreg
    simp only [if_neg hc]
    refine (hE N hNE hN2 _ _ hR (hhra.trans (min_le_right _ _)) hN4 t ht u hu0 (hut hc1) hthu
      (by linarith [min_le_right τU τE]) kind hkind i j hij r hr0 hr1 hrc₂ _ hb1 hb2 li lj hli
      hlj).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg hr0.le _)) (hX _))

end KineticRiesz.Impl.LaneC.LemFieldderAux
