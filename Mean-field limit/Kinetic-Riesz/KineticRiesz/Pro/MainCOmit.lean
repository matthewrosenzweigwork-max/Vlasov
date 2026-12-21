module
public import KineticRiesz.Pro.MainCOmitGeneric
public import KineticRiesz.Frozen.LaneC.Sec2.LemFieldderV2

/- The same choices as the v2 field derivative, now for the omitted field itself.
The force exponent p is chosen before any of the particle numbers. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d : ℕ}

open Classical in
theorem main_omit (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : (∃ L : ℝ≥0, LipschitzWith L a₀) ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧ (∀ z, 0 < f₀ z → f₀ z ≤ Ca * w z * a₀ z ^ 2) ∧
      (∀ᵐ z, 0 < f₀ z →
        a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ Ca * f₀ z) ∧
      IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z})
    (T : ℝ≥0) (hT0 : 0 < (T : ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∀ p : ℝ, 1 < p → p ≤ 2 → (1+s)*p < d →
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
        (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖DeltaK K (f t) Z i‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * ((N : ℝ) ^ (-(1-p⁻¹)) +
            1 / N * (r + (t - u)) ^ (-α)))) ∧
        (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖DeltaK K (f t) Z i - Bfield K χ r₀ M δ H α f Zf Finset.univ Z i j t t‖)
                ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (M ^ (rho d e) +
            1 / N * (r + (t - u)) ^ (-α)))) := by
  refine ⟨1 / 4, by norm_num, fun e₂ xs _ hd5 => ⟨1, one_pos, fun ε _ e a c₀ c₁ c₂ hrow => ?_⟩⟩
  obtain ⟨hxs, he0, he, hα1, hαs, hαd, hρ1, hρα, ha, hc₀, hc₁0, hc12, hc2α, κS, δ₁, mlo, g,
    hκS, hδ₁, hδ₁1, hmlo, hg, hr2, hr3⟩ := row_facts hd35 hrange hd5 hrow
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
  intro p hp hp2 hpd
  obtain ⟨τ,hτ,C,N₀,h⟩ := omit_generic hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ ha₀ T hT
    f Φ hf Zf hZ χ hχ ((2 : ℝ) ^ (-(n₀ : ℝ))) hr₀ hn₀ ⟨n₀, rfl⟩ e κS 1 hκS he hα1 hαs hαd
    δ hδ.1 hδ1 c₂ (c₂ * beta e) hc₂0.le (mul_nonneg hc₂0.le hβ) p hp hp2 hpd
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((((eventually_rpow_neg_le hκS hτ).and (eventually_rpow_neg_le (mul_pos ha hc₀) hτ)).and
      (eventually_rpow_neg_le hmlo hr₀)).and
      (eventually_rpow_neg_le hg (Real.rpow_pos_of_pos hh₀.1 (alpha d e))))
  refine ⟨max N₁ N₀, C, ?_⟩
  intro N hN hN2 n hn hrc₂ hrc₀ q m₀ hpar t ht u hu hut i j hij kind hkind hpos li lj hli hlj
  obtain ⟨⟨⟨hNκ, hNa⟩, hNm⟩, hNg⟩ := hN₁ N ((le_max_left _ _).trans hN)
  have hN₀ := (le_max_right _ _).trans hN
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
  have hhra : h₀ * r ^ a ≤ τ :=
    ((mul_le_of_le_one_left (Real.rpow_nonneg hr0.le _) hh₀.2).trans hra).trans hNa
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut'.trans ht.2⟩
  dsimp only
  by_cases hc : (N : ℝ) ^ (-c₁) ≤ r
  · -- second range: `H = N^{-q}`, `P_i = U_i^{ij}`
    have hcc₁ : c ≤ c₁ := by
      have h' : (N : ℝ) ^ (-c₁) ≤ (N : ℝ) ^ (-c) := by rw [hNc]; exact hc
      have := (Real.rpow_le_rpow_left_iff hN1).1 h'
      linarith
    obtain ⟨hm, hm1, hqm, hκq, hδq⟩ := hr2 c q m₀ hpar hcc₁
    obtain ⟨h1, h2, h3, h4⟩ := hδq δ hδ.1 hδ.2
    obtain ⟨hR, hN4, hHτ⟩ := regime_range2 hd hN2r hρ1 hρα hδ.1 hδ1 hm hm1 hqm hκq h1 h2 h3 h4
      hNm hNκ
    simp only [if_pos hc]
    exact h N hN₀ hN2 _ _ hR t ht u hu0 hut' (by linarith) kind
      hkind (fun hk => absurd (hpos hk) (not_lt.2 hc)) i j hij r hr0 hr1 hrc₂ _ hb1 hb2 li lj hli hlj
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
    exact h N hN₀ hN2 _ _ hR t ht u hu0 hut' (by linarith) kind hkind
      (fun _ => hthu) i j hij r hr0 hr1 hrc₂ _ hb1 hb2 li lj hli hlj

#print axioms main_omit
end KineticRiesz.Pro.MainC
