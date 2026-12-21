module

public import KineticRiesz.Impl.LaneC.PropGradientInterPair2
public import KineticRiesz.Impl.LaneC.PropGradientTreeCalm
public import KineticRiesz.Impl.LaneC.PropGradientSquare

/-!
**v2 (vacuity fix, coordinator ruling 2026-12-15):** `M` is quantified after `N₀`, inside `∀ N ≥ N₀, ∀ H M, ShiftRegime … M → …`,
so no constant depends on `M` and the hypothesis is satisfiable for large `N` (the frozen `M = N^{-m₀}` varies with `N`).
Derived from the v1 file of the same name without the `2` suffix by `Workers/B/tools/mk_v2.py`.

# prop:gradient, node G5 (part f): the count of intersecting pairs

Author B. `tPair_intersecting_le` (and its `Q^{col}` analogue) feeds the `hA` input of `integral_sq_sum_le`
(G4): one-shared pairs `≤ 4N` partners per pair, two-shared `≤ 2` (`sum_intersecting_le`, Square).
Source l.2546-2550.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `T_ξ` (l.2519-2550), the `hA` input of `integral_sq_sum_le`.** Over pairs of distinct labels of
`keep` (sources `src ⊆ keep`), `∑_p ∑_{q ∩ p ≠ ∅} |E T_p T_q| ≤ |Pr| (4N B₁ + 2 B₂)`, with `B₁` the
one-shared and `B₂` the two-shared pair bound (exterior set `keep \ (p ∪ q)`), the bad event taken for
`keep` (`goodEvent_mono`). -/
theorem tPair_intersecting_le (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cσ₁ : ℝ, 0 ≤ Cσ₁ ∧ ∃ Cσ₂ : ℝ, 0 ≤ Cσ₂ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep src : Finset (Fin N), src ⊆ keep →
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y p.1 p.2 *
            tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y q.1 q.2 ∂densAtN f t N| ≤
        (Pr.card : ℝ) * (4 * N *
            (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              ENNReal.ofReal (t - u₀) ^ 2 *
              (2 * (ENNReal.ofReal (C₁ * r ^ (2 * d)) + ENNReal.ofReal (b⁻¹ ^ 2) *
                densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}))).toReal +
          2 * (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C₂ * r ^ d * (2 * Real.pi * r)) +
                ENNReal.ofReal (t - u₀) ^ 2 * (ENNReal.ofReal (b⁻¹ ^ 2) *
                  densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y})))).toReal) := by
  obtain ⟨Cσ₁, hCσ₁, C₁, hC₁, N₁, h1⟩ := tPair_pair_one_shared hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  obtain ⟨Cσ₂, hCσ₂, C₂, hC₂, N₂, h2⟩ := tPair_pair_two_shared hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  refine ⟨Cσ₁, hCσ₁, Cσ₂, hCσ₂, C₁, hC₁, C₂, hC₂, max N₁ N₂, fun N hN H M hR t ht b hb keep src hsrc Pr hPr
    r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t => ?_⟩
  have hprob := isProbabilityMeasure_densAt hf₀ hsol ht
  have : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH0 : 0 ≤ H := (shiftRegime_H_pos hR).le
  have hin : ∀ (S : Finset (Fin N)) (x : Fin N), x ∈ S → x ∉ keep \ S := fun S x hx h =>
    (Finset.mem_sdiff.1 h).2 hx
  have hsrcS : ∀ S : Finset (Fin N), S.card ≤ 10 → (src \ (keep \ S)).card ≤ 10 := by
    intro S hS
    refine (Finset.card_le_card fun x hx => ?_).trans hS
    by_contra hxS
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.2 ⟨hsrc (Finset.mem_sdiff.1 hx).1, hxS⟩)
  have hp1 : ∀ p : Fin N × Fin N, p.1 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inl rfl)
  have hp2 : ∀ p : Fin N × Fin N, p.2 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inr rfl)
  refine le_of_le_of_eq (sum_intersecting_le Pr _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_)
    (by rw [Fintype.card_fin])
  · intro p hp q hq hD hqp hqs
    obtain ⟨hp12, -, -⟩ := hPr p hp
    obtain ⟨hq12, -, -⟩ := hPr q hq
    set S := pairSet p ∪ pairSet q with hSd
    have hsh : q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2 := by
      obtain ⟨a, ha, haq⟩ := Finset.not_disjoint_iff.1 hD
      rcases mem_pairSet.1 ha with h' | h' <;> rcases mem_pairSet.1 haq with h'' | h''
      · exact Or.inl (h''.symm.trans h')
      · exact Or.inr (Or.inr (Or.inl (h''.symm.trans h')))
      · exact Or.inr (Or.inl (h''.symm.trans h'))
      · exact Or.inr (Or.inr (Or.inr (h''.symm.trans h')))
    have hnot : ¬ ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) := by
      rintro (⟨h', h''⟩ | ⟨h', h''⟩)
      · exact hqp (Prod.ext h' h'')
      · exact hqs (Prod.ext h' h'')
    have hS4 : S.card ≤ 10 :=
      (Finset.card_union_le _ _).trans (by linarith [card_pairSet_le p, card_pairSet_le q])
    have hb1 := h1 N ((le_max_left _ _).trans hN) H M hR t ht b hb (keep \ S) p.1 p.2 q.1 q.2 hp12 hq12 hsh
      hnot (hin S _ (Finset.mem_union_left _ (hp1 p))) (hin S _ (Finset.mem_union_left _ (hp2 p)))
      (hin S _ (Finset.mem_union_right _ (hp1 q))) (hin S _ (Finset.mem_union_right _ (hp2 q))) src
      (hsrcS S hS4) r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb1.trans ?_))
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top (by norm_num)
          (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (measure_ne_top _ _)⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG
  · intro p hp q hq hqs
    obtain ⟨hp12, -, -⟩ := hPr p hp
    have hq' : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := by
      rcases hqs with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS2 : (pairSet p).card ≤ 10 := (card_pairSet_le p).trans (by norm_num)
    have hb2 := h2 N ((le_max_right _ _).trans hN) H M hR t ht b hb (keep \ pairSet p) p.1 p.2 q.1 q.2 hp12 hq'
      (hin _ _ (hp1 p)) (hin _ _ (hp2 p)) src (hsrcS _ hS2) r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb2.trans ?_))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `Q^{col}` (l.2519-2550), the `hA` input of `integral_sq_sum_le`.** As `tPair_intersecting_le`,
for the velocity-shifted pair terms on a window `t - u₀ ≤ τ₀`, with `‖A‖ ≤ Ab`. -/
theorem qPair_intersecting_le (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ Cσ₁ : ℝ, 0 ≤ Cσ₁ ∧ ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∃ Cσ₂ : ℝ, 0 ≤ Cσ₂ ∧ ∃ A₂ : ℝ, 0 ≤ A₂ ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep : Finset (Fin N),
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 ≤ h →
      ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (I₂ : Finset (Fin N)) (Achoice scoreAt orient : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y p.1 p.2 *
            qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y q.1 q.2 ∂densAtN f t N| ≤
        (Pr.card : ℝ) * (4 * N *
            (ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₁ * (A₁ * r ^ (-(1 + s + 1)))) * Ab) ^ 2) *
              ENNReal.ofReal (t - u₀) ^ 2 *
              (2 * (ENNReal.ofReal (C₁ * r ^ (2 * d)) + ENNReal.ofReal (b⁻¹ ^ 2) *
                densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}))).toReal +
          2 * (ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1)))) * Ab) ^ 2) *
              (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C₂ * r ^ d * (2 * Real.pi * r)) +
                ENNReal.ofReal (t - u₀) ^ 2 * (ENNReal.ofReal (b⁻¹ ^ 2) *
                  densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y})))).toReal) := by
  obtain ⟨τ₁, hτ₁, Cσ₁, hCσ₁, A₁, hA₁, C₁, hC₁, N₁, h1⟩ := qPair_pair_one_shared hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  obtain ⟨τ₂, hτ₂, Cσ₂, hCσ₂, A₂, hA₂, C₂, hC₂, N₂, h2⟩ := qPair_pair_two_shared hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, Cσ₁, hCσ₁, A₁, hA₁, Cσ₂, hCσ₂, A₂, hA₂, C₁, hC₁, C₂, hC₂, max N₁ N₂,
    fun N hN H M hR t ht b hb keep Pr hPr ζ hζ r hrp hr1 h hh ξ hξ P hP I₂ Achoice scoreAt orient Ab hAb u₀ hu₀
    hu₀t => ?_⟩
  have hw₁ : max (t - τ₁) 0 ≤ u₀ :=
    (max_le_max (by linarith [min_le_left τ₁ τ₂]) le_rfl).trans hu₀
  have hw₂ : max (t - τ₂) 0 ≤ u₀ :=
    (max_le_max (by linarith [min_le_right τ₁ τ₂]) le_rfl).trans hu₀
  have hprob := isProbabilityMeasure_densAt hf₀ hsol ht
  have : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH0 : 0 ≤ H := (shiftRegime_H_pos hR).le
  have hin : ∀ (S : Finset (Fin N)) (x : Fin N), x ∈ S → x ∉ keep \ S := fun S x hx h =>
    (Finset.mem_sdiff.1 h).2 hx
  have hsrcS : ∀ S : Finset (Fin N), S.card ≤ 10 → (keep \ (keep \ S)).card ≤ 10 := by
    intro S hS
    refine (Finset.card_le_card fun x hx => ?_).trans hS
    by_contra hxS
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx).1, hxS⟩)
  have hp1 : ∀ p : Fin N × Fin N, p.1 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inl rfl)
  have hp2 : ∀ p : Fin N × Fin N, p.2 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inr rfl)
  refine le_of_le_of_eq (sum_intersecting_le Pr _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_)
    (by rw [Fintype.card_fin])
  · intro p hp q hq hD hqp hqs
    obtain ⟨hp12, -, -⟩ := hPr p hp
    obtain ⟨hq12, -, -⟩ := hPr q hq
    set S := pairSet p ∪ pairSet q with hSd
    have hsh : q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2 := by
      obtain ⟨a, ha, haq⟩ := Finset.not_disjoint_iff.1 hD
      rcases mem_pairSet.1 ha with h' | h' <;> rcases mem_pairSet.1 haq with h'' | h''
      · exact Or.inl (h''.symm.trans h')
      · exact Or.inr (Or.inr (Or.inl (h''.symm.trans h')))
      · exact Or.inr (Or.inl (h''.symm.trans h'))
      · exact Or.inr (Or.inr (Or.inr (h''.symm.trans h')))
    have hnot : ¬ ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) := by
      rintro (⟨h', h''⟩ | ⟨h', h''⟩)
      · exact hqp (Prod.ext h' h'')
      · exact hqs (Prod.ext h' h'')
    have hS4 : S.card ≤ 10 :=
      (Finset.card_union_le _ _).trans (by linarith [card_pairSet_le p, card_pairSet_le q])
    have hb1 := h1 N ((le_max_left _ _).trans hN) H M hR t ht b hb (keep \ S) p.1 p.2 q.1 q.2 hp12 hq12 hsh
      hnot (hin S _ (Finset.mem_union_left _ (hp1 p))) (hin S _ (Finset.mem_union_left _ (hp2 p)))
      (hin S _ (Finset.mem_union_right _ (hp1 q))) (hin S _ (Finset.mem_union_right _ (hp2 q))) keep
      (hsrcS S hS4) ζ hζ r hrp hr1 h hh ξ hξ P hP I₂ Achoice scoreAt orient Ab hAb u₀ hw₁ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb1.trans ?_))
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top (by norm_num)
          (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (measure_ne_top _ _)⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG
  · intro p hp q hq hqs
    obtain ⟨hp12, -, -⟩ := hPr p hp
    have hq' : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := by
      rcases hqs with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS2 : (pairSet p).card ≤ 10 := (card_pairSet_le p).trans (by norm_num)
    have hb2 := h2 N ((le_max_right _ _).trans hN) H M hR t ht b hb (keep \ pairSet p) p.1 p.2 q.1 q.2 hp12 hq'
      (hin _ _ (hp1 p)) (hin _ _ (hp2 p)) keep (hsrcS _ hS2) ζ hζ r hrp hr1 h hh ξ hξ P hP I₂ Achoice scoreAt
      orient Ab hAb u₀ hw₂ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb2.trans ?_))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
