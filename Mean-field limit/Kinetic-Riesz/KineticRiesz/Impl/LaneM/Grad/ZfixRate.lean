module

public import KineticRiesz.Impl.LaneM.Grad.ZfixPair
public import KineticRiesz.Impl.LaneC.PropGradientInterCount2
public import KineticRiesz.Impl.LaneC.PropGradientInterRate2

/-!
# prop:gradient, G5-T `retain` clause, part 4: intersecting pair sum and closed rate in `Zdel` form

Author M (Lane M); copied from B's v2 `PropGradientInterCount2.tPair_intersecting_le` and
`PropGradientInterRate2.tPair_intersecting_rate` (queued R320). These are the T-half bounds of G5 in the frozen
`retain`/`Zfix` form: the pair terms are evaluated at `zdMap del Zfix Y = fun k => if k ∈ del then Zfix k else Y k`
(see `zdMap_eq_frozen` in ZfixGen), `src` is arbitrary with `(src \ keep).card ≤ 6` (frozen: `src = univ` or `keep`,
`del = univ \ keep`, `del.card ≤ 2`), the pairs lie in `keep`, `keep ∩ del = ∅`. Constants `Cσ₁ Cσ₂ C₁ C₂ N₀` (resp.
`C N₀`) are obtained before `N`, `H`, `M`, `del`, `Zfix`. The bad event is the one of B's chain (good event of `keep` at
the integration variable), unchanged. Source l.2501-2502, l.2519-2550.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux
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
    {r₀ : ℝ} (hr₀ : 0 < r₀)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `T_ξ`, `Zdel` form (the `hA` input of `integral_sq_sum_le`).** Over pairs of distinct labels of `keep`,
`∑_p ∑_{q ∩ p ≠ ∅} |E T_p(Zdel) T_q(Zdel)| ≤ |Pr| (4N B₁ + 2 B₂)` as `tPair_intersecting_le`; the deleted labels
`del` (disjoint from `keep`) are held at `Zfix`, and the shift sources `src` need only satisfy
`(src \ keep).card ≤ 6`. -/
theorem tPair_intersecting_le_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cσ₁ : ℝ, 0 ≤ Cσ₁ ∧ ∃ Cσ₂ : ℝ, 0 ≤ Cσ₂ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep src : Finset (Fin N), (src \ keep).card ≤ 6 →
      ∀ del : Finset (Fin N), (∀ k ∈ keep, k ∉ del) → ∀ Zfix : Config d N,
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) p.1 p.2 *
            tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| ≤
        (Pr.card : ℝ) * (4 * N *
            (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              ENNReal.ofReal (t - u₀) ^ 2 *
              (2 * (ENNReal.ofReal (C₁ * r ^ (2 * d)) + ENNReal.ofReal (b⁻¹ ^ 2) *
                densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}))).toReal +
          2 * (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C₂ * r ^ d * (2 * Real.pi * r)) +
                ENNReal.ofReal (t - u₀) ^ 2 * (ENNReal.ofReal (b⁻¹ ^ 2) *
                  densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y})))).toReal) := by
  obtain ⟨Cσ₁, hCσ₁, C₁, hC₁, N₁, h1⟩ := tPair_pair_one_shared_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  obtain ⟨Cσ₂, hCσ₂, C₂, hC₂, N₂, h2⟩ := tPair_pair_two_shared_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  refine ⟨Cσ₁, hCσ₁, Cσ₂, hCσ₂, C₁, hC₁, C₂, hC₂, max N₁ N₂, fun N hN H M hR t ht b hb keep src hsrc del hdel Zfix Pr
    hPr r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t => ?_⟩
  have hprob := isProbabilityMeasure_densAt hf₀ hsol ht
  have : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH0 : 0 ≤ H := (KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR).le
  have hin : ∀ (S : Finset (Fin N)) (x : Fin N), x ∈ S → x ∉ keep \ S := fun S x hx h =>
    (Finset.mem_sdiff.1 h).2 hx
  have hsrcS : ∀ S : Finset (Fin N), S.card ≤ 4 → (src \ (keep \ S)).card ≤ 10 := by
    intro S hS
    have hsub : src \ (keep \ S) ⊆ (src \ keep) ∪ S := by
      intro x hx
      obtain ⟨hxs, hxk⟩ := Finset.mem_sdiff.1 hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxs, fun hk => hxk (Finset.mem_sdiff.2 ⟨hk, hxS⟩)⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hdelS : ∀ S : Finset (Fin N), ∀ k ∈ keep \ S, k ∉ del := fun S k hk =>
    hdel k (Finset.mem_sdiff.1 hk).1
  have hp1 : ∀ p : Fin N × Fin N, p.1 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inl rfl)
  have hp2 : ∀ p : Fin N × Fin N, p.2 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inr rfl)
  refine le_of_le_of_eq (sum_intersecting_le Pr _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_)
    (by rw [Fintype.card_fin])
  · intro p hp q hq hD hqp hqs
    obtain ⟨hp12, hp1k, hp2k⟩ := hPr p hp
    obtain ⟨hq12, hq1k, hq2k⟩ := hPr q hq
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
    have hS4 : S.card ≤ 4 :=
      (Finset.card_union_le _ _).trans (by linarith [card_pairSet_le p, card_pairSet_le q])
    have hb1 := h1 N ((le_max_left _ _).trans hN) H M hR t ht b hb (keep \ S) del (hdelS S) Zfix p.1 p.2 q.1 q.2
      hp12 hq12 hsh hnot (hin S _ (Finset.mem_union_left _ (hp1 p))) (hin S _ (Finset.mem_union_left _ (hp2 p)))
      (hin S _ (Finset.mem_union_right _ (hp1 q))) (hin S _ (Finset.mem_union_right _ (hp2 q)))
      (hdel _ hp1k) (hdel _ hp2k) (hdel _ hq1k) (hdel _ hq2k) src (hsrcS S hS4) r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb1.trans ?_))
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top (by norm_num)
          (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (measure_ne_top _ _)⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG
  · intro p hp q hq hqs
    obtain ⟨hp12, hp1k, hp2k⟩ := hPr p hp
    have hq' : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := by
      rcases hqs with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS2 : (pairSet p).card ≤ 4 := (card_pairSet_le p).trans (by norm_num)
    have hb2 := h2 N ((le_max_right _ _).trans hN) H M hR t ht b hb (keep \ pairSet p) del (hdelS _) Zfix p.1 p.2
      q.1 q.2 hp12 hq' (hin _ _ (hp1 p)) (hin _ _ (hp2 p)) (hdel _ hp1k) (hdel _ hp2k) src (hsrcS _ hS2) r hrp hr1
      h hh ξ hξ u₀ hu₀ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb2.trans ?_))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG



include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `T_ξ`, `Zdel` form, closed rate (l.2536-2550).** On the window `t - u₀ ≤ h`:
`∑_p ∑_{q ∩ p ≠ ∅} |E T_p(Zdel) T_q(Zdel)| ≤ C 𝒜² (1/N + 1/(N² r^{d-1} h)) + C 𝒜² b⁻² P(bad)/(N r^{2d})`, the frozen
`retain`/`Zfix` form (`Zfix` arbitrary, `del` disjoint from `keep`, `src` with `(src \ keep).card ≤ 6`). -/
theorem tPair_intersecting_rate_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep src : Finset (Fin N), (src \ keep).card ≤ 6 →
      ∀ del : Finset (Fin N), (∀ k ∈ keep, k ∉ del) → ∀ Zfix : Config d N,
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t → t - u₀ ≤ h →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) p.1 p.2 *
            tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| ≤
        C * Acal d e N r ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
          C * Acal d e N r ^ 2 * (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal /
            (N * (r ^ d) ^ 2)) := by
  obtain ⟨Cσ₁, hCσ₁, Cσ₂, hCσ₂, C₁, hC₁, C₂, hC₂, N₀, hmain⟩ := tPair_intersecting_le_zd hd hs hK2 hKb hr hχ hw hf₀
    hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  set K₁ := Cσ₁ * (CK * 2 ^ (1 + s)) with hK₁
  set K₂ := Cσ₂ * (CK * 2 ^ (1 + s)) with hK₂
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  refine ⟨32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2, by positivity, N₀,
    fun N hN H M hR t ht b hb keep src hsrc del hdel Zfix Pr hPr r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t hτh => ?_⟩
  have hb0 := hmain N hN H M hR t ht b hb keep src hsrc del hdel Zfix Pr hPr r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hR.1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hRpos : 0 < r ^ d := pow_pos hrp d
  have hτ0 : 0 ≤ t - u₀ := by linarith
  set μb := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y} with hμb
  have hμb_ne : μb ≠ ⊤ := by
    have : IsProbabilityMeasure (densAtN f t N) := by
      have := isProbabilityMeasure_densAt hf₀ hsol ht
      unfold densAtN; infer_instance
    exact measure_ne_top _ _
  have hc : ∀ Cσ : ℝ, ((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))) =
      ((N : ℝ) - 1)⁻¹ * (Cσ * (CK * 2 ^ (1 + s)) * (N * r ^ d * r ^ (-(1 + s))) / (N * r ^ d * h)) := by
    intro Cσ
    field_simp
  have hr2d : r ^ (2 * d) = (r ^ d) ^ 2 := pow_mul' r 2 d
  have hE1 : (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              ENNReal.ofReal (t - u₀) ^ 2 *
              (2 * (ENNReal.ofReal (C₁ * r ^ (2 * d)) + ENNReal.ofReal (b⁻¹ ^ 2) * μb))).toReal =
      (((N : ℝ) - 1)⁻¹ * (K₁ * (N * r ^ d * r ^ (-(1 + s))) / (N * r ^ d * h))) ^ 2 * (t - u₀) ^ 2 *
        (2 * (C₁ * (r ^ d) ^ 2 + b⁻¹ ^ 2 * μb.toReal)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμb_ne),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hτ0,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg _), hc, hr2d]
    simp only [hK₁, ENNReal.toReal_ofNat]
  have hE2 : (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C₂ * r ^ d * (2 * Real.pi * r)) +
                ENNReal.ofReal (t - u₀) ^ 2 * (ENNReal.ofReal (b⁻¹ ^ 2) * μb)))).toReal =
      (((N : ℝ) - 1)⁻¹ * (K₂ * (N * r ^ d * r ^ (-(1 + s))) / (N * r ^ d * h))) ^ 2 *
        (2 * ((t - u₀) * (C₂ * r ^ d * (2 * Real.pi * r)) + (t - u₀) ^ 2 * (b⁻¹ ^ 2 * μb.toReal))) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμb_ne)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hτ0,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg _), hc]
    simp only [hK₂, ENNReal.toReal_ofNat]
  have hcard : (Pr.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := Finset.card_le_univ Pr
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [sq]; exact_mod_cast this
  have hqN : ((N : ℝ) - 1)⁻¹ * N ≤ 2 := by
    rw [inv_mul_le_iff₀ hN1]; linarith
  have hDA : N * r ^ d * r ^ (-(1 + s)) ≤ Acal d e N r :=
    rate_D_le_Acal hαs hN0.le hrp (by linarith)
  have hD0 : 0 ≤ N * r ^ d * r ^ (-(1 + s)) := by positivity
  refine hb0.trans ?_
  rw [hE1, hE2]
  refine (g5_rate_real (Nat.pos_iff_ne_zero.1 (by omega)) (by linarith) hcard (inv_nonneg.2 hN1.le) hqN hh
    hτ0 hτh hC₁ hC₂ hrp rfl (sq_nonneg _) ENNReal.toReal_nonneg).trans ?_
  have hX1 : 0 ≤ 1 / (N : ℝ) + 1 / (N ^ 2 * r ^ (d - 1) * h) := by positivity
  have hX2 : 0 ≤ b⁻¹ ^ 2 * μb.toReal / (N * (r ^ d) ^ 2) := by positivity
  have hC0 : 0 ≤ 32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2 := by positivity
  have hsq := pow_le_pow_left₀ hD0 hDA 2
  gcongr


end Regular

end KineticRiesz.Impl.LaneM.Grad
