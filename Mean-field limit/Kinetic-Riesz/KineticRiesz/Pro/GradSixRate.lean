module

public import KineticRiesz.Pro.GradSixClean
public import KineticRiesz.Impl.LaneC.PropGradientRemoveJ
public import KineticRiesz.Impl.LaneC.PropGradientInterQEndU

/-! # G6-Q. The full removal rate.

Extend the disjoint-pair summation in PropGradientRemoveJ. The two hit
windows have length at most h and the joining edge has length at most H.
The deterministic Afield bound occurs only in the exceptional term.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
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
include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
theorem qPair_removal_rate_zd (hd35 : 3 ≤ d ∧ d ≤ 5) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ CA : ℝ, 0 < CA ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep src : Finset (Fin N), (src \ keep).card ≤ 6 →
      ∀ del : Finset (Fin N), (∀ k ∈ keep, k ∉ del) → ∀ Zfix : Config d N,
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ scoreAt : Bool,
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
        (∀ u z, ‖P u z‖ ≤ 1) → ∀ orient : Bool,
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool), (∀ k ∈ I₂, k ∉ del) →
      (∀ p ∈ Pr, p.1 ∉ I₂ ∧ p.2 ∉ I₂) →
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t → t - u₀ ≤ h →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (|∫ Y, (qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2 -
              qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet q) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2) *
              qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| +
            |∫ Y, qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet q) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2 *
              (qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2 -
                qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet p) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2)
              ∂densAtN f t N|) ≤
        C * (Acal d e N r * h ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) / r) ^ 2 * (h * H / (N * r)) +
          C * (Acal d e N r * h ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) / r) ^ 2 * ((h * H / (N * r)) *
            ((1 + (max K₀ 0 / Real.log 2 * Real.log N + 2) * M ^ (-alpha d e)) *
              (b⁻¹ ^ 2 * afieldBndU CA K₀ δ H M (alpha d e) N ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal)) / (r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) := by

  obtain ⟨τ₀,hτ₀,hraw⟩ := q_rem_term_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT hψ
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨CA,hCA,hAn⟩ := Afield_norm_le hd hs hK2 hKb hχ hw hsol hαs hr₀
  obtain ⟨C₀',hC₀',N₀,hterm⟩ := hraw r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨CA,hCA,16 * C₀', by positivity, N₀, fun N hN H M hR t ht b hb keep src hsrc del hkd Zfix Pr hPr ζ hζ scoreAt r hrp hr1 h hh
    ξ hξm hξ P hPm hPnorm orient I₂ Achoice hI₂D hI u₀ hu₀ hu₀t htuh => ?_⟩
  set Ab : ℝ := afieldBndU CA K₀ δ H M (alpha d e) N with hAbd
  have hAb : ∀ (Z : Config d N) (m n : Fin N),
      ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab := fun Z m n =>
    hAn κ K₀ δ H M N hκ hR t ht I₂ Z m n Achoice
  have hM : 0 < M := shiftRegime_M_pos hR
  have hN2 : (2 : ℝ) ≤ N := hR.1
  have hMH : M ≤ H := hR.2.2.2.2.2.2.1
  have hH0 : 0 < H := hM.trans_le hMH
  have hN2' : 2 ≤ N := by exact_mod_cast hN2
  have hX0 : 0 ≤ t - u₀ := by linarith

  have hV0 : 0 ≤ t - max (t-H) 0 := sub_nonneg.mpr (max_le (by linarith) ht.1)
  have hVH : t - max (t-H) 0 ≤ H := by linarith [le_max_left (t-H) (0:ℝ)]
  set Zq : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e) with hZq
  have hZ0 : 0 < Zq := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hH0 _)
  have hprob : IsProbabilityMeasure (densAtN f t N) := by
    have := isProbabilityMeasure_densAt hf₀ hsol ht
    unfold densAtN; infer_instance
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μk := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y} with hμk
  set β : ℝ := b⁻¹ ^ 2 * Ab ^ 2 * μk.toReal with hβ
  have hβ0 : 0 ≤ β := by positivity
  set Wn : ℝ := 1 + (max K₀ 0 / Real.log 2 * Real.log N + 2) * M ^ (-alpha d e) with hWn
  have hWn0 : 0 ≤ Wn := by
    have : 0 ≤ max K₀ 0 / Real.log 2 * Real.log N := mul_nonneg (div_nonneg (le_max_right _ _) hl2.le) hlogN
    have h2 : 0 ≤ M ^ (-alpha d e) := Real.rpow_nonneg hM.le _
    rw [hWn]
    positivity
  set E : ℝ := ((N : ℝ) - 1)⁻¹ with hE
  have hE0 : 0 ≤ E := inv_nonneg.2 (by linarith)
  have hRr : 0 < r ^ d := pow_pos hrp d
  have hrho2 : 0 < r ^ (-(1 + s)) := Real.rpow_pos_of_pos hrp _
  set Tb : ℝ := C₀' * E ^ 3 * (t - u₀) ^ 3 * (t - max (t-H) 0) * h ^ 2 * r ^ (-(5 + 2 * s)) * ((r ^ d) ^ 2 * Zq ^ 2 + Wn * β) with hTb
  have hrr0 : 0 ≤ r ^ (-(5 + 2 * s)) := Real.rpow_nonneg hrp.le _
  have hTb0 : 0 ≤ Tb := by
    rw [hTb]
    have hh0 : 0 ≤ h⁻¹ := inv_nonneg.2 hh.le
    positivity
  -- one disjoint pair of pairs
  have hpair : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) →
      |∫ Y, (qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2 -
              qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet q) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2) *
              qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| +
            |∫ Y, qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet q) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2 *
              (qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2 -
                qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet p) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2)
              ∂densAtN f t N| ≤ 2 * Tb := by
    intro p hp q hq hpq
    obtain ⟨hp12, hp1, hp2⟩ := hPr p hp
    obtain ⟨hq12, hq1, hq2⟩ := hPr q hq
    set ext : Finset (Fin N) := keep \ (pairSet p ∪ pairSet q) with hext
    have hpq' : ∀ a ∈ pairSet p, ∀ b' ∈ pairSet q, a ≠ b' := fun a ha b' hb' hab =>
      Finset.disjoint_left.1 hpq ha (hab ▸ hb')
    have hP1 : p.1 ∈ pairSet p := mem_pairSet.2 (Or.inl rfl)
    have hP2 : p.2 ∈ pairSet p := mem_pairSet.2 (Or.inr rfl)
    have hQ1 : q.1 ∈ pairSet q := mem_pairSet.2 (Or.inl rfl)
    have hQ2 : q.2 ∈ pairSet q := mem_pairSet.2 (Or.inr rfl)
    have hik : p.1 ≠ q.1 := hpq' _ hP1 _ hQ1
    have hil : p.1 ≠ q.2 := hpq' _ hP1 _ hQ2
    have hjk : p.2 ≠ q.1 := hpq' _ hP2 _ hQ1
    have hjl : p.2 ≠ q.2 := hpq' _ hP2 _ hQ2
    have hnE : ∀ a ∈ pairSet p ∪ pairSet q, a ∉ ext := fun a ha hae => (Finset.mem_sdiff.1 hae).2 ha
    have hp1E : p.1 ∉ ext := hnE _ (Finset.mem_union_left _ hP1)
    have hp2E : p.2 ∉ ext := hnE _ (Finset.mem_union_left _ hP2)
    have hq1E : q.1 ∉ ext := hnE _ (Finset.mem_union_right _ hQ1)
    have hq2E : q.2 ∉ ext := hnE _ (Finset.mem_union_right _ hQ2)
    have hedel : ∀ k ∈ ext, k ∉ del := fun k hk => hkd k (Finset.mem_sdiff.1 hk).1
    have hcard : (src \ ext).card ≤ 10 := by
      have hsub : src \ ext ⊆ (src \ keep) ∪ (pairSet p ∪ pairSet q) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        by_cases hxk : x ∈ keep
        · refine Finset.mem_union_right _ ?_
          by_contra hxU
          exact hx.2 (Finset.mem_sdiff.2 ⟨hxk, hxU⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx.1, hxk⟩)
      calc (src \ ext).card ≤ ((src \ keep) ∪ (pairSet p ∪ pairSet q)).card := Finset.card_le_card hsub
        _ ≤ (src \ keep).card + (pairSet p ∪ pairSet q).card := Finset.card_union_le _ _
        _ ≤ 6 + 4 := by
          refine add_le_add hsrc ?_
          exact (Finset.card_union_le _ _).trans (add_le_add (card_pairSet_le p) (card_pairSet_le q))
        _ = 10 := by norm_num
    have hcard2 : ∀ S : Finset (Fin N), ((src \ S) \ ext).card ≤ 10 := fun S =>
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl _))).trans hcard
    have hbad : (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal ≤ μk.toReal := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      intro Y hY hgood
      exact hY (goodEvent_mono hN2' hH0.le hM ht.1 Finset.sdiff_subset hgood)
    have hbound : ENNReal.ofReal (C₀' * E ^ 3 * (t - u₀) ^ 3 * (t - max (t-H) 0) * h ^ 2 * r ^ (-(5 + 2 * s)) *
          ((r ^ d) ^ 2 * Zq ^ 2 + Wn * (b⁻¹ ^ 2 * Ab ^ 2 *
            (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal))) ≤ ENNReal.ofReal Tb := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hh0 : 0 ≤ h⁻¹ := inv_nonneg.2 hh.le
      have hb2 : 0 ≤ b⁻¹ ^ 2 * Ab ^ 2 := by positivity
      have h1 : Wn * (b⁻¹ ^ 2 * Ab ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal) ≤ Wn * β :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad hb2) hWn0
      have hP : 0 ≤ C₀' * E ^ 3 * (t - u₀) ^ 3 * (t - max (t-H) 0) * h ^ 2 * r ^ (-(5 + 2 * s)) := by positivity
      rw [hTb]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hP
    have h1 := hterm N hN H M hR t ht b hb ext del hedel Zfix I₂ Achoice Ab hAb hI₂D p.1 p.2 q.1 q.2 hp12 hq12 hik hil hjk hjl hp1E hp2E
      hq1E hq2E (hkd _ hp1) (hkd _ hp2) (hkd _ hq1) (hkd _ hq2) (hI p hp).1 (hI p hp).2 (hI q hq).1 (hI q hq).2 ζ hζ scoreAt src src hcard hcard r hrp hr1
      h hh ξ hξm hξ P hPm hPnorm orient u₀ hu₀ hu₀t
    have h2 := hterm N hN H M hR t ht b hb ext del hedel Zfix I₂ Achoice Ab hAb hI₂D q.1 q.2 p.1 p.2 hq12 hp12 (Ne.symm hik)
      (Ne.symm hjk) (Ne.symm hil) (Ne.symm hjl) hq1E hq2E hp1E hp2E (hkd _ hq1) (hkd _ hq2) (hkd _ hp1)
      (hkd _ hp2) (hI q hq).1 (hI q hq).2 (hI p hp).1 (hI p hp).2 ζ hζ scoreAt src (src \ {q.1, q.2}) hcard (hcard2 _) r hrp hr1 h hh ξ hξm hξ P hPm hPnorm orient u₀ hu₀ hu₀t
    exact removal_pair_abs_le (densAtN f t N)
      (fun S i j Y => qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf S ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) i j) src p q Tb
      hTb0 (h1.trans hbound) (h2.trans hbound)
  -- sum over the pairs of pairs
  have hcardPr : (Pr.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Pr.card ≤ N * N := by
      have := Finset.card_le_univ Pr
      simpa [Fintype.card_prod] using this
    have : (Pr.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul] at this
    rw [sq]
    exact this
  have hsum : ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
      (|∫ Y, (qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2 -
              qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet q) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2) *
              qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| +
            |∫ Y, qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet q) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) p.1 p.2 *
              (qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2 -
                qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ pairSet p) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) q.1 q.2)
              ∂densAtN f t N|) ≤ 2 * (N : ℝ) ^ 4 * Tb := by
    calc _ ≤ ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)), 2 * Tb :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
            hpair p hp q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2
      _ = ∑ p ∈ Pr, ((Pr.filter (fun q => Disjoint (pairSet p) (pairSet q))).card : ℝ) * (2 * Tb) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Pr, (Pr.card : ℝ) * (2 * Tb) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (mul_nonneg (by norm_num) hTb0)
      _ = (Pr.card : ℝ) * ((Pr.card : ℝ) * (2 * Tb)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (2 * Tb)) := by
          have h0 : 0 ≤ (Pr.card : ℝ) := Nat.cast_nonneg _
          have h2 : (Pr.card : ℝ) * (2 * Tb) ≤ (N : ℝ) ^ 2 * (2 * Tb) :=
            mul_le_mul_of_nonneg_right hcardPr (mul_nonneg (by norm_num) hTb0)
          calc (Pr.card : ℝ) * ((Pr.card : ℝ) * (2 * Tb)) ≤ (Pr.card : ℝ) * ((N : ℝ) ^ 2 * (2 * Tb)) :=
                mul_le_mul_of_nonneg_left h2 h0
            _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (2 * Tb)) :=
                mul_le_mul_of_nonneg_right hcardPr (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hTb0))
      _ = 2 * (N : ℝ) ^ 4 * Tb := by ring
  refine hsum.trans ?_
  -- the rate algebra
  have hEN : E * N ≤ 2 := by
    rw [hE]; exact inv_sub_one_mul_le_two hN2
  have hhH : 0 ≤ h * H := by positivity

  have hX4 : (t - u₀) ^ 3 * (t - max (t-H) 0) / h ^ 2 ≤ h * H := by
    rw [div_le_iff₀ (sq_pos_of_pos hh)]
    refine (mul_le_mul (pow_le_pow_left₀ hX0 htuh 3) hVH hV0 (by positivity)).trans (le_of_eq ?_)
    ring
  have hrrs : r ^ (-(5 + 2 * s)) = (r ^ (-(1 + s))) ^ 2 * r⁻¹ * r⁻¹ * r⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le, ← Real.rpow_neg_one, ← Real.rpow_add hrp,
      ← Real.rpow_add hrp, ← Real.rpow_add hrp]
    congr 1
    push_cast
    ring
  have hAc := rem_D_le_Acal (d := d) (s := s) (e := e) hαs (N := (N : ℝ)) (by linarith) hrp (by linarith)
  have hAc' : (N:ℝ) * (r ^ d * Zq) * (r ^ (-(1+s)) * h ^ 2 / r) ≤ Acal d e N r * h ^ 2 * Zq / r := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAc (sq_nonneg h)) hZ0.le) hrp.le)
    ring
  have hfin := rem_rate_algebra (N := (N : ℝ)) (r := r) (R := r ^ d * Zq) (rho2 := r ^ (-(1 + s)) * h ^ 2 / r) (hH := h * H)
    (X4 := (t - u₀) ^ 3 * (t - max (t-H) 0) / h ^ 2) (E := E) (Ac := Acal d e N r * h ^ 2 * Zq / r)
    (C0 := C₀') (W := Wn * β) hN2 hrp (by positivity) (by positivity) hhH hX4 (by positivity) hEN hE0 hAc'
    hC₀' (mul_nonneg hWn0 hβ0)
  refine le_trans (le_of_eq ?_) hfin
  rw [hTb, hrrs]
  field_simp
  <;> ring

#print axioms qPair_removal_rate_zd

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
