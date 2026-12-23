module

public import KineticRiesz.Impl.LaneC.PropGradientTAsmMean
public import KineticRiesz.Impl.LaneM.Grad.ZfixRate
public import KineticRiesz.Impl.LaneC.PropGradientRemove

/-!
# prop:gradient G13, T conjunct, part T3a (author E, reviewer C): the second moment of `T_ξ(Zdel)`

Source l.2519-2647. `E[T_ξ(Zdel)²]` by the G4 decomposition (`integral_sq_sum_le`) over the ordered pairs of distinct labels
of `keep`: intersecting pairs `A` (M's `tPair_intersecting_rate_zd`, G5-T), disjoint pairs `|Pr|² Mm` with `Mm` the conditional
mean bound (T2, `tasm_mean_le`, from G7 F9) and the removal sum `R` (G6-T). Here `R` is an input (`hR` is exactly the `hR`
premise of `integral_sq_sum_le`, at the frozen pair terms); the T conjunct (T3) instantiates it with B's G6-T export.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The ordered pairs of distinct labels of `keep`, in the orientation of `Tfine` (`j ≠ i`). -/
def tasmPairs {N : ℕ} (keep : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (keep ×ˢ keep).filter (fun p => p.2 ≠ p.1)

theorem mem_tasmPairs {N : ℕ} {keep : Finset (Fin N)} {p : Fin N × Fin N} :
    p ∈ tasmPairs keep ↔ (p.1 ∈ keep ∧ p.2 ∈ keep) ∧ p.2 ≠ p.1 := by
  unfold tasmPairs; rw [Finset.mem_filter, Finset.mem_product]

theorem card_tasmPairs_le {N : ℕ} (keep : Finset (Fin N)) : ((tasmPairs keep).card : ℝ) ≤ (N : ℝ) ^ 2 := by
  have h1 : (tasmPairs keep).card ≤ (keep ×ˢ keep).card := Finset.card_filter_le _ _
  have h2 : keep.card ≤ N := by simpa using Finset.card_le_univ keep
  rw [Finset.card_product] at h1
  have h3 : (tasmPairs keep).card ≤ N * N := h1.trans (Nat.mul_le_mul h2 h2)
  have : ((tasmPairs keep).card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_mul] at this
  nlinarith

theorem sum_tasmPairs {N : ℕ} (keep : Finset (Fin N)) (F : Fin N → Fin N → ℝ) :
    ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i), F i j = ∑ p ∈ tasmPairs keep, F p.1 p.2 := by
  unfold tasmPairs
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]

section Main

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open Classical in
/-- **G13-T, T3a.** `E[T_ξ(Zdel)²] ≤ A + N⁴ Mm + R` with `A` from G5-T, `Mm` from G7 (T2) and `R` any bound of the removal
sum. Third range: `H = h`, `u₀ = max (t-h) 0`. -/
theorem tasm_sq_le (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ Cs : ℝ, 0 ≤ Cs ∧
      ∀ κ K₀ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ N₀ : ℕ,
      ∀ (h M : ℝ) (N : ℕ), N₀ ≤ N → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ keep src del : Finset (Fin N), (∀ k ∈ keep, k ∉ del) → src ⊆ keep ∪ del →
      (src \ keep).card ≤ 6 → del.card ≤ 2 → ∀ Zfix : Config d N,
      ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Ioc (0 : ℝ) 1, ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ R : ℝ, ∑ p ∈ tasmPairs keep, ∑ q ∈ (tasmPairs keep).filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (|∫ Y, (tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ (zdMap del Zfix Y) p.1 p.2 -
              tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
                (zdMap del Zfix Y) p.1 p.2) *
              tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2
              ∂densAtN f t N| +
            |∫ Y, tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
                (zdMap del Zfix Y) p.1 p.2 *
              (tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 -
                tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet p) ξ
                  (zdMap del Zfix Y) q.1 q.2) ∂densAtN f t N|) ≤ R →
      ∫ Z, Tfine K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf keep src ξ
          (fun k => if k ∈ del then Zfix k else Z k) ^ 2 ∂densAtN f t N ≤
        (C₁ * Acal d e N r ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
          C₁ * Acal d e N r ^ 2 * (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ h M Zf t keep Y}).toReal /
            (N * (r ^ d) ^ 2))) +
        (N : ℝ) ^ 4 * ((C₂ * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ))) ^ 2 +
          (((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - max (t - h) 0) *
            (Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))))) ^ 2 *
            (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ h M Zf t keep Y}).toReal) + R := by
  obtain ⟨C₂, hC₂, Cs, hCs, hmean⟩ := tasm_mean_le hd hd35 hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ hαs hr₀ hr₀d
  obtain ⟨Cb, -, hCb⟩ := tPair_abs_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨C₂, hC₂, Cs, hCs, fun κ K₀ hκ δ hδ0 hδ1 => ?_⟩
  obtain ⟨C₁, hC₁, N₁, hA⟩ := tPair_intersecting_rate_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d
    (K₀ := K₀) hκ hαs ha₀ hT hψ δ hδ0 hδ1
  obtain ⟨N₂, hM⟩ := hmean κ K₀ hκ δ hδ0 hδ1
  refine ⟨C₁, hC₁, max N₁ N₂, fun h M N hN hR t ht keep src del hkd hsrc hsk hdel Zfix r hrr b hb ξ hξm hξ R hRb
    => ?_⟩
  obtain ⟨hN2, hM0, hh, -, -, -, -, -⟩ := regime_basic hκ hR
  have hu₀0 : 0 ≤ max (t - h) 0 := le_max_right _ _
  have hu₀t : max (t - h) 0 ≤ t := max_le (by linarith) ht.1
  have htu₀ : t - max (t - h) 0 ≤ h := by have := le_max_left (t - h) 0; linarith
  have hprob1 : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  have hsum : ∀ Z : Config d N, Tfine K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf keep src ξ
      (fun k => if k ∈ del then Zfix k else Z k) = ∑ p ∈ tasmPairs keep,
        tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ (zdMap del Zfix Z) p.1 p.2 :=
    fun Z => (Tfine_zd_eq_sum_tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf keep src del ξ
      Zfix Z).trans (sum_tasmPairs keep fun i j =>
        tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ (zdMap del Zfix Z) i j)
  simp only [hsum]
  have hPr : ∀ p ∈ tasmPairs keep, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_tasmPairs.1 hp
    exact ⟨Ne.symm h3, h1, h2⟩
  have hmeas : ∀ (S : Finset (Fin N)) (i j : Fin N), Measurable fun Z : Config d N =>
      tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf S ξ (zdMap del Zfix Z) i j :=
    fun S i j => (measurable_tPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM0 ha₀.1 ha₀.2.1 hψ hb.1 δ h
      (alpha d e) hrr.1 h ht hu₀0 hu₀t S hξm i j).comp (measurable_zdMap del Zfix)
  set Bd : ℝ := ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - max (t - h) 0) *
    (Cb * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) with hBd
  have hbd : ∀ (S : Finset (Fin N)) (i j : Fin N) (Z : Config d N),
      |tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf S ξ (zdMap del Zfix Z) i j| ≤ Bd :=
    fun S i j Z => hCb r₀ M δ h (alpha d e) r b h (max (t - h) 0) t N S ξ (zdMap del Zfix Z) i j hrr.1 hrr.2 hb.1
      hh (by linarith) hξ ht hu₀0 hu₀t
  set Mm : ℝ := (C₂ * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ))) ^ 2 +
    (((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - max (t - h) 0) *
      (Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))))) ^ 2 *
      (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ h M Zf t keep Y}).toReal with hMm
  have hMm0 : 0 ≤ Mm := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
  have key := integral_sq_sum_le (fun _ : Fin N => densAt f t) (tasmPairs keep)
    (fun p Z => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ (zdMap del Zfix Z) p.1 p.2)
    (fun p q Z => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
      (zdMap del Zfix Z) p.1 p.2) Bd
    (fun p _ => hmeas src p.1 p.2) (fun p _ Z => hbd src p.1 p.2 Z)
    (fun p _ q _ _ => hmeas (src \ pairSet q) p.1 p.2) (fun p _ q _ _ Z => hbd (src \ pairSet q) p.1 p.2 Z)
    (fun p hp q hq hpq Z Y => by
      have hqd : ∀ k ∈ pairSet q, k ∉ del := fun k hk => by
        rcases mem_pairSet.1 hk with h' | h' <;> rw [h'] <;> exact hkd _ (by have := hPr q hq; tauto)
      have hp1 : p.1 ∉ pairSet q := Finset.disjoint_left.1 hpq (mem_pairSet.2 (Or.inl rfl))
      have hp2 : p.2 ∉ pairSet q := Finset.disjoint_left.1 hpq (mem_pairSet.2 (Or.inr rfl))
      show tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
          (zdMap del Zfix (resample (pairSet q) Z Y)) p.1 p.2 =
        tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Z) p.1 p.2
      rw [← resample_zdMap hqd Zfix Z Y]
      exact tPair_resample_sdiff K χ r₀ M δ h (alpha d e) f Zf ψ r b h (max (t - h) 0) t a₀ src (pairSet q) ξ hp1 hp2
        _ _)
    _ Mm R hMm0
    (hA N (le_of_max_le_left hN) h M hR t ht b hb.1 keep src hsk del hkd Zfix (tasmPairs keep) hPr r hrr.1 hrr.2 h hh
      ξ hξ (max (t - h) 0) le_rfl hu₀t htu₀)
    (fun p hp q _ _ => hM h M N (le_of_max_le_right hN) hR t ht keep src del hkd hsrc hdel Zfix p q (hPr p hp).1
      (hPr p hp).2.1 (hPr p hp).2.2 r hrr b hb ξ hξm hξ)
    hRb
  refine key.trans ?_
  have hcard : ((tasmPairs keep).card : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_tasmPairs_le keep) 2
    rw [← pow_mul] at this
    exact this
  gcongr

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
