module

public import KineticRiesz.Impl.LaneC.PropGradientFineZfix

/-!
# prop:gradient G13, T conjunct, part T2 (author E, reviewer C): the disjoint-pair mean term

Source l.2587-2647. In the G4 decomposition of `E[T_ξ(Zdel)²]` (`integral_sq_sum_le`), the disjoint-pair term is
`∫ E[F_p⁻ | ℱ_p]² dZ` with `F_p⁻ = tPair` with sources `src \ q` at `zdMap del Zfix ·`. On the good event of `keep`
(hence of `keep \ p`, `goodEvent_mono`) the conditional mean is `≤ C (N-1)⁻¹ r^{d-α} (h² + b^{3/2})` (F9,
`fine_cmean_zd_le`); on the bad event it is at most the deterministic sup of the pair term (`tPair_abs_le`, `abs_cmean_le`).
So `∫ cmean² ≤ (C (N-1)⁻¹ r^{d-α} (h² + b^{3/2}))² + sup² · P(bad)`. Frozen setting: `keep = univ \ del`, `src = univ` or `keep`,
`del.card ≤ 2`, pairs in `keep`; here only `keep ∩ del = ∅` and `src ⊆ keep ∪ del` are used.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

section Main

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- **G13-T, T2.** The second moment of the conditional mean of a removed pair term (deleted labels at `Zfix`). -/
theorem tasm_mean_le (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ κ K₀ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N₀ : ℕ,
      ∀ (h M : ℝ) (N : ℕ), N₀ ≤ N → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ keep src del : Finset (Fin N), (∀ k ∈ keep, k ∉ del) → src ⊆ keep ∪ del →
      del.card ≤ 2 → ∀ Zfix : Config d N, ∀ p q : Fin N × Fin N, p.1 ≠ p.2 → p.1 ∈ keep → p.2 ∈ keep →
      ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Ioc (0 : ℝ) 1, ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∫ Z, cmean (fun _ : Fin N => densAt f t) (pairSet p)
          (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
            (zdMap del Zfix Y) p.1 p.2) Z ^ 2 ∂densAtN f t N ≤
        (C * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ))) ^ 2 +
          (((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - max (t - h) 0) *
            (Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))))) ^ 2 *
            (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ h M Zf t keep Y}).toReal := by
  obtain ⟨C, hC, hF9⟩ := fine_cmean_zd_le hd hd35 hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ hαs hr₀ hr₀d
  obtain ⟨Cs, hCs0, hCs⟩ := tPair_abs_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨C, hC, Cs, hCs0, fun κ K₀ hκ δ hδ0 hδ1 => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hF9 κ K₀ hκ δ hδ0 hδ1
  refine ⟨N₀, fun h M N hN hR t ht keep src del hkd hsrc hdel Zfix p q hp hp1 hp2 r hrr b hb ξ hξm hξ => ?_⟩
  obtain ⟨hN2, hM0, hh, -, -, -, -, -⟩ := regime_basic hκ hR
  have hN2' : 2 ≤ N := by exact_mod_cast hN2
  have hu₀0 : 0 ≤ max (t - h) 0 := le_max_right _ _
  have hu₀t : max (t - h) 0 ≤ t := max_le (by linarith) ht.1
  have hprob : IsProbabilityMeasure (densAtN f t N) := by
    have := isProbabilityMeasure_densAt hf₀ hsol ht
    unfold densAtN; infer_instance
  have hprob1 : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  set G : ℝ := C * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) with hG
  set B : ℝ := ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - max (t - h) 0) *
    (Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) with hB
  set bad : Set (Config d N) := {Y | ¬ GoodEvent 1 e r₀ δ h M Zf t keep Y} with hbad
  set S : Set (Config d N) := toMeasurable (densAtN f t N) bad with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hpt : ∀ Z : Config d N, cmean (fun _ : Fin N => densAt f t) (pairSet p)
      (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
        (zdMap del Zfix Y) p.1 p.2) Z ^ 2 ≤ G ^ 2 + B ^ 2 * S.indicator (fun _ => (1 : ℝ)) Z := by
    intro Z
    have hind0 : 0 ≤ S.indicator (fun _ => (1 : ℝ)) Z := indicator_nonneg (fun _ _ => zero_le_one) Z
    by_cases hg : GoodEvent 1 e r₀ δ h M Zf t keep Z
    · have hext : GoodEvent 1 e r₀ δ h M Zf t (keep \ pairSet p) Z :=
        goodEvent_mono hN2' hh.le hM0 ht.1 Finset.sdiff_subset hg
      have hp1d : p.1 ∉ del := hkd _ hp1
      have hp2d : p.2 ∉ del := hkd _ hp2
      have hES : ∀ k ∈ keep \ pairSet p, k ∉ pairSet p := fun k hk => (Finset.mem_sdiff.1 hk).2
      have hED : ∀ k ∈ keep \ pairSet p, k ∉ del := fun k hk => hkd k (Finset.mem_sdiff.1 hk).1
      have hsub : src \ pairSet q ⊆ (keep \ pairSet p) ∪ (pairSet p ∪ del) := by
        intro k hk
        have hks := hsrc (Finset.mem_sdiff.1 hk).1
        simp only [Finset.mem_union, Finset.mem_sdiff] at hks ⊢
        tauto
      have h1 := hN₀ h M N hN hR t ht (keep \ pairSet p) (src \ pairSet q) del Z Zfix p hp hp1d hp2d hdel
        hES hED hsub hext r hrr b hb ξ hξm hξ
      calc _ = |cmean (fun _ : Fin N => densAt f t) (pairSet p)
            (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
              (zdMap del Zfix Y) p.1 p.2) Z| ^ 2 := (sq_abs _).symm
        _ ≤ G ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hind0)
    · have hmem : Z ∈ S := subset_toMeasurable _ _ hg
      rw [indicator_of_mem hmem, mul_one]
      have h1 : |cmean (fun _ : Fin N => densAt f t) (pairSet p)
          (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
            (zdMap del Zfix Y) p.1 p.2) Z| ≤ B :=
        abs_cmean_le _ _ (fun Y => hCs r₀ M δ h (alpha d e) r b h (max (t - h) 0) t N (src \ pairSet q) ξ
          (zdMap del Zfix Y) p.1 p.2 hrr.1 hrr.2 hb.1 hh (by linarith) hξ ht hu₀0 hu₀t) Z
      calc _ = |cmean (fun _ : Fin N => densAt f t) (pairSet p)
            (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf (src \ pairSet q) ξ
              (zdMap del Zfix Y) p.1 p.2) Z| ^ 2 := (sq_abs _).symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  have hint : Integrable (fun Z : Config d N => G ^ 2 + B ^ 2 * S.indicator (fun _ => (1 : ℝ)) Z)
      (densAtN f t N) :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hSm).const_mul _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun Z => sq_nonneg _) hint
    (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hSm).const_mul _),
    integral_const, integral_const_mul, integral_indicator_const _ hSm]
  simp only [smul_eq_mul, mul_one, measureReal_def, hS, measure_toMeasurable, measure_univ,
    ENNReal.toReal_one, one_mul]

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
