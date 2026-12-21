module

public import KineticRiesz.Impl.LaneC.PropGradientFineExport
public import KineticRiesz.Impl.LaneM.Grad.ZfixGood

/-!
# prop:gradient G7f, F9 (author E, reviewer C): the pair conditional mean with the deleted labels at `Zfix`

The frozen third-range clause of `prop_gradient` evaluates `T_ξ` at `zdMap del Zfix Z` (deleted labels held at `Zfix`;
`retain = true` keeps them as shift sources). For a pair `p` off `del`, the conditional mean of the substituted pair term is
the G7 conditional mean at the exterior `zdMap del Zfix Z` (M's `cmean_comp_zdMap`), and the good event with slack `2` there
comes from the slack-`1` good event of any `ext` disjoint from `p` and `del` (M's `goodEvent_two_resample_zd`, S2b
`good_add_sources`, `(pairSet p ∪ del).card ≤ 2 + 2 ≤ 10`). Then `fine_cmean_le` applies.
Quantifier order follows the frozen one: `C` before `κ, K₀` and `δ`; `N₀` after `δ`; `h, M, N` (regime as a hypothesis)
inside `∀ N ≥ N₀`.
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

/-- **G7f, `Zfix` form (F9).** For a pair `p` off the deleted labels (`del.card ≤ 2`), on the slack-`1` good event of any
`ext` disjoint from `p` and `del` with `src ⊆ ext ∪ (pairSet p ∪ del)`, the conditional mean of the pair term evaluated
at `zdMap del Zfix ·` is `≤ C (N-1)⁻¹ r^{d-α} (h² + b^{3/2})`, for every `Zfix`. -/
theorem fine_cmean_zd_le (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ K₀ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N₀ : ℕ,
      ∀ (h M : ℝ) (N : ℕ), N₀ ≤ N → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ ext src del : Finset (Fin N), ∀ Z Zfix : Config d N, ∀ p : Fin N × Fin N,
      p.1 ≠ p.2 → p.1 ∉ del → p.2 ∉ del → del.card ≤ 2 →
      (∀ k ∈ ext, k ∉ pairSet p) → (∀ k ∈ ext, k ∉ del) → src ⊆ ext ∪ (pairSet p ∪ del) →
      GoodEvent 1 e r₀ δ h M Zf t ext Z →
      ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Ioc (0 : ℝ) 1, ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      |cmean (fun _ : Fin N => densAt f t) (pairSet p)
          (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ
            (zdMap del Zfix Y) p.1 p.2) Z| ≤
        C * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hcm⟩ := fine_cmean_le hd hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ hαs hr₀
  refine ⟨C, hC, fun κ K₀ hκ δ hδ0 hδ1 => ?_⟩
  obtain ⟨N₁, h₁⟩ := hcm δ
  obtain ⟨N₂, h₂⟩ := goodEvent_two_resample_zd hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ r₀ hr₀
    hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  refine ⟨max N₁ N₂, fun h M N hN hR t ht ext src del Z Zfix p hp hp1 hp2 hdel hES hED hsub hg r hrr b hb ξ hξm hξ
    => ?_⟩
  have hSd : ∀ k ∈ pairSet p, k ∉ del := fun k hk => by
    rcases mem_pairSet.1 hk with h' | h' <;> rw [h'] <;> assumption
  have hcard : (pairSet p ∪ del).card ≤ 10 :=
    (Finset.card_union_le _ _).trans (by have := card_pairSet_le p; omega)
  have hG : ∀ Y : Config d N, GoodEvent 2 e r₀ δ h M Zf t src (resample (pairSet p) (zdMap del Zfix Z) Y) :=
    fun Y => h₂ N (le_of_max_le_right hN) h M hR t ht ext (pairSet p) del src Z Zfix Y hES hED hsub hcard hg
  refine (congrArg abs (cmean_comp_zdMap (fun _ : Fin N => densAt f t) hSd Zfix
    (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ Y p.1 p.2) Z)).trans_le ?_
  exact h₁ κ K₀ h M N (le_of_max_le_left hN) hκ hR t ht src (zdMap del Zfix Z) p hp r hrr b hb ξ hξm hξ hG

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
