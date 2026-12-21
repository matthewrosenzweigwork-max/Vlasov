module

public import KineticRiesz.Impl.LaneC.PropGradientFinePair
public import KineticRiesz.Impl.LaneC.PropGradientCmeanPair

/-!
# prop:gradient G7f, F8 (author E, reviewer C): the export `fine_cmean_le`

Source l.2595-2647 (`#fine-mean`): `|E[F_p | ℱ_p]| ≤ C (N-1)⁻¹ r^{d-α} (h² + b^{3/2})` for the pair term `F_p = tPair`
(third range, `H = h`, `u₀ = max (t-h) 0`), at every exterior `Z`, on the good event for every value of the two endpoints.
`cmean_pair` turns the conditional mean into the iterated integral of `fine_pair_le`; F6: `N₀` makes
`Cl N^{-δ/4} ≤ ε₀`. Quantifier order: `C` before `δ`; `N₀` after `δ`; `κ, K₀, h, M, N` (with the regime as a hypothesis)
inside `∀ N ≥ N₀` (G5 lesson: no constant depends on `M`). Interface: Workers/E/notes/ZFIX_NEED.txt (c4ca72f3), part A.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal

variable {d : ℕ}

theorem pairSet_eq {ι : Type*} [DecidableEq ι] (p : ι × ι) : pairSet p = {p.1, p.2} :=
  Finset.ext fun a => by rw [mem_pairSet]; simp

section Main

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- **G7f export (F8).** The pair conditional mean of the third-range pair term is
`≤ C (N-1)⁻¹ r^{d-α} (h² + b^{3/2})`, at every exterior, on the good event for every endpoint value. -/
theorem fine_cmean_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, ∃ N₀ : ℕ,
      ∀ (κ K₀ h M : ℝ) (N : ℕ), N₀ ≤ N → 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ Z : Config d N, ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Ioc (0 : ℝ) 1, ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      (∀ Y : Config d N, GoodEvent 2 e r₀ δ h M Zf t src (resample (pairSet p) Z Y)) →
      |cmean (fun _ : Fin N => densAt f t) (pairSet p)
          (fun Y => tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ Y p.1 p.2) Z| ≤
        C * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, Cl, hCl, ε₀, hε₀, hpair⟩ :=
    fine_pair_le hd hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ hαs hr₀
  obtain ⟨Cs, -, hCs⟩ := tPair_abs_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨C, hC, fun δ => ?_⟩
  by_cases hδ : 0 < δ
  swap
  · refine ⟨0, fun κ K₀ h M N _ hκ hR => ?_⟩
    exact absurd (regime_basic hκ hR).2.2.2.2.2.1 hδ
  -- F6: the smallness of the shift constant
  have hlim : Tendsto (fun N : ℕ => Cl * (N : ℝ) ^ (-(δ / 4))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < δ / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul Cl
    rw [mul_zero] at h1
    exact h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε₀))
  refine ⟨N₀, fun κ K₀ h M N hN hκ hR t ht src Z p hp r hrr b hb ξ hξm hξ hG => ?_⟩
  obtain ⟨hN2, hM0, hh, -, -, -, -, -⟩ := regime_basic hκ hR
  have hprob : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  have hu₀0 : 0 ≤ max (t - h) 0 := le_max_right _ _
  have hu₀t : max (t - h) 0 ≤ t := max_le (by linarith) ht.1
  have hFm := measurable_tPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM0 ha₀.1 ha₀.2.1 hψ hb.1 δ h
    (alpha d e) hrr.1 h ht hu₀0 hu₀t src hξm p.1 p.2
  have hFb := fun Y : Config d N => hCs r₀ M δ h (alpha d e) r b h (max (t - h) 0) t N src ξ Y p.1 p.2
    hrr.1 hrr.2 hb.1 hh (by linarith) hξ ht hu₀0 hu₀t
  rw [pairSet_eq] at hG ⊢
  rw [cmean_pair (fun _ : Fin N => densAt f t) hp hFm hFb Z]
  exact hpair κ K₀ δ h M N hκ hR (hN₀ N hN) t ht src Z p.1 p.2 hp r hrr b hb ξ hξm hξ hG

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
