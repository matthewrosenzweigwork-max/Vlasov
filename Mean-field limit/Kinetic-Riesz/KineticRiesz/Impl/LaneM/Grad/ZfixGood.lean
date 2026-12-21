module

public import KineticRiesz.Impl.LaneM.Grad.ZfixResample
public import KineticRiesz.Impl.LaneC.PropGradientTreeCalm
public import KineticRiesz.Impl.LaneC.ShiftsAdd

/-!
# prop:gradient, `retain` clause: the good-event producer at the `Zdel` exterior

Author M (Lane M). `goodEvent_two_resample_zd`: the good event with slack `a = 2` at the resampled exterior
`resample S (zdMap del Zfix Z) Y` on any source set `src ⊆ ext ∪ (S ∪ del)`, from the good event with slack `a = 1` of `ext`
at the integration variable `Z` and `(S ∪ del).card ≤ 10` (S2b `good_add_sources`, staged `ShiftsAdd`, then
`goodEvent_mono`). `a = 2` is exactly the slack S2b provides for up to ten arbitrary added sources, so lane E's
`fine_shift_lip` threshold `a ≤ 2` suffices (`S` = endpoints of `p`, `del` = the two deleted labels, `(S ∪ del).card ≤ 4`).
Holds for every `Y` and every `Zfix`.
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

/-- **Good-event producer (S2b at the `Zdel` exterior).** The good event with slack `2` on any `src ⊆ ext ∪ (S ∪ del)` at
`resample S (zdMap del Zfix Z) Y`, from the good event with slack `1` of `ext` at `Z`, `ext` disjoint from `S` and `del`,
`(S ∪ del).card ≤ 10`; for every `Y` and every `Zfix`. -/
theorem goodEvent_two_resample_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ ext S del src : Finset (Fin N), ∀ Z Zfix Y : Config d N,
      (∀ k ∈ ext, k ∉ S) → (∀ k ∈ ext, k ∉ del) → src ⊆ ext ∪ (S ∪ del) → (S ∪ del).card ≤ 10 →
      GoodEvent 1 e r₀ δ H M Zf t ext Z →
      GoodEvent 2 e r₀ δ H M Zf t src (resample S (zdMap del Zfix Z) Y) := by
  intro δ hδ0 hδ1
  obtain ⟨N₀, h⟩ := good_add_sources hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ r₀ hr₀ hr₀d e κ K₀
    hκ hαs δ hδ0 hδ1
  refine ⟨N₀, fun N hN H M hR t ht ext S del src Z Zfix Y hES hED hsub hcard hg => ?_⟩
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH0 : 0 ≤ H :=
    ((Real.rpow_pos_of_pos (by linarith [hR.1]) _).trans_le (hR.2.2.2.2.2.1.trans hR.2.2.2.2.2.2.1)).le
  have hM0 : 0 < M := shiftRegime_M_pos hR
  have hagree : ∀ k ∈ ext, resample S (zdMap del Zfix Z) Y k = Z k := fun k hk => by
    rw [resample_of_not_mem _ _ (hES k hk), zdMap_of_notMem (hED k hk)]
  exact goodEvent_mono hN2 hH0 hM0 ht.1 hsub
    (h N hN H M hR t ht ext (S ∪ del) hcard Z _ hagree hg)

end KineticRiesz.Impl.LaneM.Grad
