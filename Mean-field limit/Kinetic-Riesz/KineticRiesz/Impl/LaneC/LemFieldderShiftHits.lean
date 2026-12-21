module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftCondPos
public import KineticRiesz.Impl.LaneC.ShiftsED

/-!
# lem:fieldder, node S5 sec:geometry#hits (shifted kinds), unconditional (l.2039-2083)

The conditional wrappers `hit_vel_cond` / `hit_pos_cond` (LemFieldderShiftCond{Vel,Pos}) discharged by B's proved,
staged `good_add_sources` (S2b), `shift_UD` (S3) and `shift_ED` (S4), at their standing binders.
Consumer: lem:fieldder A1/A2 (integrate `j` first on the good event of the other sources, l.2151-2172, l.2285-2290).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents

variable {d : ℕ}

/-- S5, velocity-shift hit (eq:vel kind): first hit and eq:weighted in `z_j`, on the good event of the other sources. -/
theorem hit_vel_shift (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) {α' : ℝ} (hα0 : 0 ≤ α') (hαd : α' < d) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (Z : Config d N) (i j : Fin N), i ≠ j →
      GoodEvent 1 e r₀ δ H M Zf t (Finset.univ.erase j) Z → ∀ ζ ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) T,
      (∀ r : ℝ, ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inl ζ))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal C * volume (closedBall (0 : Pos d) (2 * r))) ∧
      (u ≤ t → t - u ≤ τ₀ → ∀ (y' : Pos d) (r : ℝ), 0 < r → r ≤ 1 →
        ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inl ζ))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α')) *
            ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α'))) := by
  have hd : 2 ≤ d := by omega
  exact hit_vel_cond hd hKreg hs0 hK hrange hw hf hZ χ r₀ e κ K₀
    (good_add_sources hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ r₀ hr₀ hr₀d e κ K₀ hκ hαs)
    (shift_UD hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs)
    hα0 hαd

/-- S5, position-shift hit (eq:pos kind): first hit and eq:weighted in `z_j`, on the good event of the other sources. -/
theorem hit_pos_shift (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) {α' : ℝ} (hα0 : 0 ≤ α') (hαd : α' < d) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ h M : ℝ, ShiftRegime d e κ K₀ r₀ δ N h M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (Z : Config d N) (i j : Fin N), i ≠ j →
      GoodEvent 1 e r₀ δ h M Zf t (Finset.univ.erase j) Z →
      ∀ u ∈ Icc (max (t - h) 0) t, t - u ≤ τ₀ →
      (∀ r : ℝ, ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ h (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inr ()))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal C * volume (closedBall (0 : Pos d) (2 * r))) ∧
      (∀ (y' : Pos d) (r : ℝ), 0 < r → r ≤ 1 →
        ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ h (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inr ()))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α')) *
            ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α'))) := by
  have hd : 2 ≤ d := by omega
  exact hit_pos_cond hd hKreg hs0 hK hrange hw hf hZ χ r₀ e κ K₀
    (good_add_sources hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ r₀ hr₀ hr₀d e κ K₀ hκ hαs)
    (shift_ED hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs)
    hα0 hαd

end KineticRiesz.Impl.LaneC.LemFieldderAux
